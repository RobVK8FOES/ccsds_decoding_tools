#!/usr/bin/env python3
"""
ccsds_raw_decode.py
Zero-dependency, zero-assumption low-level CCSDS TM Transfer Frame decoder for
Linux and Windows (live growing .bin files, --watch-dir, stdin pipe, or offline).

Objectivity guarantee:
  - Interprets ONLY open CCSDS 132.0-B / 232.0-B frame structure:
      * Primary Header (bytes 0..5): Version, SCID, VCID, OCF flag, MCFC, VCFC, DFS
      * Optional OCF / CLCW (bytes -6..-2 when OCF flag == 1)
      * Optional FECF CRC-16-CCITT (bytes -2.. when --crc is active)
  - Makes ZERO assumptions about payload semantics, spacecraft subsystems, units,
    or field names. Every payload element is identified strictly by raw byte
    offset (@NNN), optional raw grouping byte (B[M]=V), and explicit binary type.

Modes:
  1. diff (default) : Live/offline stream of changed payload byte runs per frame
                      (or per B[M] group with --mux-byte M), with raw hex and
                      multi-type numeric decodes (--types).
  2. hex            : Live in-place hex + ASCII frame dump with color highlighting
                      for bytes that changed since the prior frame / mux cycle.
  3. watch          : Decode only user-specified offset:type specs (e.g.
                      --watch 7:u8 12:u32 18:u16 80:1750a m12@150:f64 470:x16).
  4. inspect        : Multi-type side-by-side table (hex/u8/u16/i16/u32/f32/1750a/f64)
                      for a byte range (--range START:END) on a frame.
  5. profile        : Objective statistical profiler (periodicity scan, STATIC /
                      COUNTER / LOW_CARD / DYNAMIC byte classification, and raw
                      entropy/min/max) with zero domain labels.
  6. jsonl / csv    : Machine-readable raw output (--jsonl or --csv-out FILE).

Examples (Linux):
  # Live tail changed bytes grouped by byte 7 (auto-follows newest .bin in cwd):
  python3 ccsds_raw_decode.py --watch-dir . --mux-byte 7

  # Live hex dump pinned to frames where byte 7 == 12 (changed bytes highlighted):
  python3 ccsds_raw_decode.py capture.bin --mode hex --mux-byte 7 --mux-val 12

  # Live watch specific raw offsets & types (zero semantic names):
  python3 ccsds_raw_decode.py capture.bin --watch 7:u8 12:u32 18:u16 20:u16 470:x16

  # Inspect bytes 76..120 in all numeric formats on the first frame where B[7]==0:
  python3 ccsds_raw_decode.py capture.bin --once --mode inspect --mux-byte 7 --mux-val 0 --range 76:120

  # Objective statistical profile of an entire capture (auto-detects periodic bytes):
  python3 ccsds_raw_decode.py capture.bin --once --mode profile

  # Pipe live from tail into JSONL:
  tail -c +1 -f capture.bin | python3 ccsds_raw_decode.py - --jsonl --watch 7:u8 12:u32
"""

import argparse
import csv
import json
import math
import os
import re
import select
import struct
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path


# ---------------------------------------------------------------------------
# Standard CCSDS 132.0-B / 232.0-B primitives (zero spacecraft assumptions)
# ---------------------------------------------------------------------------

def build_crc16_table():
    tbl = []
    for i in range(256):
        c = i << 8
        for _ in range(8):
            c = (((c << 1) ^ 0x1021) & 0xFFFF) if (c & 0x8000) else ((c << 1) & 0xFFFF)
        tbl.append(c)
    return tbl


CRC16_TABLE = build_crc16_table()


def calc_crc16(data) -> int:
    crc = 0xFFFF
    tbl = CRC16_TABLE
    for b in data:
        crc = ((crc << 8) ^ tbl[((crc >> 8) ^ b) & 0xFF]) & 0xFFFF
    return crc


def verify_crc16(frame) -> bool:
    return calc_crc16(frame[:-2]) == ((frame[-2] << 8) | frame[-1])


def parse_ccsds_primary_header(frame: bytes) -> dict:
    b01 = (frame[0] << 8) | frame[1]
    dfs = (frame[4] << 8) | frame[5]
    return {
        "ver": (b01 >> 14) & 0x3,
        "scid": (b01 >> 4) & 0x3FF,
        "vcid": (b01 >> 1) & 0x7,
        "ocf_flag": b01 & 0x1,
        "mcfc": frame[2],
        "vcfc": frame[3],
        "dfs": dfs,
        "sec_hdr_flag": (dfs >> 15) & 0x1,
        "sync_flag": (dfs >> 14) & 0x1,
        "pkt_order_flag": (dfs >> 13) & 0x1,
        "seg_len_id": (dfs >> 11) & 0x3,
        "fhp": dfs & 0x7FF,
    }


def parse_ccsds_clcw(val: int) -> dict:
    return {
        "raw": val,
        "cwt": (val >> 31) & 0x1,
        "ver": (val >> 29) & 0x3,
        "status": (val >> 26) & 0x7,
        "cop": (val >> 24) & 0x3,
        "vc": (val >> 18) & 0x3F,
        "rsvd": (val >> 16) & 0x3,
        "no_rf": (val >> 15) & 0x1,
        "no_bl": (val >> 14) & 0x1,
        "lockout": (val >> 13) & 0x1,
        "wait": (val >> 12) & 0x1,
        "retx": (val >> 11) & 0x1,
        "farm_b": (val >> 9) & 0x3,
        "nr": val & 0xFF,
    }


# ---------------------------------------------------------------------------
# Primitive binary decoders (explicit encodings, zero semantic labels)
# ---------------------------------------------------------------------------

def dec_1750a_32(b4: bytes) -> float:
    m = (b4[0] << 16) | (b4[1] << 8) | b4[2]
    if m >= 0x800000:
        m -= 0x1000000
    e = b4[3] - 256 if b4[3] >= 128 else b4[3]
    return (m / 8388608.0) * math.ldexp(1.0, e)


def dec_1750a_48(b6: bytes) -> float:
    m = (b6[0] << 32) | (b6[1] << 24) | (b6[2] << 16) | (b6[4] << 8) | b6[5]
    if m >= (1 << 39):
        m -= (1 << 40)
    e = b6[3] - 256 if b6[3] >= 128 else b6[3]
    return (m / float(1 << 39)) * math.ldexp(1.0, e)


FIXED_TYPES = {
    "u8": (1, lambda b: b[0], lambda v: str(v)),
    "i8": (1, lambda b: struct.unpack(">b", b)[0], lambda v: str(v)),
    "x8": (1, lambda b: b[0], lambda v: f"0x{v:02X}"),
    "bin8": (1, lambda b: b[0], lambda v: f"{v:08b}"),
    "u16": (2, lambda b: struct.unpack(">H", b)[0], lambda v: str(v)),
    "i16": (2, lambda b: struct.unpack(">h", b)[0], lambda v: str(v)),
    "x16": (2, lambda b: struct.unpack(">H", b)[0], lambda v: f"0x{v:04X}"),
    "u16le": (2, lambda b: struct.unpack("<H", b)[0], lambda v: str(v)),
    "i16le": (2, lambda b: struct.unpack("<h", b)[0], lambda v: str(v)),
    "u32": (4, lambda b: struct.unpack(">I", b)[0], lambda v: str(v)),
    "i32": (4, lambda b: struct.unpack(">i", b)[0], lambda v: str(v)),
    "x32": (4, lambda b: struct.unpack(">I", b)[0], lambda v: f"0x{v:08X}"),
    "u32le": (4, lambda b: struct.unpack("<I", b)[0], lambda v: str(v)),
    "i32le": (4, lambda b: struct.unpack("<i", b)[0], lambda v: str(v)),
    "f32": (4, lambda b: struct.unpack(">f", b)[0], lambda v: f"{v:.6g}" if math.isfinite(v) else str(v)),
    "f32le": (4, lambda b: struct.unpack("<f", b)[0], lambda v: f"{v:.6g}" if math.isfinite(v) else str(v)),
    "1750a": (4, dec_1750a_32, lambda v: f"{v:.7g}" if math.isfinite(v) else str(v)),
    "1750a48": (6, dec_1750a_48, lambda v: f"{v:.10g}" if math.isfinite(v) else str(v)),
    "u64": (8, lambda b: struct.unpack(">Q", b)[0], lambda v: str(v)),
    "x64": (8, lambda b: struct.unpack(">Q", b)[0], lambda v: f"0x{v:016X}"),
    "f64": (8, lambda b: struct.unpack(">d", b)[0], lambda v: f"{v:.10g}" if math.isfinite(v) else str(v)),
    "f64le": (8, lambda b: struct.unpack("<d", b)[0], lambda v: f"{v:.10g}" if math.isfinite(v) else str(v)),
}


class WatchSpec:
    """Represents one raw offset:type watch item, optionally gated by a mux byte value."""

    SPEC_RE = re.compile(r"^(?:m(\d+)@)?(\d+):([A-Za-z0-9_]+)$")

    def __init__(self, raw_spec: str, frame_len: int):
        m = self.SPEC_RE.match(raw_spec.strip())
        if not m:
            raise ValueError(
                f"Invalid watch spec '{raw_spec}'. Expected OFFSET:TYPE or mVAL@OFFSET:TYPE "
                f"(e.g. 12:u32, 80:1750a, m12@150:f64, 124:hex12)."
            )
        self.mux_val = int(m.group(1)) if m.group(1) is not None else None
        self.offset = int(m.group(2))
        self.dtype = m.group(3).lower()
        self.raw_spec = raw_spec.strip()

        if self.dtype in FIXED_TYPES:
            self.size, self.decoder, self.formatter = FIXED_TYPES[self.dtype]
        elif self.dtype.startswith("hex") and self.dtype[3:].isdigit():
            self.size = int(self.dtype[3:])
            self.decoder = lambda b: b.hex().upper()
            self.formatter = lambda v: f"0x{v}"
        elif self.dtype.startswith("ascii") and self.dtype[5:].isdigit():
            self.size = int(self.dtype[5:])
            self.decoder = lambda b: "".join(chr(c) if 32 <= c <= 126 else "." for c in b)
            self.formatter = lambda v: repr(v)
        else:
            valid = ", ".join(sorted(FIXED_TYPES.keys())) + ", hexN, asciiN"
            raise ValueError(f"Unknown type '{self.dtype}' in '{raw_spec}'. Valid: {valid}")

        if self.size <= 0 or self.offset + self.size > frame_len:
            raise ValueError(f"Watch spec '{raw_spec}' exceeds frame length {frame_len}.")

        prefix = f"m{self.mux_val}_" if self.mux_val is not None else ""
        self.col_name = f"{prefix}off_{self.offset:03d}_{self.dtype}"
        self.label = f"m{self.mux_val}@{self.offset:03d}:{self.dtype}" if self.mux_val is not None else f"@{self.offset:03d}:{self.dtype}"

    def decode(self, frame: bytes):
        chunk = frame[self.offset:self.offset + self.size]
        val = self.decoder(chunk)
        return val, self.formatter(val), chunk.hex().upper()


# ---------------------------------------------------------------------------
# Incremental CCSDS frame framer with optional CRC-16 + sliding byte-resync
# ---------------------------------------------------------------------------

class CcsdsStreamFramer:
    def __init__(self, frame_len: int = 596, check_crc: bool = True, resync: bool = True):
        self.frame_len = frame_len
        self.check_crc = check_crc
        self.resync = resync
        self.buf = bytearray()
        self.hdr_b0 = None
        self.hdr_b1_hi = None
        self.valid_count = 0
        self.bad_count = 0
        self.resync_count = 0
        self.slot_idx = 0

    def feed(self, chunk: bytes):
        if chunk:
            self.buf.extend(chunk)
        out = []
        fl = self.frame_len
        while len(self.buf) >= fl:
            fr = bytes(self.buf[:fl])
            if (not self.check_crc) or verify_crc16(fr):
                if self.hdr_b0 is None:
                    self.hdr_b0 = fr[0]
                    self.hdr_b1_hi = fr[1] & 0xF0
                self.valid_count += 1
                out.append((self.slot_idx, True, fr))
                del self.buf[:fl]
                self.slot_idx += 1
                continue

            if not self.resync:
                self.bad_count += 1
                out.append((self.slot_idx, False, fr))
                del self.buf[:fl]
                self.slot_idx += 1
                continue

            if len(self.buf) < fl * 2:
                break

            self.bad_count += 1
            if verify_crc16(self.buf[fl:fl * 2]):
                del self.buf[:fl]
                self.slot_idx += 1
                continue

            resynced = False
            if self.hdr_b0 is not None:
                cand = self.buf.find(self.hdr_b0, 1, fl)
                while cand != -1:
                    if (self.buf[cand + 1] & 0xF0) == self.hdr_b1_hi and verify_crc16(self.buf[cand:cand + fl]):
                        self.resync_count += 1
                        del self.buf[:cand]
                        self.slot_idx += 1
                        resynced = True
                        break
                    cand = self.buf.find(self.hdr_b0, cand + 1, fl)
            else:
                for cand in range(1, fl):
                    if (self.buf[cand] & 0xC0) == 0x00 and verify_crc16(self.buf[cand:cand + fl]):
                        self.resync_count += 1
                        del self.buf[:cand]
                        self.slot_idx += 1
                        resynced = True
                        break
            if not resynced:
                del self.buf[:fl]
                self.slot_idx += 1
        return out

    def flush(self):
        out = []
        fl = self.frame_len
        while len(self.buf) >= fl:
            fr = bytes(self.buf[:fl])
            ok = (not self.check_crc) or verify_crc16(fr)
            if ok:
                self.valid_count += 1
                out.append((self.slot_idx, True, fr))
            else:
                self.bad_count += 1
                if not self.resync:
                    out.append((self.slot_idx, False, fr))
            del self.buf[:fl]
            self.slot_idx += 1
        return out


# ---------------------------------------------------------------------------
# Objective diff, hex, inspect, and statistical profiler routines
# ---------------------------------------------------------------------------

def payload_bounds(frame_len: int, ocf_flag: int, has_crc: bool):
    start = 6
    end = frame_len - (2 if has_crc else 0) - (4 if ocf_flag else 0)
    return start, max(start, end)


def format_hdr_prefix(slot: int, hdr: dict, frame: bytes, has_crc: bool, mux_byte):
    ocf_s = ""
    if hdr["ocf_flag"]:
        ocf_off = len(frame) - (6 if has_crc else 4)
        ocf_val = struct.unpack(">I", frame[ocf_off:ocf_off + 4])[0]
        cl = parse_ccsds_clcw(ocf_val)
        ocf_s = (
            f" OCF=0x{ocf_val:08X}(noRF={cl['no_rf']},noBL={cl['no_bl']},"
            f"lo={cl['lockout']},w={cl['wait']},rx={cl['retx']},nr={cl['nr']})"
        )
    mux_s = f" B[{mux_byte}]=0x{frame[mux_byte]:02X}({frame[mux_byte]:3d})" if mux_byte is not None else ""
    return (
        f"slot={slot:6d} SCID={hdr['scid']} VC={hdr['vcid']} "
        f"MCFC={hdr['mcfc']:3d} VCFC={hdr['vcfc']:3d} DFS=0x{hdr['dfs']:04X}{mux_s}{ocf_s}"
    )


def decode_run_candidates(frame: bytes, start: int, end: int, types: list) -> str:
    """Objectively decode a changed byte run [start..end) using explicitly requested encodings."""
    parts = []
    length = end - start
    if "u8" in types and length == 1:
        parts.append(f"u8={frame[start]}")
    if "u16" in types and length <= 2 and start + 2 <= len(frame):
        off = start if length == 2 else (start & ~1)
        if off + 2 <= len(frame):
            parts.append(f"@{off}:u16={struct.unpack('>H', frame[off:off+2])[0]}")
    if "i16" in types and length <= 2 and start + 2 <= len(frame):
        off = start if length == 2 else (start & ~1)
        if off + 2 <= len(frame):
            parts.append(f"@{off}:i16={struct.unpack('>h', frame[off:off+2])[0]}")
    if "u32" in types and length <= 4:
        off = start if length == 4 else (start & ~1)
        if off + 4 <= len(frame):
            parts.append(f"@{off}:u32={struct.unpack('>I', frame[off:off+4])[0]}")
    if "1750a" in types and length <= 4:
        off = start if length == 4 else (start & ~1)
        if off + 4 <= len(frame):
            v = dec_1750a_32(frame[off:off+4])
            if math.isfinite(v):
                parts.append(f"@{off}:1750a={v:.6g}")
    if "f32" in types and length <= 4:
        off = start if length == 4 else (start & ~1)
        if off + 4 <= len(frame):
            v = struct.unpack(">f", frame[off:off+4])[0]
            if math.isfinite(v):
                parts.append(f"@{off}:f32={v:.6g}")
    if "f64" in types and length <= 8:
        off = start if length == 8 else (start & ~1)
        if off + 8 <= len(frame):
            v = struct.unpack(">d", frame[off:off+8])[0]
            if math.isfinite(v):
                parts.append(f"@{off}:f64={v:.8g}")
    return " ".join(parts)


def find_changed_runs(prev_fr: bytes, cur_fr: bytes, lo: int, hi: int):
    runs = []
    i = lo
    while i < hi:
        if prev_fr[i] != cur_fr[i]:
            s = i
            while i < hi and prev_fr[i] != cur_fr[i]:
                i += 1
            runs.append((s, i))
        else:
            i += 1
    return runs


def render_hex_view(
    slot: int,
    frame: bytes,
    prev_frame,
    hdr: dict,
    framer: CcsdsStreamFramer,
    args,
    use_color: bool,
    source_name: str,
) -> str:
    C_RST = "\033[0m" if use_color else ""
    C_BLD = "\033[1m" if use_color else ""
    C_DIM = "\033[2m" if use_color else ""
    C_YEL = "\033[33m" if use_color else ""
    C_CYN = "\033[36m" if use_color else ""
    C_GRN = "\033[32m" if use_color else ""

    lo, hi = args.range if args.range else (0, len(frame))
    lo = max(0, min(lo, len(frame)))
    hi = max(lo, min(hi, len(frame)))

    changed_n = sum(1 for i in range(lo, hi) if prev_frame is not None and frame[i] != prev_frame[i])
    p_lo, p_hi = payload_bounds(len(frame), hdr["ocf_flag"], not args.no_crc)
    lines = [
        f"{C_BLD}{C_CYN}=== CCSDS RAW HEX MONITOR (ZERO ASSUMPTIONS) ==={C_RST}  {C_DIM}{source_name}{C_RST}",
        f"{format_hdr_prefix(slot, hdr, frame, not args.no_crc, args.mux_byte)}",
        f"CRC valid={framer.valid_count} bad={framer.bad_count} resync={framer.resync_count} | "
        f"payload=[{p_lo}..{p_hi-1}] | view=[{lo}..{hi-1}] | changed={C_YEL}{changed_n}{C_RST} B | buf={len(framer.buf)} B",
        "-" * 88,
    ]
    row_w = 16
    start_row = (lo // row_w) * row_w
    for r in range(start_row, hi, row_w):
        hex_cells = []
        asc_cells = []
        for c in range(row_w):
            idx = r + c
            if idx < lo or idx >= hi:
                hex_cells.append("  ")
                asc_cells.append(" ")
                continue
            b = frame[idx]
            is_chg = (prev_frame is not None and b != prev_frame[idx])
            is_hdr = (idx < 6 or idx >= p_hi)
            ch = chr(b) if 32 <= b <= 126 else "."
            if is_chg:
                hex_cells.append(f"{C_BLD}{C_YEL}{b:02X}{C_RST}")
                asc_cells.append(f"{C_BLD}{C_YEL}{ch}{C_RST}")
            elif is_hdr:
                hex_cells.append(f"{C_CYN}{b:02X}{C_RST}")
                asc_cells.append(f"{C_CYN}{ch}{C_RST}")
            elif b == 0:
                hex_cells.append(f"{C_DIM}00{C_RST}")
                asc_cells.append(f"{C_DIM}.{C_RST}")
            else:
                hex_cells.append(f"{b:02X}")
                asc_cells.append(ch)
        h_left = " ".join(hex_cells[:8])
        h_right = " ".join(hex_cells[8:])
        lines.append(f"{C_GRN}@{r:03d}{C_RST}  {h_left}  {h_right}  |{''.join(asc_cells)}|")
    return "\033[H" + "\n".join(l + "\033[K" for l in lines) + "\033[J"


def render_watch_dashboard(
    slot: int,
    frame: bytes,
    hdr: dict,
    framer: CcsdsStreamFramer,
    specs: list,
    cache: dict,
    prev_cache: dict,
    args,
    use_color: bool,
    source_name: str,
) -> str:
    C_RST = "\033[0m" if use_color else ""
    C_BLD = "\033[1m" if use_color else ""
    C_DIM = "\033[2m" if use_color else ""
    C_YEL = "\033[33m" if use_color else ""
    C_CYN = "\033[36m" if use_color else ""
    C_GRN = "\033[32m" if use_color else ""

    lines = [
        f"{C_BLD}{C_CYN}=== CCSDS RAW OFFSET WATCH (ZERO ASSUMPTIONS) ==={C_RST}  {C_DIM}{source_name}{C_RST}",
        f"{format_hdr_prefix(slot, hdr, frame, not args.no_crc, args.mux_byte)}",
        f"CRC valid={framer.valid_count} bad={framer.bad_count} resync={framer.resync_count} | buf={len(framer.buf)} B",
        "-" * 92,
        f"{'SPEC':<20s} {'VALUE':<24s} {'DELTA':<16s} {'RAW HEX':<20s} {'LAST SLOT'}",
        "-" * 92,
    ]
    for sp in specs:
        entry = cache.get(sp.label)
        if entry is None:
            lines.append(f"{sp.label:<20s} {'(waiting)':<24s} {'---':<16s} {'---':<20s} ---")
            continue
        val, vstr, hstr, last_slot = entry
        p_entry = prev_cache.get(sp.label)
        chg = (p_entry is not None and p_entry[2] != hstr)
        delta_s = ""
        if p_entry is not None and isinstance(val, (int, float)) and isinstance(p_entry[0], (int, float)):
            if math.isfinite(val) and math.isfinite(p_entry[0]):
                dv = val - p_entry[0]
                if dv != 0:
                    delta_s = f"{dv:+d}" if isinstance(val, int) else f"{dv:+.5g}"
        col = f"{C_BLD}{C_YEL}" if chg else C_GRN
        lines.append(f"{sp.label:<20s} {col}{vstr:<24s}{C_RST} {delta_s:<16s} 0x{hstr:<18s} {last_slot}")
    lines.append(f"{C_DIM}Ctrl+C to stop{C_RST}")
    return "\033[H" + "\n".join(l + "\033[K" for l in lines) + "\033[J"


def print_inspect_table(slot: int, frame: bytes, hdr: dict, args):
    p_lo, p_hi = payload_bounds(len(frame), hdr["ocf_flag"], not args.no_crc)
    lo, hi = args.range if args.range else (p_lo, p_hi)
    lo = max(0, min(lo, len(frame)))
    hi = max(lo, min(hi, len(frame)))
    step = args.step
    print("=" * 116)
    print(f"INSPECT {format_hdr_prefix(slot, hdr, frame, not args.no_crc, args.mux_byte)}")
    print(f"Range: bytes [{lo}..{hi-1}] (step={step}) | Payload bounds: [{p_lo}..{p_hi-1}]")
    print("-" * 116)
    print(f"{'OFF':>4s}  {'HEX4':<10s}  {'u8':>3s}  {'u16_be':>6s}  {'i16_be':>6s}  {'u32_be':>10s}  {'f32_be':>13s}  {'1750a_32':>13s}  {'f64_be':>16s}")
    print("-" * 116)
    for off in range(lo, hi, step):
        h4 = frame[off:min(off + 4, len(frame))].hex().upper()
        u8 = frame[off]
        u16_s = f"{struct.unpack('>H', frame[off:off+2])[0]:6d}" if off + 2 <= len(frame) else "   ---"
        i16_s = f"{struct.unpack('>h', frame[off:off+2])[0]:6d}" if off + 2 <= len(frame) else "   ---"
        if off + 4 <= len(frame):
            u32_s = f"{struct.unpack('>I', frame[off:off+4])[0]:10d}"
            f32_v = struct.unpack(">f", frame[off:off+4])[0]
            f32_s = f"{f32_v:13.5g}" if (math.isfinite(f32_v) and (f32_v == 0.0 or 1e-12 <= abs(f32_v) <= 1e12)) else f"{'nan/inf' if not math.isfinite(f32_v) else f'{f32_v:13.3e}'}"
            a32_v = dec_1750a_32(frame[off:off+4])
            a32_s = f"{a32_v:13.6g}" if math.isfinite(a32_v) else "      nan/inf"
        else:
            u32_s, f32_s, a32_s = "       ---", "          ---", "          ---"
        if off + 8 <= len(frame):
            f64_v = struct.unpack(">d", frame[off:off+8])[0]
            f64_s = f"{f64_v:16.7g}" if (math.isfinite(f64_v) and (f64_v == 0.0 or 1e-12 <= abs(f64_v) <= 1e12)) else f"{'nan/inf' if not math.isfinite(f64_v) else f'{f64_v:16.3e}'}"
        else:
            f64_s = "             ---"
        print(f"@{off:03d}  {h4:<10s}  {u8:3d}  {u16_s}  {i16_s}  {u32_s}  {f32_s}  {a32_s}  {f64_s}")
    print("=" * 116)


def run_profile(frames_iter, args):
    """Strictly objective statistical profiler: periodicity, byte entropy, monotonic counters, float smoothness."""
    frames = []
    scids = Counter()
    vcids = Counter()
    ocf_vals = Counter()
    p_lo = 6
    p_hi = args.frame_len - (2 if not args.no_crc else 0)
    limit = args.max_frames if args.max_frames > 0 else 50000

    for slot, ok, fr in frames_iter:
        if not ok:
            continue
        hdr = parse_ccsds_primary_header(fr)
        scids[hdr["scid"]] += 1
        vcids[hdr["vcid"]] += 1
        if hdr["ocf_flag"]:
            ocf_off = len(fr) - (6 if not args.no_crc else 4)
            ocf_vals[struct.unpack(">I", fr[ocf_off:ocf_off + 4])[0]] += 1
            p_hi = min(p_hi, ocf_off)
        frames.append(fr)
        if len(frames) >= limit:
            break

    n = len(frames)
    if n < 2:
        print("ERROR: Need at least 2 valid frames to profile.", file=sys.stderr)
        return

    print("=" * 100)
    print(f"OBJECTIVE BINARY PROFILE (N={n:,} valid frames, frame_len={args.frame_len} B, payload=[{p_lo}..{p_hi-1}])")
    print(f"CCSDS Primary Header: SCID={dict(scids)} VCID={dict(vcids)} | Unique OCF/CLCW={len(ocf_vals)}")
    print("-" * 100)

    # 1. Objective periodicity detection across all payload byte offsets (pure math)
    periodic = []
    sample_n = min(n, 2000)
    for off in range(p_lo, p_hi):
        seq = [frames[k][off] for k in range(sample_n)]
        uniq = sorted(set(seq))
        if 2 <= len(uniq) <= 64:
            # Check exact cyclic period P == len(uniq)
            P = len(uniq)
            matches = sum(1 for k in range(P, sample_n) if seq[k] == seq[k - P])
            ratio = matches / max(1, sample_n - P)
            if ratio >= 0.98:
                periodic.append((off, P, uniq[0], uniq[-1], ratio))
    if periodic:
        print("Detected Cyclic/Periodic Byte Offsets (purely from autocorrelation):")
        for off, P, lo_v, hi_v, ratio in periodic[:16]:
            print(f"  @{off:03d}: period={P:2d}, range=0x{lo_v:02X}..0x{hi_v:02X} ({lo_v}..{hi_v}), match={ratio*100:.2f}%")
    else:
        print("Detected Cyclic/Periodic Byte Offsets: none (in first 2000 frames)")

    # 2. Group frames by --mux-byte if specified, else analyze globally (or filter to --mux-val)
    if args.mux_byte is not None:
        groups = defaultdict(list)
        for fr in frames:
            mv = fr[args.mux_byte]
            if args.mux_val is None or mv == args.mux_val:
                groups[mv].append(fr)
        group_keys = sorted(groups.keys())
        print(f"Grouping by B[{args.mux_byte}]: {len(group_keys)} distinct value(s): {group_keys[:32]}")
    else:
        groups = {None: frames}
        group_keys = [None]

    # 3. Classify bytes & detect monotonic u16/u32 counters and finite unit-norm tuples (no semantic labels!)
    for gk in group_keys:
        gfrs = groups[gk]
        gn = len(gfrs)
        if gn < 2:
            continue
        g_lbl = f"B[{args.mux_byte}]={gk} (0x{gk:02X}, n={gn})" if gk is not None else f"ALL FRAMES (n={gn})"
        print("-" * 100)
        print(f"Group: {g_lbl}")

        static_offs = []
        low_card = []
        dyn_offs = []
        for off in range(p_lo, p_hi):
            vals = [fr[off] for fr in gfrs]
            cnt = Counter(vals)
            u = len(cnt)
            if u == 1:
                static_offs.append((off, vals[0]))
            elif u <= 16:
                low_card.append((off, u, sorted(cnt.keys())[:6]))
            else:
                ent = -sum((c / gn) * math.log2(c / gn) for c in cnt.values())
                dyn_offs.append((off, u, min(vals), max(vals), ent))

        # Compress contiguous dynamic byte runs
        dyn_runs = []
        if dyn_offs:
            s_i = prev_i = dyn_offs[0][0]
            for item in dyn_offs[1:]:
                if item[0] == prev_i + 1:
                    prev_i = item[0]
                else:
                    dyn_runs.append((s_i, prev_i))
                    s_i = prev_i = item[0]
            dyn_runs.append((s_i, prev_i))

        print(f"  Byte summary: STATIC={len(static_offs)}, LOW_CARD(2..16)={len(low_card)}, DYNAMIC(>16)={len(dyn_offs)}")
        if dyn_runs:
            run_s = ", ".join(f"@{a:03d}" if a == b else f"@{a:03d}..{b:03d}" for a, b in dyn_runs[:24])
            more = f" (+{len(dyn_runs)-24} more)" if len(dyn_runs) > 24 else ""
            print(f"  Dynamic runs: {run_s}{more}")
        if low_card:
            lc_s = ", ".join(f"@{o:03d}(u={u}:{'/'.join(f'{v:02X}' for v in vs)})" for o, u, vs in low_card[:10])
            more = f" (+{len(low_card)-10} more)" if len(low_card) > 10 else ""
            print(f"  Low-card    : {lc_s}{more}")

        # Monotonic u32_be counter detection (even offsets)
        counters_u32 = []
        for off in range(p_lo, p_hi - 3, 2):
            vs = [struct.unpack(">I", fr[off:off+4])[0] for fr in gfrs]
            ds = [vs[k] - vs[k-1] for k in range(1, gn)]
            if any(d > 0 for d in ds) and all(0 <= d <= 10000 for d in ds):
                counters_u32.append((off, vs[0], vs[-1], vs[-1] - vs[0]))
        if counters_u32:
            print("  Monotonic u32_be (non-decreasing, step<=10000):")
            for off, v0, v1, dv in counters_u32[:12]:
                print(f"    @{off:03d}:u32  {v0} -> {v1} (delta=+{dv})")

        # Unit-norm 4-tuple check in f64_be and 1750a_32 (pure mathematical invariant: ||v|| in [0.999, 1.001])
        unit_f64 = []
        for off in range(p_lo, p_hi - 31, 2):
            ok_all = True
            for k in range(min(gn, 20)):
                q = struct.unpack(">4d", gfrs[k][off:off+32])
                if not all(math.isfinite(x) for x in q):
                    ok_all = False
                    break
                nq = math.sqrt(sum(x * x for x in q))
                if not (0.999 < nq < 1.001):
                    ok_all = False
                    break
            if ok_all:
                unit_f64.append(off)
        unit_1750 = []
        for off in range(p_lo, p_hi - 15, 2):
            ok_all = True
            for k in range(min(gn, 20)):
                q = [dec_1750a_32(gfrs[k][off+j:off+j+4]) for j in (0, 4, 8, 12)]
                if not all(math.isfinite(x) for x in q):
                    ok_all = False
                    break
                nq = math.sqrt(sum(x * x for x in q))
                if not (0.999 < nq < 1.001):
                    ok_all = False
                    break
            if ok_all:
                unit_1750.append(off)
        if unit_f64:
            print(f"  Unit-norm 4x f64_be blocks (||v||~1.0): {', '.join(f'@{o:03d}..{o+31:03d}' for o in unit_f64)}")
        if unit_1750:
            print(f"  Unit-norm 4x 1750a_32 blocks (||v||~1.0): {', '.join(f'@{o:03d}..{o+15:03d}' for o in unit_1750)}")
    print("=" * 100)


# ---------------------------------------------------------------------------
# Stream source & main runner
# ---------------------------------------------------------------------------

def newest_bin_in(directory: Path):
    bins = [p for p in directory.glob("*.bin") if p.is_file()]
    return max(bins, key=lambda p: p.stat().st_mtime) if bins else None


def iter_offline_frames(bin_path: Path, framer: CcsdsStreamFramer):
    with bin_path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            for item in framer.feed(chunk):
                yield item
    for item in framer.flush():
        yield item


def run_stream(args, specs: list):
    use_color = (not args.no_color) and sys.stdout.isatty()
    has_crc = not args.no_crc
    diff_types = [t.strip().lower() for t in args.types.split(",") if t.strip()]
    framer = CcsdsStreamFramer(frame_len=args.frame_len, check_crc=has_crc, resync=has_crc)

    # Profile mode (batch scan of current file)
    if args.mode == "profile":
        src_path = Path(args.bin_file) if args.bin_file and args.bin_file != "-" else newest_bin_in(Path(args.watch_dir or "."))
        if src_path is None or not src_path.is_file():
            print("ERROR: No .bin file found for --mode profile.", file=sys.stderr)
            sys.exit(1)
        run_profile(iter_offline_frames(src_path, framer), args)
        return

    # Optional CSV writer
    csv_fh = None
    csv_writer = None
    if args.csv_out:
        csv_fh = Path(args.csv_out).open("w", encoding="utf-8", newline="")
        cols = ["slot", "crc_ok", "scid", "vcid", "mcfc", "vcfc", "dfs_hex", "ocf_hex"]
        if args.mux_byte is not None:
            cols.append(f"b{args.mux_byte}")
        if specs:
            cols.extend(sp.col_name for sp in specs)
        else:
            cols.append("payload_hex")
        csv_writer = csv.writer(csv_fh)
        csv_writer.writerow(cols)

    prev_by_mux = {}
    watch_cache = {}
    prev_watch_cache = {}
    last_draw = 0.0
    frame_delay = (1.0 / args.replay_hz) if (args.replay_hz and args.replay_hz > 0) else 0.0
    inspected_done = False

    def handle_frame(slot: int, ok: bool, fr: bytes, source_name: str):
        nonlocal last_draw, inspected_done
        if not ok:
            if args.mode == "diff" and not args.jsonl:
                print(f"slot={slot:6d} CRC_BAD raw_hdr={fr[:6].hex().upper()}", flush=True)
            return

        hdr = parse_ccsds_primary_header(fr)
        mv = fr[args.mux_byte] if args.mux_byte is not None else None
        if args.mux_val is not None and mv != args.mux_val:
            return

        p_lo, p_hi = payload_bounds(len(fr), hdr["ocf_flag"], has_crc)
        ocf_hex = ""
        if hdr["ocf_flag"]:
            ocf_off = len(fr) - (6 if has_crc else 4)
            ocf_hex = fr[ocf_off:ocf_off + 4].hex().upper()

        # Update watch cache for matching specs
        row_watch = {}
        for sp in specs:
            if sp.mux_val is None or (args.mux_byte is not None and mv == sp.mux_val):
                val, vstr, hstr = sp.decode(fr)
                if sp.label in watch_cache:
                    prev_watch_cache[sp.label] = watch_cache[sp.label]
                watch_cache[sp.label] = (val, vstr, hstr, slot)
                row_watch[sp.col_name] = val

        # Optional CSV row
        if csv_writer is not None:
            row = [slot, 1 if ok else 0, hdr["scid"], hdr["vcid"], hdr["mcfc"], hdr["vcfc"], f"0x{hdr['dfs']:04X}", f"0x{ocf_hex}" if ocf_hex else ""]
            if args.mux_byte is not None:
                row.append(mv)
            if specs:
                for sp in specs:
                    row.append(row_watch.get(sp.col_name, ""))
            else:
                row.append(fr[p_lo:p_hi].hex().upper())
            csv_writer.writerow(row)
            csv_fh.flush()

        # JSONL output
        if args.jsonl:
            obj = {
                "slot": slot,
                "crc_ok": ok,
                "scid": hdr["scid"],
                "vcid": hdr["vcid"],
                "mcfc": hdr["mcfc"],
                "vcfc": hdr["vcfc"],
                "dfs": hdr["dfs"],
                "ocf_hex": ocf_hex or None,
            }
            if args.mux_byte is not None:
                obj[f"b{args.mux_byte}"] = mv
            if specs:
                obj["values"] = row_watch
            else:
                obj["payload_hex"] = fr[p_lo:p_hi].hex().upper()
            print(json.dumps(obj, separators=(",", ":")), flush=True)
            return

        # Mode dispatch
        if args.mode == "inspect":
            print_inspect_table(slot, fr, hdr, args)
            if args.once:
                inspected_done = True
        elif args.mode == "hex":
            prev_fr = prev_by_mux.get(mv)
            now = time.monotonic()
            if args.once or frame_delay > 0 or (now - last_draw) >= args.refresh:
                sys.stdout.write(render_hex_view(slot, fr, prev_fr, hdr, framer, args, use_color, source_name))
                sys.stdout.flush()
                last_draw = now
            prev_by_mux[mv] = fr
        elif args.mode == "watch":
            if args.log:
                vals_s = "  ".join(
                    f"{sp.label}={watch_cache[sp.label][1]}"
                    for sp in specs if sp.label in watch_cache
                )
                print(f"{format_hdr_prefix(slot, hdr, fr, has_crc, args.mux_byte)} | {vals_s}", flush=True)
            else:
                now = time.monotonic()
                if (not args.once or frame_delay > 0) and (frame_delay > 0 or (now - last_draw) >= args.refresh):
                    sys.stdout.write(render_watch_dashboard(slot, fr, hdr, framer, specs, watch_cache, prev_watch_cache, args, use_color, source_name))
                    sys.stdout.flush()
                    last_draw = now
        else:
            # Default: objective changed-byte diff mode
            prev_fr = prev_by_mux.get(mv)
            lo_r, hi_r = args.range if args.range else (p_lo, p_hi)
            lo_r = max(0, min(lo_r, len(fr)))
            hi_r = max(lo_r, min(hi_r, len(fr)))
            prefix = format_hdr_prefix(slot, hdr, fr, has_crc, args.mux_byte)
            if prev_fr is None:
                print(f"{prefix} | [INIT baseline for group={mv}]", flush=True)
            else:
                runs = find_changed_runs(prev_fr, fr, lo_r, hi_r)
                if not runs:
                    if not args.changes_only:
                        print(f"{prefix} | (0 payload bytes changed)", flush=True)
                else:
                    run_strs = []
                    for s, e in runs[:args.max_diffs]:
                        old_h = prev_fr[s:e].hex().upper()
                        new_h = fr[s:e].hex().upper()
                        dec_s = decode_run_candidates(fr, s, e, diff_types) if diff_types else ""
                        loc = f"@{s:03d}" if (e - s) == 1 else f"@{s:03d}..{e-1:03d}"
                        if dec_s:
                            run_strs.append(f"{loc}:{old_h}->{new_h}({dec_s})")
                        else:
                            run_strs.append(f"{loc}:{old_h}->{new_h}")
                    more = f" (+{len(runs)-args.max_diffs} runs)" if len(runs) > args.max_diffs else ""
                    print(f"{prefix} | chg={len(runs)} | {' ; '.join(run_strs)}{more}", flush=True)
            prev_by_mux[mv] = fr

        if frame_delay > 0:
            time.sleep(frame_delay)

    # Interactive clear for in-place modes
    if args.mode in ("hex", "watch") and not args.log and not args.jsonl and not args.once:
        sys.stdout.write("\033[2J\033[H")
        sys.stdout.flush()

    try:
        # Stdin pipe source
        if args.bin_file == "-":
            fd = sys.stdin.buffer.fileno()
            os.set_blocking(fd, False)
            while not inspected_done:
                rlist, _, _ = select.select([fd], [], [], 0.25)
                if rlist:
                    chunk = os.read(fd, 65536)
                    if not chunk:
                        for slot, ok, fr in framer.flush():
                            handle_frame(slot, ok, fr, "stdin")
                            if inspected_done:
                                break
                        break
                    for slot, ok, fr in framer.feed(chunk):
                        handle_frame(slot, ok, fr, "stdin")
                        if inspected_done:
                            break
            return

        # File / --watch-dir source
        watch_dir = Path(args.watch_dir) if args.watch_dir else None
        if watch_dir is not None:
            cur_path = newest_bin_in(watch_dir)
            while cur_path is None:
                print(f"[WAIT] No *.bin found in {watch_dir.resolve()}...", file=sys.stderr, flush=True)
                time.sleep(1.0)
                cur_path = newest_bin_in(watch_dir)
        else:
            cur_path = Path(args.bin_file)
            while not cur_path.is_file():
                if args.once:
                    print(f"ERROR: File not found: {cur_path}", file=sys.stderr)
                    sys.exit(1)
                print(f"[WAIT] Waiting for {cur_path}...", file=sys.stderr, flush=True)
                time.sleep(0.5)

        def open_bin(path: Path, seek_tail: bool):
            fh = path.open("rb")
            sz = path.stat().st_size
            if seek_tail and sz > args.frame_len * (args.tail_frames + 2):
                pos = ((sz // args.frame_len) - args.tail_frames) * args.frame_len
                fh.seek(max(0, pos))
            return fh

        fh = open_bin(cur_path, seek_tail=(not args.from_start and not args.once))
        last_dir_check = time.monotonic()
        last_valid_frame = None
        last_valid_slot = 0
        last_valid_hdr = None

        while not inspected_done:
            chunk = fh.read(65536)
            if chunk:
                for slot, ok, fr in framer.feed(chunk):
                    if ok:
                        last_valid_frame = fr
                        last_valid_slot = slot
                        last_valid_hdr = parse_ccsds_primary_header(fr)
                    handle_frame(slot, ok, fr, cur_path.name)
                    if inspected_done:
                        break
                continue

            if args.once:
                for slot, ok, fr in framer.flush():
                    if ok:
                        last_valid_frame = fr
                        last_valid_slot = slot
                        last_valid_hdr = parse_ccsds_primary_header(fr)
                    handle_frame(slot, ok, fr, cur_path.name)
                    if inspected_done:
                        break
                if args.mode == "watch" and not args.log and not args.jsonl and last_valid_frame is not None:
                    sys.stdout.write(render_watch_dashboard(last_valid_slot, last_valid_frame, last_valid_hdr, framer, specs, watch_cache, prev_watch_cache, args, use_color, cur_path.name))
                    sys.stdout.flush()
                break

            # Handle file truncation/restart
            if cur_path.is_file() and cur_path.stat().st_size < fh.tell():
                fh.close()
                fh = open_bin(cur_path, seek_tail=False)
                framer = CcsdsStreamFramer(frame_len=args.frame_len, check_crc=has_crc, resync=has_crc)
                prev_by_mux.clear()

            # Auto-switch to newer .bin in --watch-dir
            now = time.monotonic()
            if watch_dir is not None and (now - last_dir_check) >= 2.0:
                last_dir_check = now
                cand = newest_bin_in(watch_dir)
                if cand is not None and cand.resolve() != cur_path.resolve():
                    fh.close()
                    cur_path = cand
                    fh = open_bin(cur_path, seek_tail=False)
                    framer = CcsdsStreamFramer(frame_len=args.frame_len, check_crc=has_crc, resync=has_crc)
                    prev_by_mux.clear()

            time.sleep(args.poll)
        fh.close()
    except KeyboardInterrupt:
        pass
    finally:
        if csv_fh is not None:
            csv_fh.close()
        if args.mode in ("hex", "watch") and not args.log and not args.jsonl:
            print("", flush=True)


def parse_range_arg(s: str):
    if not s:
        return None
    parts = s.split(":")
    if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
        raise argparse.ArgumentTypeError("Expected START:END (e.g. 6:128)")
    lo, hi = int(parts[0]), int(parts[1])
    if hi <= lo:
        raise argparse.ArgumentTypeError("END must be greater than START")
    return (lo, hi)


def main():
    p = argparse.ArgumentParser(
        description="Zero-assumption low-level CCSDS TM binary decoder (live tail, stdin, hex diff, offset watch, profiler)."
    )
    p.add_argument("bin_file", nargs="?", default=None, help="Path to .bin file, or '-' for stdin")
    p.add_argument("--watch-dir", type=str, default=None, help="Auto-follow the newest *.bin file in this directory")
    p.add_argument("--frame-len", type=int, default=596, help="CCSDS transfer frame length in bytes (default: 596)")
    p.add_argument("--no-crc", action="store_true", help="Disable CCSDS CRC-16-CCITT FECF validation")
    p.add_argument("--mode", choices=["diff", "hex", "watch", "inspect", "profile"], default=None,
                   help="Output mode (default: 'watch' if --watch is given, else 'diff')")
    p.add_argument("--mux-byte", type=int, default=None,
                   help="Optional raw byte offset to group/compare frames by (e.g. 7 for B[7])")
    p.add_argument("--mux-val", type=int, default=None,
                   help="Filter output to frames where B[--mux-byte] == VAL")
    p.add_argument("--watch", nargs="+", default=[],
                   help="Offset:type specs, e.g. 7:u8 12:u32 18:u16 80:1750a m12@150:f64 124:hex12")
    p.add_argument("--types", type=str, default="u16,u32,1750a",
                   help="Numeric decoders shown on changed runs in diff mode (default: u16,u32,1750a; empty for hex-only)")
    p.add_argument("--range", type=parse_range_arg, default=None,
                   help="Byte slice START:END for diff/hex/inspect modes (e.g. 76:120)")
    p.add_argument("--step", type=int, default=2, help="Byte stride in inspect mode (default: 2)")
    p.add_argument("--max-diffs", type=int, default=8, help="Max changed runs printed per frame in diff mode (default: 8)")
    p.add_argument("--changes-only", action="store_true", help="In diff mode, suppress frames with 0 payload changes")
    p.add_argument("--log", action="store_true", help="Scrolling 1-line output in watch mode instead of in-place table")
    p.add_argument("--jsonl", action="store_true", help="Emit raw JSON Lines (header + watched fields or payload_hex)")
    p.add_argument("--csv-out", type=str, default=None, help="Also write raw CSV output to this file")
    p.add_argument("--from-start", action="store_true", help="Read from byte 0 instead of seeking near EOF")
    p.add_argument("--tail-frames", type=int, default=30, help="Frames before EOF when attaching to a growing file (default: 30)")
    p.add_argument("--once", action="store_true", help="Decode up to current EOF and exit")
    p.add_argument("--max-frames", type=int, default=50000, help="Max frames scanned in profile mode (default: 50000)")
    p.add_argument("--replay-hz", type=float, default=0.0, help="Pace offline playback at N frames/sec")
    p.add_argument("--poll", type=float, default=0.1, help="Live file poll interval in seconds (default: 0.1)")
    p.add_argument("--refresh", type=float, default=0.25, help="Min screen redraw interval in hex/watch modes (default: 0.25)")
    p.add_argument("--no-color", action="store_true", help="Disable ANSI colors")
    args = p.parse_args()

    if args.mux_val is not None and args.mux_byte is None:
        p.error("--mux-val requires --mux-byte OFFSET.")
    if args.mux_byte is not None and not (0 <= args.mux_byte < args.frame_len):
        p.error(f"--mux-byte must be in [0..{args.frame_len - 1}].")

    specs = [WatchSpec(s, args.frame_len) for s in args.watch]
    if args.mode is None:
        args.mode = "watch" if specs else "diff"
    if args.mode == "watch" and not specs:
        p.error("--mode watch requires at least one --watch OFFSET:TYPE specification.")
    if args.bin_file is None and args.watch_dir is None:
        args.watch_dir = "."

    run_stream(args, specs)


if __name__ == "__main__":
    main()
