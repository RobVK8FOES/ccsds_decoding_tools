#!/usr/bin/env python3
"""
build_live_replay_linux.py
Zero-dependency Linux Python 3.8+ builder & real-time live telemetry server
that parses one or more 596-byte CCSDS TM captures (.bin) from EUTELSAT-172B
(SCID 735) — plus optional companion .level.csv RF/Doppler log and .csv
ground-timestamp log — validates CCSDS CRC-16-CCITT on every frame with
automatic sliding byte-resync fallback, extracts ONLY mathematically proven
telemetry fields, and serves/writes a self-contained HTML5 Mission Control
dashboard.

Linux Port & Real-Time Live Mode:
    - Standard library only (Python 3.8+, zero pip installs).
    - POSIX-safe paths, LF line endings, and headless-safe --open handling.
    - Real-time --live tailing mode with built-in ThreadingHTTPServer,
      Server-Sent Events (/events), JSON fallback (/api/state, /api/delta),
      cross-chunk partial-frame buffering + sliding byte-resync, truncation /
      rotation recovery, optional --follow-latest, and incremental .level.csv
      tailing.
    - Full backward compatibility with offline single/multi-.bin HTML5 replay
      generation.

Original Windows v6 builder that parses one or more 596-byte CCSDS TM
captures (.bin) from EUTELSAT-172B (SCID 735) — plus optional companion .level.csv
RF/Doppler log and .csv ground-timestamp log — validates CCSDS CRC-16-CCITT on
every frame with automatic sliding byte-resync fallback, extracts ONLY
mathematically proven telemetry fields, and writes a self-contained, 100%
offline HTML5 Mission Control Live Replay (.html).

Proven Fixes & Upgrades in v6 (strict proven-only labeling; zero guessed ICD names):
    1. Gap-Boundary Preservation in Min/Max Decimation (Python + JS parity):
       Force-retains samples immediately before and after every telemetry gap
       (> 20 s) in decimate_minmax so high-rate curves (att_err, f92, q1750, m104)
       never lose data leading into or out of RF fades.
    2. Gap-Broken Canvas Strokes (Panel 4 Curves + Panel 1 Orbit Trails):
       Breaks stroke segments across every recorded gap in DATA.gaps instead of
       drawing misleading interpolated straight lines across multi-minute fades.
    3. Explicit GAP / NO DATA Detection When Scrubbing Inside Dropouts:
       Detects playhead inside any [g0, g1] gap, displays an amber "GAP (NO DATA)"
       topbar badge, and shows "Fr: GAP (MF --)" rather than fabricating frame
       numbers across CRC-corrupted intervals.
    4. Gaps Integrated into Panel 5 Event Log, Filter Chip & CSV Export:
       Logs every telemetry fade and inter-file stitch gap as a clickable Panel 5
       event with a dedicated "Gaps" filter chip and full CSV export support.
    5. Sliding CRC-16 Byte-Resync Fallback & Trailing-Byte Diagnostics (Python + JS):
       Automatically recovers from mid-stream non-mod-596 byte slips when CRC
       fails, and reports trailing remainder bytes, unvalidated tail bytes, and
       byte_resyncs in CLI and topbar badge tooltips.
    6. Multi-.bin Chronological Stitch Mode (CLI + In-Browser Multi-Drop):
       Accepts multiple .bin files (e.g. 24-70+ hr sequences), sorts them
       chronologically by OBC, validates matching SCID, marks inter-file spans as
       "stitch" gaps, and scales decimation budgets cleanly.
    7. Proven Per-Burn Gauss Verification & Quick-Jump Controls:
       Computes Gauss planetary checks for every 0x0077 burn window (actual vs.
       MF 2 @226 plan duration, observed vs. predicted da and |di| vector angle,
       plus @462 ramp count vs. MF 0 u32@386 delta) in CLI and Panel 6, and adds
       one-click Next Burn / Next Gap quick-jump buttons in the topbar.

Requirements:
    Python 3.8+ standard library only (no pip installs required).

Usage (Linux bash):
    chmod +x build_live_replay_linux.py

    # Offline single- or multi-file HTML5 replay
    python3 build_live_replay_linux.py capture.bin --open
    python3 build_live_replay_linux.py cap1.bin cap2.bin cap3.bin --out stitched.html --open

    # Real-time live tailing mode (serves dashboard + SSE stream)
    python3 build_live_replay_linux.py capture.bin --live --port 8765 --open
    python3 build_live_replay_linux.py capture.bin --live --host 0.0.0.0 --port 8765 --poll 0.5 --follow-latest
"""

import argparse
import csv
import json
import math
import os
import signal
import struct
import sys
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse


FRAME_LEN = 596
EARTH_EQ_RADIUS_KM = 6378.137
MU_EARTH_KM3_S2 = 398600.4418
SIDEREAL_RATE_RAD_S = 7.292115e-5
REC_OFFS = [142, 154, 166, 178, 190, 204, 216, 228, 240, 252, 266, 278, 290, 302, 314]
RAD_TO_ARCSEC = (180.0 / math.pi) * 3600.0
DEG = 180.0 / math.pi


def build_crc16_table():
    table = []
    for i in range(256):
        crc = i << 8
        for _ in range(8):
            crc = (((crc << 1) ^ 0x1021) & 0xFFFF) if (crc & 0x8000) else ((crc << 1) & 0xFFFF)
        table.append(crc)
    return table


CRC16_TABLE = build_crc16_table()


def verify_crc16(frame: bytes) -> bool:
    crc = 0xFFFF
    tbl = CRC16_TABLE
    for b in frame[:-2]:
        crc = ((crc << 8) ^ tbl[((crc >> 8) ^ b) & 0xFF]) & 0xFFFF
    expected = (frame[-2] << 8) | frame[-1]
    return crc == expected


def decode_1750a_32(b4: bytes) -> float:
    b0, b1, b2, b3 = b4[0], b4[1], b4[2], b4[3]
    m = (b0 << 16) | (b1 << 8) | b2
    if m >= 0x800000:
        m -= 0x1000000
    e = b3 - 256 if b3 >= 128 else b3
    return (m / 8388608.0) * math.ldexp(1.0, e)


def decode_clcw(val: int) -> dict:
    return {
        "raw": val,
        "vc": (val >> 18) & 0x3F,
        "cop": (val >> 24) & 3,
        "farm_b": (val >> 9) & 3,
        "no_rf": (val >> 15) & 1,
        "no_bl": (val >> 14) & 1,
        "lockout": (val >> 13) & 1,
        "wait": (val >> 12) & 1,
        "retx": (val >> 11) & 1,
        "nr": val & 0xFF,
    }


def scan_ccsds_frames(raw: bytes, stats: dict):
    """Yield (slot_idx, byte_pos, frame_bytes) for CRC-16 valid 596-B frames with byte-resync fallback."""
    n_raw = len(raw)
    stats["n_slots"] = n_raw // FRAME_LEN
    stats["rem_bytes"] = n_raw % FRAME_LEN
    stats["crc_valid"] = 0
    stats["crc_bad"] = 0
    stats["byte_resyncs"] = 0
    stats["trailing_bytes"] = 0

    pos = 0
    end = n_raw - FRAME_LEN
    hdr_b0 = None
    hdr_b1_hi = None
    last_valid_end = 0
    slot_idx = 0

    while pos <= end:
        fr = raw[pos:pos + FRAME_LEN]
        if verify_crc16(fr):
            if hdr_b0 is None:
                hdr_b0 = fr[0]
                hdr_b1_hi = fr[1] & 0xF0
            stats["crc_valid"] += 1
            last_valid_end = pos + FRAME_LEN
            yield slot_idx, pos, fr
            pos += FRAME_LEN
            slot_idx += 1
        else:
            stats["crc_bad"] += 1
            nxt_aligned = pos + FRAME_LEN
            # Fast path: single-frame bit error where next mod-596 frame is valid
            if nxt_aligned <= end and verify_crc16(raw[nxt_aligned:nxt_aligned + FRAME_LEN]):
                pos = nxt_aligned
                slot_idx += 1
                continue
            # Sliding byte-resync fallback inside (pos+1 .. pos+FRAME_LEN)
            resynced = False
            scan_lo = pos + 1
            scan_hi = min(end + 1, nxt_aligned)
            if hdr_b0 is not None:
                target = bytes((hdr_b0,))
                cand = raw.find(target, scan_lo, scan_hi)
                while cand != -1:
                    if (raw[cand + 1] & 0xF0) == hdr_b1_hi and verify_crc16(raw[cand:cand + FRAME_LEN]):
                        stats["byte_resyncs"] += 1
                        pos = cand
                        slot_idx += 1
                        resynced = True
                        break
                    cand = raw.find(target, cand + 1, scan_hi)
            else:
                for cand in range(scan_lo, scan_hi):
                    if (raw[cand] & 0xC0) == 0x00 and verify_crc16(raw[cand:cand + FRAME_LEN]):
                        stats["byte_resyncs"] += 1
                        pos = cand
                        slot_idx += 1
                        resynced = True
                        break
            if not resynced:
                pos = nxt_aligned
                slot_idx += 1

    stats["trailing_bytes"] = (n_raw - last_valid_end) if last_valid_end > 0 else n_raw


def peek_bin_start(bin_path: Path) -> dict:
    """Quickly read the first valid CCSDS frame from a .bin file for chronological sorting."""
    with bin_path.open("rb") as f:
        chunk = f.read(FRAME_LEN * 256)
    stats = {}
    for _, _, fr in scan_ccsds_frames(chunk, stats):
        b01 = (fr[0] << 8) | fr[1]
        return {
            "path": bin_path,
            "obc0": struct.unpack(">I", fr[12:16])[0],
            "scid": (b01 >> 4) & 0x3FF,
            "vcid": (b01 >> 1) & 0x7,
        }
    # Fallback to full scan if start has a long corrupt header
    raw = bin_path.read_bytes()
    for _, _, fr in scan_ccsds_frames(raw, stats):
        b01 = (fr[0] << 8) | fr[1]
        return {
            "path": bin_path,
            "obc0": struct.unpack(">I", fr[12:16])[0],
            "scid": (b01 >> 4) & 0x3FF,
            "vcid": (b01 >> 1) & 0x7,
        }
    raise RuntimeError(f"No CRC-16 valid CCSDS frames found in {bin_path.name}.")


def decimate_minmax(series: list, max_pts: int, val_cols: tuple, gap_thresh: float = 20.0) -> list:
    """Peak-preserving min/max decimation that strictly retains gap-boundary samples."""
    n = len(series)
    if n <= max_pts or max_pts < 8:
        return series
    keep = {0, n - 1}
    # 1. Force-retain both sides of every telemetry gap so curves never clip before/after fades
    if gap_thresh > 0:
        for idx in range(1, n):
            if (series[idx][0] - series[idx - 1][0]) > gap_thresh:
                keep.add(idx - 1)
                keep.add(idx)

    n_buckets = max(1, (max_pts - len(keep)) // (2 * len(val_cols)))
    n_buckets = max(1, min(n_buckets, n - 2))
    span = n - 2
    for b in range(n_buckets):
        i0 = 1 + (b * span) // n_buckets
        i1 = 1 + ((b + 1) * span) // n_buckets
        if i0 >= i1:
            continue
        for c in val_cols:
            lo_i = hi_i = i0
            lo_v = hi_v = series[i0][c]
            for k in range(i0 + 1, i1):
                v = series[k][c]
                if v < lo_v:
                    lo_v = v
                    lo_i = k
                if v > hi_v:
                    hi_v = v
                    hi_i = k
            keep.add(lo_i)
            keep.add(hi_i)
    return [series[idx] for idx in sorted(keep)]


def compact_burn460(burn460_all: list, max_pts: int = 1600) -> list:
    """Compact 1 Hz @460..487 series while preserving ALL step edges, gap boundaries, and @462 peaks/troughs."""
    n_b = len(burn460_all)
    if n_b == 0:
        return []
    nonflat = []
    for idx, rec in enumerate(burn460_all):
        if idx == 0 or idx == n_b - 1:
            nonflat.append(rec)
        else:
            prev_rec = burn460_all[idx - 1]
            next_rec = burn460_all[idx + 1]
            if ((rec[0] - prev_rec[0]) > 2 or (next_rec[0] - rec[0]) > 2
                    or rec[1:] != prev_rec[1:] or rec[1:] != next_rec[1:]):
                nonflat.append(rec)

    m = len(nonflat)
    if m <= max_pts:
        return nonflat

    keep = {0, m - 1}
    for idx in range(1, m):
        p = nonflat[idx - 1]
        c = nonflat[idx]
        is_step = (
            (c[0] - p[0]) > 2
            or c[5] != p[5]
            or abs(c[1] - p[1]) > 15
            or abs(c[2] - p[2]) > 50
            or abs(c[3] - p[3]) > 20
            or abs(c[4] - p[4]) > 50
        )
        if is_step:
            keep.add(idx - 1)
            keep.add(idx)

    for idx in range(1, m - 1):
        p1, c1, n1 = nonflat[idx - 1][1], nonflat[idx][1], nonflat[idx + 1][1]
        if (c1 >= p1 and c1 > n1) or (c1 <= p1 and c1 < n1):
            if (nonflat[idx][0] - nonflat[idx - 1][0]) <= 3 and (nonflat[idx + 1][0] - nonflat[idx][0]) <= 3:
                keep.add(idx)

    rem_budget = max(200, max_pts - len(keep))
    step = max(2, m // rem_budget)
    for idx in range(0, m, step):
        keep.add(idx)

    return [nonflat[idx] for idx in sorted(keep)]


def compute_burn_windows(
    burn_states: list,
    plan_events: list,
    orb_series: list,
    mf0_u32: list,
    burn460_all: list,
    duration_s: int,
) -> list:
    """Extract contiguous 0x0077 active windows with proven Gauss planetary & @462/@386 verification."""
    windows = []
    start_t = None
    for b in burn_states:
        if b["st"] == 0x0077 and start_t is None:
            start_t = b["t"]
        elif b["st"] != 0x0077 and start_t is not None:
            windows.append((start_t, b["t"]))
            start_t = None
    if start_t is not None:
        windows.append((start_t, float(duration_s)))

    out = []
    for t0, t1 in windows:
        dur_s = round(t1 - t0, 1)
        plan = None
        for p in plan_events:
            if p["t"] <= t0:
                plan = p
            else:
                break

        # Count @462 refill ramps (>50 net rise during active 0x0077 window)
        ramps = 0
        in_up = False
        up_start_v = 0
        prev_v = None
        for rec in burn460_all:
            rt = rec[0]
            if rt < t0 - 1 or rt > t1 + 1:
                continue
            v = rec[1]
            if prev_v is not None:
                if (v - prev_v) > 10 and not in_up:
                    in_up = True
                    up_start_v = prev_v
                elif (v - prev_v) <= 0 and in_up:
                    in_up = False
                    if (prev_v - up_start_v) > 50:
                        ramps += 1
            prev_v = v
        if in_up and prev_v is not None and (prev_v - up_start_v) > 50:
            ramps += 1

        # MF 0 u32@386 delta across [t0 - 30, t1 + 35]
        u386_pre = None
        u386_post = None
        for rec in mf0_u32:
            if rec[0] <= t0:
                u386_pre = rec[1]
            if rec[0] <= t1 + 35:
                u386_post = rec[1]
        u386_delta = (u386_post - u386_pre) if (u386_pre is not None and u386_post is not None) else None

        # Proven Gauss planetary equations check using MF 2 pre/mid/post orbit records
        gauss = None
        if plan is not None and orb_series:
            pre_o = None
            post_o = None
            mids = []
            for o in orb_series:
                if o[0] <= t0:
                    pre_o = o
                if t0 <= o[0] <= t1:
                    mids.append(o)
                if post_o is None and o[0] >= t1:
                    post_o = o
            if pre_o is not None and post_o is not None and mids:
                mid_o = mids[len(mids) // 2]
                a0 = pre_o[1]
                v_orb = math.sqrt(MU_EARTH_KM3_S2 / a0) * 1000.0
                da_pred = (2.0 * a0 * 1000.0 / v_orb) * plan["dv_e"]
                da_obs = (post_o[1] - pre_o[1]) * 1000.0
                u_mid = (mid_o[6] + mid_o[7]) % (2.0 * math.pi)
                dtheta = SIDEREAL_RATE_RAD_S * (plan["dur_s"] if plan["dur_s"] > 0 else dur_s)
                arc = (math.sin(dtheta / 2.0) / (dtheta / 2.0)) if dtheta > 1e-6 else 1.0
                dix_obs = post_o[4] - pre_o[4]
                diy_obs = post_o[5] - pre_o[5]
                dix_p = (plan["dv_n"] / v_orb) * math.cos(u_mid) * arc
                diy_p = (plan["dv_n"] / v_orb) * math.sin(u_mid) * arc
                di_obs = math.hypot(dix_obs, diy_obs)
                di_pred = math.hypot(dix_p, diy_p)
                ang_err = None
                if di_obs > 1e-7 and di_pred > 1e-7:
                    cos_a = max(-1.0, min(1.0, (dix_obs * dix_p + diy_obs * diy_p) / (di_obs * di_pred)))
                    ang_err = round(math.degrees(math.acos(cos_a)), 2)
                gauss = {
                    "da_pred_m": round(da_pred, 2),
                    "da_obs_m": round(da_obs, 2),
                    "di_pred_deg": round(di_pred * DEG, 5),
                    "di_obs_deg": round(di_obs * DEG, 5),
                    "di_err_deg": ang_err,
                }

        out.append({
            "t0": round(t0, 1),
            "t1": round(t1, 1),
            "dur_s": dur_s,
            "plan_dur_s": plan["dur_s"] if plan else None,
            "dv": [plan["dv_e"], plan["dv_n"], plan["dv_r"]] if plan else None,
            "ramps_462": ramps,
            "u386_delta": u386_delta,
            "gauss": gauss,
        })
    return out


def read_csv_unix0(csv_path: Path):
    """Fast single-row read of unix_s from companion decsat .csv (matches .bin frame 0)."""
    try:
        with csv_path.open("r", encoding="utf-8", errors="replace", newline="") as f:
            reader = csv.DictReader(f)
            for r in reader:
                u = float(r["unix_s"])
                if math.isfinite(u) and u > 1e9:
                    return round(u, 3)
    except (OSError, KeyError, ValueError, TypeError):
        return None
    return None


def parse_level_csv(level_path: Path, max_pts: int = 800, max_dt: float = None, ref_unix0: float = None) -> dict:
    """Parse companion decsat .level.csv into a clipped, NaN-safe RF series."""
    rows = []
    skipped_bad = 0
    with level_path.open("r", encoding="utf-8", errors="replace", newline="") as f:
        reader = csv.DictReader(f)
        for r in reader:
            try:
                u = float(r["unix_s"])
                off_hz = float(r["offset_hz"])
                cn0 = float(r["cn0_dbhz"])
                lvl = float(r["level_db"])
                lk_raw = float(r["locked"])
                if not (math.isfinite(u) and math.isfinite(off_hz) and math.isfinite(cn0)
                        and math.isfinite(lvl) and math.isfinite(lk_raw)):
                    skipped_bad += 1
                    continue
                lk = 1 if lk_raw >= 0.5 else 0
                rows.append((u, off_hz, cn0, lvl, lk))
            except (KeyError, ValueError, TypeError):
                skipped_bad += 1
                continue
    if not rows:
        return None

    raw_u0 = rows[0][0]
    u0 = ref_unix0 if (ref_unix0 is not None and math.isfinite(ref_unix0)) else raw_u0
    u1_raw = rows[-1][0]
    raw_span_s = max(0.0, u1_raw - u0)

    clipped_tail_s = 0.0
    if max_dt is not None and max_dt > 0:
        in_range = [r for r in rows if -1.0 <= (r[0] - u0) <= (max_dt + 1.0)]
        if in_range:
            if raw_span_s > max_dt + 2.0:
                clipped_tail_s = round(raw_span_s - max_dt, 1)
            use_rows = in_range
        else:
            use_rows = rows
    else:
        use_rows = rows

    unlock_spans = []
    u_start = None
    for u, _, _, _, lk in use_rows:
        dt = max(0.0, u - u0)
        if lk == 0 and u_start is None:
            u_start = dt
        elif lk == 1 and u_start is not None:
            unlock_spans.append([round(u_start, 2), round(dt, 2)])
            u_start = None
    if u_start is not None:
        end_dt = max(0.0, use_rows[-1][0] - u0)
        unlock_spans.append([round(u_start, 2), round(end_dt, 2)])

    step = max(1, len(use_rows) // max_pts)
    pts = []
    for idx in range(0, len(use_rows), step):
        u, off_hz, cn0, lvl, lk = use_rows[idx]
        dt = round(max(0.0, u - u0), 2)
        if max_dt is not None and dt > max_dt:
            dt = round(max_dt, 2)
        pts.append([dt, round(off_hz, 2), round(cn0, 2), round(lvl, 2), lk])
    if (len(use_rows) - 1) % step != 0:
        u, off_hz, cn0, lvl, lk = use_rows[-1]
        dt = round(max(0.0, u - u0), 2)
        if max_dt is not None and dt > max_dt:
            dt = round(max_dt, 2)
        pts.append([dt, round(off_hz, 2), round(cn0, 2), round(lvl, 2), lk])

    return {
        "file": level_path.name,
        "unix0": round(u0, 3),
        "unix1": round(use_rows[-1][0], 3),
        "anchored_csv": bool(ref_unix0 is not None),
        "rows": len(use_rows),
        "raw_rows": len(rows),
        "skipped_bad": skipped_bad,
        "clipped_tail_s": clipped_tail_s,
        "unlock_spans": unlock_spans,
        "pts": pts,  # [dt_s, offset_hz, cn0_dbhz, level_db, locked]
    }


def extract_proven_telemetry(bin_paths, level_path: Path = None, csv_path: Path = None) -> dict:
    """Parse one or more 596-byte CCSDS .bin files (auto-sorted chronologically by OBC)."""
    if isinstance(bin_paths, (str, Path)):
        paths = [Path(bin_paths)]
    else:
        paths = [Path(p) for p in bin_paths]
    if not paths:
        raise RuntimeError("No .bin files specified.")

    # Chronologically sort multiple .bin files by first valid OBC and verify SCID consistency
    peeks = [peek_bin_start(p) for p in paths]
    peeks.sort(key=lambda x: x["obc0"])
    scids = {pk["scid"] for pk in peeks}
    if len(scids) > 1:
        raise RuntimeError(f"Cannot stitch captures from multiple SCIDs: {sorted(scids)}")
    sorted_paths = [pk["path"] for pk in peeks]

    total_slots = 0
    total_valid = 0
    total_bad = 0
    total_resyncs = 0
    total_rem_bytes = 0
    total_trailing_bytes = 0
    sources = []

    gaps = []  # [t_prev, t_cur, missing_sec, kind] ("fade" or "stitch")
    obc_repeats = 0
    mcfc_jumps = 0

    scid = None
    vcid = None
    obc0 = None
    obc_end = None
    prev_obc = None
    prev_mcfc = None

    clcw_events = []
    prev_ocf = None
    first_clcw = None

    first_tc = None
    prev_tc = None
    tc_events = []

    first_ev124 = None
    prev_ev124_raw = None
    ev124_events = []

    mf0_u32_series = []
    last_mf0_u32_rec = None

    sun_series = []
    orb_series = []
    m15_series = []
    om13_series = []

    att_err_raw = []
    m104_raw = []
    plan_events = []
    last_plan_tuple = None

    burn_states = []
    prev_burn_st = None
    burn460_all = []

    q1750_raw = []
    f92_raw = []
    keyframes = []

    pending_quat = None
    global_fr_offset = 0

    for src_idx, bp in enumerate(sorted_paths):
        raw = bp.read_bytes()
        if len(raw) < FRAME_LEN * 28 and len(sorted_paths) == 1:
            raise RuntimeError(f"Capture too short: {len(raw) // FRAME_LEN} frames (need >= 28).")

        src_stats = {}
        src_obc0 = None
        src_obc_end = None
        at_file_boundary = (src_idx > 0)
        pending_quat = None

        for slot_i, _, fr in scan_ccsds_frames(raw, src_stats):
            i = global_fr_offset + slot_i
            b01 = (fr[0] << 8) | fr[1]
            if scid is None:
                scid = (b01 >> 4) & 0x3FF
                vcid = (b01 >> 1) & 0x7

            obc = struct.unpack(">I", fr[12:16])[0]
            if obc0 is None:
                obc0 = obc
            if src_obc0 is None:
                src_obc0 = obc
            # Guard against overlapping duplicate frames when stitching captures
            if prev_obc is not None and at_file_boundary and obc < prev_obc:
                continue

            mcfc = fr[2]
            if prev_mcfc is not None and ((mcfc - prev_mcfc) & 0xFF) != 1:
                mcfc_jumps += 1
            prev_mcfc = mcfc

            if prev_obc is not None:
                d_obc = obc - prev_obc
                if d_obc > 1:
                    g_kind = "stitch" if at_file_boundary else "fade"
                    gaps.append([prev_obc - obc0, obc - obc0, d_obc - 1, g_kind])
                elif d_obc == 0 and not at_file_boundary:
                    obc_repeats += 1
            at_file_boundary = False
            prev_obc = obc
            obc_end = obc
            src_obc_end = obc
            t_el = obc - obc0
            mf = fr[7]

            # 2 Hz Burn Block (bytes 460..487)
            w462, w464, w466 = struct.unpack(">3H", fr[462:468])
            st470, w472 = struct.unpack(">2H", fr[470:474])
            st486 = struct.unpack(">H", fr[486:488])[0]
            for half, st_val in ((0.0, st470), (0.5, st486)):
                if prev_burn_st is None or st_val != prev_burn_st:
                    burn_states.append({
                        "t": round(t_el + half, 1),
                        "obc": round(obc + half, 1),
                        "fr": i,
                        "st": st_val,
                    })
                    prev_burn_st = st_val
            burn460_all.append([t_el, w462, w464, w466, w472, st470])

            # On-board 16-bit TC counters (@18..19, @20..21)
            tc_rx, tc_ex = struct.unpack(">2H", fr[18:22])
            if first_tc is None:
                first_tc = {"rx": tc_rx, "ex": tc_ex}
            if prev_tc is not None and (tc_rx != prev_tc[0] or tc_ex != prev_tc[1]):
                t_tags = []
                if tc_rx != prev_tc[0]:
                    t_tags.append(f"TC_CNT1(@18) {prev_tc[0]}->{tc_rx}")
                if tc_ex != prev_tc[1]:
                    t_tags.append(f"TC_CNT2(@20) {prev_tc[1]}->{tc_ex}")
                tc_events.append({
                    "fr": i, "t": t_el, "obc": obc,
                    "rx": tc_rx, "ex": tc_ex, "ev": "; ".join(t_tags),
                })
            prev_tc = (tc_rx, tc_ex)

            # CLCW state & transitions (1 Hz, all standard CCSDS status bits)
            ocf = struct.unpack(">I", fr[590:594])[0]
            if first_clcw is None:
                first_clcw = decode_clcw(ocf)
                first_clcw["t"] = t_el
                first_clcw["fr"] = i
            if prev_ocf is not None and ocf != prev_ocf:
                cp = decode_clcw(prev_ocf)
                cc = decode_clcw(ocf)
                tags = []
                if cc["nr"] != cp["nr"]:
                    tags.append(f"TC_ACCEPTED N(R) {cp['nr']}->{cc['nr']}")
                if cc["no_bl"] != cp["no_bl"]:
                    tags.append("BITLOCK_ACQ" if cc["no_bl"] == 0 else "BITLOCK_LOST")
                if cc["no_rf"] != cp["no_rf"]:
                    tags.append("RF_LOST" if cc["no_rf"] == 1 else "RF_OK")
                if cc["lockout"] != cp["lockout"]:
                    tags.append("LOCKOUT_SET" if cc["lockout"] == 1 else "LOCKOUT_CLR")
                if cc["wait"] != cp["wait"]:
                    tags.append("WAIT_SET" if cc["wait"] == 1 else "WAIT_CLR")
                if cc["retx"] != cp["retx"]:
                    tags.append("RETX_SET" if cc["retx"] == 1 else "RETX_CLR")
                if cc["vc"] != cp["vc"]:
                    tags.append(f"VC {cp['vc']}->{cc['vc']}")
                if cc["farm_b"] != cp["farm_b"]:
                    tags.append(f"FARM-B {cp['farm_b']}->{cc['farm_b']}")
                if not tags:
                    tags.append(f"CLCW 0x{ocf:08X}")
                clcw_events.append({
                    "fr": i, "t": t_el, "obc": obc,
                    "hex": f"0x{ocf:08X}",
                    "no_rf": cc["no_rf"], "no_bl": cc["no_bl"],
                    "lockout": cc["lockout"], "wait": cc["wait"], "retx": cc["retx"],
                    "nr": cc["nr"], "vc": cc["vc"], "farm_b": cc["farm_b"],
                    "ev": "; ".join(tags),
                })
            prev_ocf = ocf

            # 1/7 Hz On-board Event / TC Timestamp Register (MF 0, 7, 14, 21 @124..135)
            if (mf % 7) == 0:
                ev_raw = fr[124:136]
                if ev_raw != prev_ev124_raw:
                    ev_obj = {
                        "fr": i,
                        "mf": mf,
                        "t": t_el,
                        "obc": obc,
                        "code": ev_raw[0:6].hex().upper(),
                        "u16_130": struct.unpack(">H", ev_raw[6:8])[0],
                        "obc_132": struct.unpack(">I", ev_raw[8:12])[0],
                    }
                    if first_ev124 is None:
                        first_ev124 = ev_obj
                    else:
                        ev124_events.append(ev_obj)
                    prev_ev124_raw = ev_raw

            # 0.25 Hz MF % 4 == 0: Attitude Error (@80/@84/@88), Raw @92/@96, 1750A Body Quat (@100..115)
            if (mf % 4) == 0:
                e80 = decode_1750a_32(fr[80:84])
                e84 = decode_1750a_32(fr[84:88])
                e88 = decode_1750a_32(fr[88:92])
                if (math.isfinite(e80) and math.isfinite(e84) and math.isfinite(e88)
                        and abs(e80) < 0.5 and abs(e84) < 0.5 and abs(e88) < 0.5):
                    att_err_raw.append([
                        t_el,
                        round(e80 * RAD_TO_ARCSEC, 2),
                        round(e84 * RAD_TO_ARCSEC, 2),
                        round(e88 * RAD_TO_ARCSEC, 2),
                    ])

                q17 = [decode_1750a_32(fr[o:o + 4]) for o in (100, 104, 108, 112)]
                if all(math.isfinite(v) for v in q17):
                    n17 = math.sqrt(sum(v * v for v in q17))
                    if 0.99 < n17 < 1.01:
                        q17 = [round(v / n17, 6) for v in q17]
                        q1750_raw.append([t_el, q17[0], q17[1], q17[2], q17[3]])

                v92 = decode_1750a_32(fr[92:96])
                v96 = decode_1750a_32(fr[96:100])
                if math.isfinite(v92) and math.isfinite(v96) and abs(v92) < 10.0 and abs(v96) < 10.0:
                    f92_raw.append([t_el, round(v92, 6), round(v96, 6)])

            # 0.25 Hz MF % 4 == 1: Raw 3-vector (@104, @108, @112)
            elif (mf % 4) == 1:
                v104 = decode_1750a_32(fr[104:108])
                v108 = decode_1750a_32(fr[108:112])
                v112 = decode_1750a_32(fr[112:116])
                if (math.isfinite(v104) and math.isfinite(v108) and math.isfinite(v112)
                        and abs(v104) < 100.0 and abs(v108) < 100.0 and abs(v112) < 100.0):
                    m104_raw.append([t_el, round(v104, 5), round(v108, 5), round(v112, 5)])

            # MF 0: Sun ECI unit vector (@170..181) & monotonic u32_be registers (@386/@394/@402/@410)
            if mf == 0:
                s = [decode_1750a_32(fr[o:o + 4]) for o in (170, 174, 178)]
                if all(math.isfinite(v) for v in s):
                    sn = math.sqrt(sum(v * v for v in s))
                    if 0.99 < sn < 1.01:
                        sun_series.append([t_el, round(s[0] / sn, 6), round(s[1] / sn, 6), round(s[2] / sn, 6)])
                u_vals = (
                    struct.unpack(">I", fr[386:390])[0],
                    struct.unpack(">I", fr[394:398])[0],
                    struct.unpack(">I", fr[402:406])[0],
                    struct.unpack(">I", fr[410:414])[0],
                )
                cur_u_rec = [t_el, u_vals[0], u_vals[1], u_vals[2], u_vals[3]]
                if not mf0_u32_series or mf0_u32_series[-1][1:] != list(u_vals):
                    mf0_u32_series.append(cur_u_rec)
                last_mf0_u32_rec = cur_u_rec

            # MF 2: Orbit elements & GMST (@146..173) + Proven RTN Delta-v Plan (@210..229)
            elif mf == 2:
                a_km = decode_1750a_32(fr[146:150]) / 1000.0
                ex = decode_1750a_32(fr[150:154])
                ey = decode_1750a_32(fr[154:158])
                ix = decode_1750a_32(fr[158:162])
                iy = decode_1750a_32(fr[162:166])
                lon = decode_1750a_32(fr[166:170])
                gmst = decode_1750a_32(fr[170:174])
                if (all(math.isfinite(v) for v in (a_km, ex, ey, ix, iy, lon, gmst))
                        and 35000.0 < a_km < 50000.0):
                    orb_series.append([
                        t_el,
                        round(a_km, 4),
                        float(f"{ex:.6e}"),
                        float(f"{ey:.6e}"),
                        float(f"{ix:.6e}"),
                        float(f"{iy:.6e}"),
                        round(lon, 7),
                        round(gmst, 7),
                    ])

                dv_e = decode_1750a_32(fr[210:214])
                dv_n = decode_1750a_32(fr[214:218])
                dv_r = decode_1750a_32(fr[218:222])
                f222 = decode_1750a_32(fr[222:226])
                dur_s = decode_1750a_32(fr[226:230])
                if (all(math.isfinite(v) for v in (dv_e, dv_n, dv_r, f222, dur_s))
                        and 0.0 <= dur_s < 86400.0 and abs(dv_e) < 100.0):
                    p_tup = (round(dv_e, 5), round(dv_n, 5), round(dv_r, 5), round(f222, 4), round(dur_s, 1))
                    if last_plan_tuple is None or any(abs(a - b) > 1e-4 for a, b in zip(p_tup, last_plan_tuple)):
                        plan_events.append({
                            "fr": i, "t": t_el, "obc": obc,
                            "dv_e": p_tup[0], "dv_n": p_tup[1], "dv_r": p_tup[2],
                            "f222": p_tup[3], "dur_s": p_tup[4],
                        })
                        last_plan_tuple = p_tup

            # MF 15: Body-frame Sun azimuth (@382, @390, @406) & rates (@346, @398)
            elif mf == 15:
                a382 = decode_1750a_32(fr[382:386])
                a390 = decode_1750a_32(fr[390:394])
                a406 = decode_1750a_32(fr[406:410])
                r346 = decode_1750a_32(fr[346:350])
                r398 = decode_1750a_32(fr[398:402])
                if all(math.isfinite(v) for v in (a382, a390, a406, r346, r398)):
                    m15_series.append([
                        t_el,
                        round(a382, 5),
                        round(a390, 5),
                        round(a406, 5),
                        float(f"{r346:.6e}"),
                        float(f"{r398:.6e}"),
                    ])

            # MF 12 or MF 26: 3 x IEEE float64 unit quaternions (@150, @222, @262)
            if mf in (12, 26):
                q1 = list(struct.unpack(">4d", fr[150:182]))
                q2 = list(struct.unpack(">4d", fr[222:254]))
                q3 = list(struct.unpack(">4d", fr[262:294]))
                q_ok = True
                q_normed = []
                for q in (q1, q2, q3):
                    if not all(math.isfinite(v) for v in q):
                        q_ok = False
                        break
                    nq = math.sqrt(sum(v * v for v in q))
                    if not (0.99 < nq < 1.01):
                        q_ok = False
                        break
                    q_normed.append([round(v / nq, 7) for v in q])
                if q_ok:
                    pending_quat = {
                        "fr": i, "t": t_el, "obc": obc, "mf": mf,
                        "q1": q_normed[0], "q2": q_normed[1], "q3": q_normed[2],
                    }
                else:
                    pending_quat = None

            # MF 13 or MF 27: 15 Star Tracker records (@142..325) + MF 13 pitch rate (@332)
            elif mf in (13, 27):
                if mf == 13:
                    om_val = decode_1750a_32(fr[332:336])
                    if math.isfinite(om_val) and abs(om_val) < 0.01:
                        om13_series.append([t_el, float(f"{om_val:.7e}")])
                if (pending_quat is not None
                        and pending_quat["mf"] == mf - 1
                        and (i - pending_quat["fr"]) == 1
                        and 0 <= (t_el - pending_quat["t"]) <= 1):
                    stars = []
                    for slot_i_st, o in enumerate(REC_OFFS):
                        hdr = struct.unpack(">I", fr[o:o + 4])[0]
                        tag = fr[o]
                        u16 = hdr & 0xFFFF
                        sx, sy = struct.unpack(">2f", fr[o + 4:o + 12])
                        head = 0 if (tag & 0xC0) == 0x40 else (1 if (tag & 0xC0) == 0x80 else -1)
                        if head >= 0 and math.isfinite(sx) and math.isfinite(sy) and abs(sx) <= 1.0 and abs(sy) <= 1.0:
                            stars.append([slot_i_st, head, u16, round(sx, 6), round(sy, 6)])

                    keyframes.append({
                        "fr": pending_quat["fr"],
                        "t": pending_quat["t"],
                        "obc": pending_quat["obc"],
                        "mf": pending_quat["mf"],
                        "q1": pending_quat["q1"],
                        "q2": pending_quat["q2"],
                        "q3": pending_quat["q3"],
                        "st": stars,
                    })
                    pending_quat = None

        total_slots += src_stats["n_slots"]
        total_valid += src_stats["crc_valid"]
        total_bad += src_stats["crc_bad"]
        total_resyncs += src_stats["byte_resyncs"]
        total_rem_bytes += src_stats["rem_bytes"]
        total_trailing_bytes += src_stats["trailing_bytes"]
        sources.append({
            "file": bp.name,
            "obc0": src_obc0,
            "obc_end": src_obc_end,
            "crc_valid": src_stats["crc_valid"],
            "crc_bad": src_stats["crc_bad"],
            "rem_bytes": src_stats["rem_bytes"],
            "byte_resyncs": src_stats["byte_resyncs"],
        })
        global_fr_offset += src_stats["n_slots"]

    if total_valid == 0 or not keyframes:
        raise RuntimeError(f"No valid CCSDS AOCS keyframes found ({total_valid}/{total_slots} CRC-valid).")

    # Continuous quaternion sign across keyframes
    for key in ("q1", "q2", "q3"):
        for idx in range(1, len(keyframes)):
            prev = keyframes[idx - 1][key]
            cur = keyframes[idx][key]
            if sum(a * b for a, b in zip(prev, cur)) < 0.0:
                keyframes[idx][key] = [-v for v in cur]

    # Align q1750[0] hemisphere to keyframes[0].q1 BEFORE chaining sign continuity
    if q1750_raw and keyframes:
        q1_ref = keyframes[0]["q1"]
        q17_0 = q1750_raw[0][1:]
        if sum(a * b for a, b in zip(q1_ref, q17_0)) < 0.0:
            q1750_raw[0] = [q1750_raw[0][0], -q17_0[0], -q17_0[1], -q17_0[2], -q17_0[3]]
        for idx in range(1, len(q1750_raw)):
            prev = q1750_raw[idx - 1][1:]
            cur = q1750_raw[idx][1:]
            if sum(a * b for a, b in zip(prev, cur)) < 0.0:
                q1750_raw[idx] = [q1750_raw[idx][0], -cur[0], -cur[1], -cur[2], -cur[3]]

    duration_s = (obc_end - obc0) if (obc0 is not None and obc_end is not None) else 0
    if last_mf0_u32_rec is not None and mf0_u32_series and mf0_u32_series[-1][0] != last_mf0_u32_rec[0]:
        mf0_u32_series.append(last_mf0_u32_rec)

    burn_windows = compute_burn_windows(burn_states, plan_events, orb_series, mf0_u32_series, burn460_all, duration_s)

    # Scale decimation budgets smoothly for multi-day stitched captures while preserving all gaps & peaks
    dur_scale = max(1.0, min(2.5, duration_s / 86400.0))
    att_err_series = decimate_minmax(att_err_raw, int(1800 * dur_scale), (1, 2, 3), gap_thresh=20.0)
    f92_series = decimate_minmax(f92_raw, int(1200 * dur_scale), (1, 2), gap_thresh=20.0)
    q1750_series = decimate_minmax(q1750_raw, int(1200 * dur_scale), (1, 2, 3, 4), gap_thresh=20.0)
    m104_series = decimate_minmax(m104_raw, int(1200 * dur_scale), (1, 2, 3), gap_thresh=20.0)
    burn_budget = min(4000, int(1600 * max(1.0, len(burn_windows) / 2.0)))
    burn460_compact = compact_burn460(burn460_all, max_pts=burn_budget)

    # Optional companion .csv auto-detect (from first chronological .bin if omitted)
    bin_unix0 = None
    first_bin = sorted_paths[0]
    if csv_path is None:
        auto_csv = first_bin.with_suffix(".csv")
        if auto_csv.is_file():
            csv_path = auto_csv
    if csv_path is not None and csv_path.is_file():
        bin_unix0 = read_csv_unix0(csv_path)

    # Optional companion .level.csv auto-detect (from first chronological .bin if omitted)
    rf_data = None
    if level_path is None and len(sorted_paths) == 1:
        auto_lvl = first_bin.with_suffix(".level.csv")
        if auto_lvl.is_file():
            level_path = auto_lvl
    if level_path is not None and level_path.is_file():
        rf_data = parse_level_csv(level_path, max_dt=duration_s, ref_unix0=bin_unix0)

    display_name = first_bin.name if len(sorted_paths) == 1 else f"{first_bin.stem} (+{len(sorted_paths)-1} stitched)"

    return {
        "schema": 6,
        "file": display_name,
        "sources": sources,
        "scid": scid,
        "vcid": vcid,
        "n_frames": total_slots,
        "crc_valid": total_valid,
        "crc_bad": total_bad,
        "byte_resyncs": total_resyncs,
        "rem_bytes": total_rem_bytes,
        "trailing_bytes": total_trailing_bytes,
        "gaps": gaps,
        "obc_repeats": obc_repeats,
        "mcfc_jumps": mcfc_jumps,
        "obc0": obc0,
        "obc_end": obc_end,
        "duration_s": duration_s,
        "bin_unix0": bin_unix0,
        "first_clcw": first_clcw,
        "clcw_events": clcw_events,
        "first_tc": first_tc,
        "tc_events": tc_events,
        "first_ev124": first_ev124,
        "ev124_events": ev124_events,
        "mf0_u32": mf0_u32_series,
        "plan_events": plan_events,
        "burn_states": burn_states,
        "burn_windows": burn_windows,
        "burn460": burn460_compact,
        "att_err": att_err_series,
        "att_err_raw_n": len(att_err_raw),
        "m104": m104_series,
        "keyframes": keyframes,
        "orb_series": orb_series,
        "sun_series": sun_series,
        "m15_series": m15_series,
        "om13_series": om13_series,
        "q1750": q1750_series,
        "f92": f92_series,
        "rf": rf_data,
    }



def safe_open_browser(url: str) -> None:
    """Open URL in default browser without crashing on headless Linux systems."""
    if sys.platform.startswith("linux"):
        has_display = bool(os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY"))
        if not has_display:
            print(f"[INFO] Headless environment (no DISPLAY/WAYLAND_DISPLAY); open manually: {url}")
            return
    try:
        opened = webbrowser.open(url)
        if not opened:
            print(f"[INFO] Could not launch browser automatically; open manually: {url}")
    except Exception as exc:
        print(f"[INFO] Browser launch skipped ({exc}); open manually: {url}")


class StreamingFrameScanner:
    """Incremental 596-byte CCSDS frame scanner with cross-chunk byte-resync."""

    def __init__(self):
        self.buf = bytearray()
        self.hdr_b0 = None
        self.hdr_b1_hi = None
        self.slot_idx = 0
        self.crc_valid = 0
        self.crc_bad = 0
        self.byte_resyncs = 0
        self.rem_bytes = 0
        self.trailing_bytes = 0

    def reset(self):
        self.buf.clear()
        self.hdr_b0 = None
        self.hdr_b1_hi = None
        self.slot_idx = 0
        self.crc_valid = 0
        self.crc_bad = 0
        self.byte_resyncs = 0
        self.rem_bytes = 0
        self.trailing_bytes = 0

    def feed(self, chunk: bytes, flush: bool = False) -> list:
        """Feed newly read bytes and return list of (slot_idx, frame_bytes)."""
        if chunk:
            self.buf.extend(chunk)
        out = []
        pos = 0
        buf = self.buf
        n = len(buf)
        hdr_b0 = self.hdr_b0
        hdr_b1_hi = self.hdr_b1_hi

        while pos + FRAME_LEN <= n:
            fr = bytes(buf[pos:pos + FRAME_LEN])
            if verify_crc16(fr):
                if hdr_b0 is None:
                    hdr_b0 = fr[0]
                    hdr_b1_hi = fr[1] & 0xF0
                    self.hdr_b0 = hdr_b0
                    self.hdr_b1_hi = hdr_b1_hi
                self.crc_valid += 1
                out.append((self.slot_idx, fr))
                pos += FRAME_LEN
                self.slot_idx += 1
            else:
                # If we do not yet have a second frame in the buffer and are not flushing,
                # wait for more bytes so cross-chunk byte-resync can succeed cleanly.
                if not flush and (pos + 2 * FRAME_LEN > n):
                    break

                self.crc_bad += 1
                nxt_aligned = pos + FRAME_LEN
                if nxt_aligned + FRAME_LEN <= n and verify_crc16(bytes(buf[nxt_aligned:nxt_aligned + FRAME_LEN])):
                    pos = nxt_aligned
                    self.slot_idx += 1
                    continue

                resynced = False
                scan_lo = pos + 1
                scan_hi = min(n - FRAME_LEN + 1, nxt_aligned)
                if hdr_b0 is not None:
                    cand = buf.find(hdr_b0, scan_lo, scan_hi)
                    while cand != -1:
                        if ((buf[cand + 1] & 0xF0) == hdr_b1_hi
                                and verify_crc16(bytes(buf[cand:cand + FRAME_LEN]))):
                            self.byte_resyncs += 1
                            pos = cand
                            self.slot_idx += 1
                            resynced = True
                            break
                        cand = buf.find(hdr_b0, cand + 1, scan_hi)
                else:
                    for cand in range(scan_lo, scan_hi):
                        if (buf[cand] & 0xC0) == 0x00 and verify_crc16(bytes(buf[cand:cand + FRAME_LEN])):
                            self.byte_resyncs += 1
                            pos = cand
                            self.slot_idx += 1
                            resynced = True
                            break
                if not resynced:
                    pos = nxt_aligned
                    self.slot_idx += 1

        if pos > 0:
            del buf[:pos]
        self.trailing_bytes = len(buf)
        self.rem_bytes = len(buf) % FRAME_LEN
        return out


class LiveLevelCsvTailer:
    """Incrementally tails a companion .level.csv file with partial-line buffering."""

    def __init__(self, path: Path):
        self.path = path
        self.offset = 0
        self.partial = ""
        self.header = None
        self.rows = []  # (u, off_hz, cn0, lvl, lk)
        self.skipped_bad = 0
        self.raw_u0 = None

    def reset(self):
        self.offset = 0
        self.partial = ""
        self.header = None
        self.rows.clear()
        self.skipped_bad = 0
        self.raw_u0 = None

    def poll(self) -> int:
        if not self.path or not self.path.is_file():
            return 0
        try:
            st = self.path.stat()
        except OSError:
            return 0
        if st.st_size < self.offset:
            self.reset()
        if st.st_size == self.offset:
            return 0
        try:
            with self.path.open("r", encoding="utf-8", errors="replace", newline="") as f:
                f.seek(self.offset)
                chunk = f.read()
                self.offset = f.tell()
        except OSError:
            return 0
        if not chunk:
            return 0

        data = self.partial + chunk
        lines = data.splitlines(keepends=True)
        if lines and not (lines[-1].endswith("\n") or lines[-1].endswith("\r")):
            self.partial = lines.pop()
        else:
            self.partial = ""

        added = 0
        for line in lines:
            line = line.strip()
            if not line:
                continue
            if self.header is None:
                self.header = [c.strip() for c in line.split(",")]
                continue
            cols = line.split(",")
            row_map = dict(zip(self.header, cols))
            try:
                u = float(row_map["unix_s"])
                off_hz = float(row_map["offset_hz"])
                cn0 = float(row_map["cn0_dbhz"])
                lvl = float(row_map.get("level_db", 0.0))
                lk_raw = float(row_map.get("locked", 1.0))
                if not (math.isfinite(u) and math.isfinite(off_hz) and math.isfinite(cn0)
                        and math.isfinite(lvl) and math.isfinite(lk_raw)):
                    self.skipped_bad += 1
                    continue
                if self.raw_u0 is None:
                    self.raw_u0 = u
                self.rows.append((u, off_hz, cn0, lvl, 1 if lk_raw >= 0.5 else 0))
                added += 1
            except (KeyError, ValueError, TypeError):
                self.skipped_bad += 1
        return added

    def build_rf_dict(self, max_pts: int = 800, max_dt: float = None, ref_unix0: float = None) -> dict:
        if not self.rows:
            return None
        u0 = ref_unix0 if (ref_unix0 is not None and math.isfinite(ref_unix0)) else self.rows[0][0]
        u1_raw = self.rows[-1][0]
        raw_span_s = max(0.0, u1_raw - u0)
        clipped_tail_s = 0.0
        if max_dt is not None and max_dt > 0:
            in_range = [r for r in self.rows if -1.0 <= (r[0] - u0) <= (max_dt + 1.0)]
            if in_range:
                if raw_span_s > max_dt + 2.0:
                    clipped_tail_s = round(raw_span_s - max_dt, 1)
                use_rows = in_range
            else:
                use_rows = self.rows
        else:
            use_rows = self.rows

        unlock_spans = []
        u_start = None
        for u, _, _, _, lk in use_rows:
            dt = max(0.0, u - u0)
            if lk == 0 and u_start is None:
                u_start = dt
            elif lk == 1 and u_start is not None:
                unlock_spans.append([round(u_start, 2), round(dt, 2)])
                u_start = None
        if u_start is not None:
            unlock_spans.append([round(u_start, 2), round(max(0.0, use_rows[-1][0] - u0), 2)])

        step = max(1, len(use_rows) // max_pts)
        pts = []
        for idx in range(0, len(use_rows), step):
            u, off_hz, cn0, lvl, lk = use_rows[idx]
            dt = round(max(0.0, u - u0), 2)
            if max_dt is not None and dt > max_dt:
                dt = round(max_dt, 2)
            pts.append([dt, round(off_hz, 2), round(cn0, 2), round(lvl, 2), lk])
        if (len(use_rows) - 1) % step != 0:
            u, off_hz, cn0, lvl, lk = use_rows[-1]
            dt = round(max(0.0, u - u0), 2)
            if max_dt is not None and dt > max_dt:
                dt = round(max_dt, 2)
            pts.append([dt, round(off_hz, 2), round(cn0, 2), round(lvl, 2), lk])

        return {
            "file": self.path.name,
            "unix0": round(u0, 3),
            "unix1": round(use_rows[-1][0], 3),
            "anchored_csv": bool(ref_unix0 is not None),
            "rows": len(use_rows),
            "raw_rows": len(self.rows),
            "skipped_bad": self.skipped_bad,
            "clipped_tail_s": clipped_tail_s,
            "unlock_spans": unlock_spans,
            "pts": pts,
        }


class TelemetryAccumulator:
    """Incremental proven v6 CCSDS telemetry decoder shared by offline & live modes."""

    def __init__(self, display_name: str):
        self.display_name = display_name
        self.scid = None
        self.vcid = None
        self.obc0 = None
        self.obc_end = None
        self.prev_obc = None
        self.prev_mcfc = None
        self.obc_repeats = 0
        self.mcfc_jumps = 0
        self.gaps = []

        self.clcw_events = []
        self.prev_ocf = None
        self.first_clcw = None

        self.first_tc = None
        self.prev_tc = None
        self.tc_events = []

        self.first_ev124 = None
        self.prev_ev124_raw = None
        self.ev124_events = []

        self.mf0_u32_series = []
        self.last_mf0_u32_rec = None

        self.sun_series = []
        self.orb_series = []
        self.m15_series = []
        self.om13_series = []

        self.att_err_raw = []
        self.m104_raw = []
        self.plan_events = []
        self.last_plan_tuple = None

        self.burn_states = []
        self.prev_burn_st = None
        self.burn460_all = []

        self.q1750_raw = []
        self.f92_raw = []
        self.keyframes = []
        self.pending_quat = None
        self._q1750_aligned = False

        self.total_slots = 0
        self.total_valid = 0
        self.total_bad = 0
        self.total_resyncs = 0
        self.total_rem_bytes = 0
        self.total_trailing_bytes = 0
        self.sources = []
        self.bin_unix0 = None
        self.rf_data = None
        self._last_frame_idx = -1

    def _align_q1750_tail(self):
        if not self.q1750_raw or not self.keyframes:
            return
        if not self._q1750_aligned:
            q1_ref = self.keyframes[0]["q1"]
            q17_0 = self.q1750_raw[0][1:]
            if sum(a * b for a, b in zip(q1_ref, q17_0)) < 0.0:
                self.q1750_raw[0] = [self.q1750_raw[0][0], -q17_0[0], -q17_0[1], -q17_0[2], -q17_0[3]]
            for idx in range(1, len(self.q1750_raw)):
                prev = self.q1750_raw[idx - 1][1:]
                cur = self.q1750_raw[idx][1:]
                if sum(a * b for a, b in zip(prev, cur)) < 0.0:
                    self.q1750_raw[idx] = [self.q1750_raw[idx][0], -cur[0], -cur[1], -cur[2], -cur[3]]
            self._q1750_aligned = True

    def process_frame(self, i: int, fr: bytes, at_file_boundary: bool = False) -> bool:
        b01 = (fr[0] << 8) | fr[1]
        if self.scid is None:
            self.scid = (b01 >> 4) & 0x3FF
            self.vcid = (b01 >> 1) & 0x7

        obc = struct.unpack(">I", fr[12:16])[0]
        if self.obc0 is None:
            self.obc0 = obc
        if self.prev_obc is not None and at_file_boundary and obc < self.prev_obc:
            return False

        mcfc = fr[2]
        if self.prev_mcfc is not None and ((mcfc - self.prev_mcfc) & 0xFF) != 1:
            self.mcfc_jumps += 1
        self.prev_mcfc = mcfc

        if self.prev_obc is not None:
            d_obc = obc - self.prev_obc
            if d_obc > 1:
                g_kind = "stitch" if at_file_boundary else "fade"
                self.gaps.append([self.prev_obc - self.obc0, obc - self.obc0, d_obc - 1, g_kind])
            elif d_obc == 0 and not at_file_boundary:
                self.obc_repeats += 1
        self.prev_obc = obc
        self.obc_end = obc
        self._last_frame_idx = i
        t_el = obc - self.obc0
        mf = fr[7]

        # 2 Hz Burn Block (bytes 460..487)
        w462, w464, w466 = struct.unpack(">3H", fr[462:468])
        st470, w472 = struct.unpack(">2H", fr[470:474])
        st486 = struct.unpack(">H", fr[486:488])[0]
        for half, st_val in ((0.0, st470), (0.5, st486)):
            if self.prev_burn_st is None or st_val != self.prev_burn_st:
                self.burn_states.append({
                    "t": round(t_el + half, 1),
                    "obc": round(obc + half, 1),
                    "fr": i,
                    "st": st_val,
                })
                self.prev_burn_st = st_val
        self.burn460_all.append([t_el, w462, w464, w466, w472, st470])

        # On-board 16-bit TC counters (@18..19, @20..21)
        tc_rx, tc_ex = struct.unpack(">2H", fr[18:22])
        if self.first_tc is None:
            self.first_tc = {"rx": tc_rx, "ex": tc_ex}
        if self.prev_tc is not None and (tc_rx != self.prev_tc[0] or tc_ex != self.prev_tc[1]):
            t_tags = []
            if tc_rx != self.prev_tc[0]:
                t_tags.append(f"TC_CNT1(@18) {self.prev_tc[0]}->{tc_rx}")
            if tc_ex != self.prev_tc[1]:
                t_tags.append(f"TC_CNT2(@20) {self.prev_tc[1]}->{tc_ex}")
            self.tc_events.append({
                "fr": i, "t": t_el, "obc": obc,
                "rx": tc_rx, "ex": tc_ex, "ev": "; ".join(t_tags),
            })
        self.prev_tc = (tc_rx, tc_ex)

        # CLCW state & transitions (1 Hz)
        ocf = struct.unpack(">I", fr[590:594])[0]
        if self.first_clcw is None:
            self.first_clcw = decode_clcw(ocf)
            self.first_clcw["t"] = t_el
            self.first_clcw["fr"] = i
        if self.prev_ocf is not None and ocf != self.prev_ocf:
            cp = decode_clcw(self.prev_ocf)
            cc = decode_clcw(ocf)
            tags = []
            if cc["nr"] != cp["nr"]:
                tags.append(f"TC_ACCEPTED N(R) {cp['nr']}->{cc['nr']}")
            if cc["no_bl"] != cp["no_bl"]:
                tags.append("BITLOCK_ACQ" if cc["no_bl"] == 0 else "BITLOCK_LOST")
            if cc["no_rf"] != cp["no_rf"]:
                tags.append("RF_LOST" if cc["no_rf"] == 1 else "RF_OK")
            if cc["lockout"] != cp["lockout"]:
                tags.append("LOCKOUT_SET" if cc["lockout"] == 1 else "LOCKOUT_CLR")
            if cc["wait"] != cp["wait"]:
                tags.append("WAIT_SET" if cc["wait"] == 1 else "WAIT_CLR")
            if cc["retx"] != cp["retx"]:
                tags.append("RETX_SET" if cc["retx"] == 1 else "RETX_CLR")
            if cc["vc"] != cp["vc"]:
                tags.append(f"VC {cp['vc']}->{cc['vc']}")
            if cc["farm_b"] != cp["farm_b"]:
                tags.append(f"FARM-B {cp['farm_b']}->{cc['farm_b']}")
            if not tags:
                tags.append(f"CLCW 0x{ocf:08X}")
            self.clcw_events.append({
                "fr": i, "t": t_el, "obc": obc,
                "hex": f"0x{ocf:08X}",
                "no_rf": cc["no_rf"], "no_bl": cc["no_bl"],
                "lockout": cc["lockout"], "wait": cc["wait"], "retx": cc["retx"],
                "nr": cc["nr"], "vc": cc["vc"], "farm_b": cc["farm_b"],
                "ev": "; ".join(tags),
            })
        self.prev_ocf = ocf

        # 1/7 Hz On-board Event / TC Timestamp Register (MF 0, 7, 14, 21 @124..135)
        if (mf % 7) == 0:
            ev_raw = fr[124:136]
            if ev_raw != self.prev_ev124_raw:
                ev_obj = {
                    "fr": i,
                    "mf": mf,
                    "t": t_el,
                    "obc": obc,
                    "code": ev_raw[0:6].hex().upper(),
                    "u16_130": struct.unpack(">H", ev_raw[6:8])[0],
                    "obc_132": struct.unpack(">I", ev_raw[8:12])[0],
                }
                if self.first_ev124 is None:
                    self.first_ev124 = ev_obj
                else:
                    self.ev124_events.append(ev_obj)
                self.prev_ev124_raw = ev_raw

        # 0.25 Hz MF % 4 == 0: Attitude Error (@80/@84/@88), Raw @92/@96, 1750A Body Quat (@100..115)
        if (mf % 4) == 0:
            e80 = decode_1750a_32(fr[80:84])
            e84 = decode_1750a_32(fr[84:88])
            e88 = decode_1750a_32(fr[88:92])
            if (math.isfinite(e80) and math.isfinite(e84) and math.isfinite(e88)
                    and abs(e80) < 0.5 and abs(e84) < 0.5 and abs(e88) < 0.5):
                self.att_err_raw.append([
                    t_el,
                    round(e80 * RAD_TO_ARCSEC, 2),
                    round(e84 * RAD_TO_ARCSEC, 2),
                    round(e88 * RAD_TO_ARCSEC, 2),
                ])

            q17 = [decode_1750a_32(fr[o:o + 4]) for o in (100, 104, 108, 112)]
            if all(math.isfinite(v) for v in q17):
                n17 = math.sqrt(sum(v * v for v in q17))
                if 0.99 < n17 < 1.01:
                    q17 = [round(v / n17, 6) for v in q17]
                    if self._q1750_aligned and self.q1750_raw:
                        prev = self.q1750_raw[-1][1:]
                        if sum(a * b for a, b in zip(prev, q17)) < 0.0:
                            q17 = [-v for v in q17]
                    self.q1750_raw.append([t_el, q17[0], q17[1], q17[2], q17[3]])

            v92 = decode_1750a_32(fr[92:96])
            v96 = decode_1750a_32(fr[96:100])
            if math.isfinite(v92) and math.isfinite(v96) and abs(v92) < 10.0 and abs(v96) < 10.0:
                self.f92_raw.append([t_el, round(v92, 6), round(v96, 6)])

        # 0.25 Hz MF % 4 == 1: Raw 3-vector (@104, @108, @112)
        elif (mf % 4) == 1:
            v104 = decode_1750a_32(fr[104:108])
            v108 = decode_1750a_32(fr[108:112])
            v112 = decode_1750a_32(fr[112:116])
            if (math.isfinite(v104) and math.isfinite(v108) and math.isfinite(v112)
                    and abs(v104) < 100.0 and abs(v108) < 100.0 and abs(v112) < 100.0):
                self.m104_raw.append([t_el, round(v104, 5), round(v108, 5), round(v112, 5)])

        # MF 0: Sun ECI unit vector (@170..181) & monotonic u32_be registers
        if mf == 0:
            s = [decode_1750a_32(fr[o:o + 4]) for o in (170, 174, 178)]
            if all(math.isfinite(v) for v in s):
                sn = math.sqrt(sum(v * v for v in s))
                if 0.99 < sn < 1.01:
                    self.sun_series.append([t_el, round(s[0] / sn, 6), round(s[1] / sn, 6), round(s[2] / sn, 6)])
            u_vals = (
                struct.unpack(">I", fr[386:390])[0],
                struct.unpack(">I", fr[394:398])[0],
                struct.unpack(">I", fr[402:406])[0],
                struct.unpack(">I", fr[410:414])[0],
            )
            cur_u_rec = [t_el, u_vals[0], u_vals[1], u_vals[2], u_vals[3]]
            if not self.mf0_u32_series or self.mf0_u32_series[-1][1:] != list(u_vals):
                self.mf0_u32_series.append(cur_u_rec)
            self.last_mf0_u32_rec = cur_u_rec

        # MF 2: Orbit elements & GMST (@146..173) + RTN Delta-v Plan (@210..229)
        elif mf == 2:
            a_km = decode_1750a_32(fr[146:150]) / 1000.0
            ex = decode_1750a_32(fr[150:154])
            ey = decode_1750a_32(fr[154:158])
            ix = decode_1750a_32(fr[158:162])
            iy = decode_1750a_32(fr[162:166])
            lon = decode_1750a_32(fr[166:170])
            gmst = decode_1750a_32(fr[170:174])
            if (all(math.isfinite(v) for v in (a_km, ex, ey, ix, iy, lon, gmst))
                    and 35000.0 < a_km < 50000.0):
                self.orb_series.append([
                    t_el,
                    round(a_km, 4),
                    float(f"{ex:.6e}"),
                    float(f"{ey:.6e}"),
                    float(f"{ix:.6e}"),
                    float(f"{iy:.6e}"),
                    round(lon, 7),
                    round(gmst, 7),
                ])

            dv_e = decode_1750a_32(fr[210:214])
            dv_n = decode_1750a_32(fr[214:218])
            dv_r = decode_1750a_32(fr[218:222])
            f222 = decode_1750a_32(fr[222:226])
            dur_s = decode_1750a_32(fr[226:230])
            if (all(math.isfinite(v) for v in (dv_e, dv_n, dv_r, f222, dur_s))
                    and 0.0 <= dur_s < 86400.0 and abs(dv_e) < 100.0):
                p_tup = (round(dv_e, 5), round(dv_n, 5), round(dv_r, 5), round(f222, 4), round(dur_s, 1))
                if self.last_plan_tuple is None or any(abs(a - b) > 1e-4 for a, b in zip(p_tup, self.last_plan_tuple)):
                    self.plan_events.append({
                        "fr": i, "t": t_el, "obc": obc,
                        "dv_e": p_tup[0], "dv_n": p_tup[1], "dv_r": p_tup[2],
                        "f222": p_tup[3], "dur_s": p_tup[4],
                    })
                    self.last_plan_tuple = p_tup

        # MF 15: Body-frame Sun azimuth (@382, @390, @406) & rates (@346, @398)
        elif mf == 15:
            a382 = decode_1750a_32(fr[382:386])
            a390 = decode_1750a_32(fr[390:394])
            a406 = decode_1750a_32(fr[406:410])
            r346 = decode_1750a_32(fr[346:350])
            r398 = decode_1750a_32(fr[398:402])
            if all(math.isfinite(v) for v in (a382, a390, a406, r346, r398)):
                self.m15_series.append([
                    t_el,
                    round(a382, 5),
                    round(a390, 5),
                    round(a406, 5),
                    float(f"{r346:.6e}"),
                    float(f"{r398:.6e}"),
                ])

        # MF 12 or MF 26: 3 x IEEE float64 unit quaternions (@150, @222, @262)
        if mf in (12, 26):
            q1 = list(struct.unpack(">4d", fr[150:182]))
            q2 = list(struct.unpack(">4d", fr[222:254]))
            q3 = list(struct.unpack(">4d", fr[262:294]))
            q_ok = True
            q_normed = []
            for q in (q1, q2, q3):
                if not all(math.isfinite(v) for v in q):
                    q_ok = False
                    break
                nq = math.sqrt(sum(v * v for v in q))
                if not (0.99 < nq < 1.01):
                    q_ok = False
                    break
                q_normed.append([round(v / nq, 7) for v in q])
            if q_ok:
                self.pending_quat = {
                    "fr": i, "t": t_el, "obc": obc, "mf": mf,
                    "q1": q_normed[0], "q2": q_normed[1], "q3": q_normed[2],
                }
            else:
                self.pending_quat = None

        # MF 13 or MF 27: 15 Star Tracker records (@142..325) + MF 13 pitch rate (@332)
        elif mf in (13, 27):
            if mf == 13:
                om_val = decode_1750a_32(fr[332:336])
                if math.isfinite(om_val) and abs(om_val) < 0.01:
                    self.om13_series.append([t_el, float(f"{om_val:.7e}")])
            if (self.pending_quat is not None
                    and self.pending_quat["mf"] == mf - 1
                    and (i - self.pending_quat["fr"]) == 1
                    and 0 <= (t_el - self.pending_quat["t"]) <= 1):
                stars = []
                for slot_i_st, o in enumerate(REC_OFFS):
                    hdr = struct.unpack(">I", fr[o:o + 4])[0]
                    tag = fr[o]
                    u16 = hdr & 0xFFFF
                    sx, sy = struct.unpack(">2f", fr[o + 4:o + 12])
                    head = 0 if (tag & 0xC0) == 0x40 else (1 if (tag & 0xC0) == 0x80 else -1)
                    if head >= 0 and math.isfinite(sx) and math.isfinite(sy) and abs(sx) <= 1.0 and abs(sy) <= 1.0:
                        stars.append([slot_i_st, head, u16, round(sx, 6), round(sy, 6)])

                kf = {
                    "fr": self.pending_quat["fr"],
                    "t": self.pending_quat["t"],
                    "obc": self.pending_quat["obc"],
                    "mf": self.pending_quat["mf"],
                    "q1": self.pending_quat["q1"],
                    "q2": self.pending_quat["q2"],
                    "q3": self.pending_quat["q3"],
                    "st": stars,
                }
                # Maintain continuous quaternion sign across keyframes incrementally
                if self.keyframes:
                    prev_kf = self.keyframes[-1]
                    for key in ("q1", "q2", "q3"):
                        if sum(a * b for a, b in zip(prev_kf[key], kf[key])) < 0.0:
                            kf[key] = [-v for v in kf[key]]
                self.keyframes.append(kf)
                self._align_q1750_tail()
                self.pending_quat = None
        return True

    def _effective_mf0_u32(self) -> list:
        out = list(self.mf0_u32_series)
        if self.last_mf0_u32_rec is not None and out and out[-1][0] != self.last_mf0_u32_rec[0]:
            out.append(self.last_mf0_u32_rec)
        return out

    def to_snapshot(self, live_rf: dict = None) -> dict:
        duration_s = (self.obc_end - self.obc0) if (self.obc0 is not None and self.obc_end is not None) else 0
        mf0_u32 = self._effective_mf0_u32()
        burn_windows = compute_burn_windows(
            self.burn_states, self.plan_events, self.orb_series, mf0_u32, self.burn460_all, duration_s
        )
        dur_scale = max(1.0, min(2.5, duration_s / 86400.0))
        att_err_series = decimate_minmax(self.att_err_raw, int(1800 * dur_scale), (1, 2, 3), gap_thresh=20.0)
        f92_series = decimate_minmax(self.f92_raw, int(1200 * dur_scale), (1, 2), gap_thresh=20.0)
        q1750_series = decimate_minmax(self.q1750_raw, int(1200 * dur_scale), (1, 2, 3, 4), gap_thresh=20.0)
        m104_series = decimate_minmax(self.m104_raw, int(1200 * dur_scale), (1, 2, 3), gap_thresh=20.0)
        burn_budget = min(4000, int(1600 * max(1.0, len(burn_windows) / 2.0)))
        burn460_compact = compact_burn460(self.burn460_all, max_pts=burn_budget)

        return {
            "schema": 6,
            "file": self.display_name,
            "sources": list(self.sources),
            "scid": self.scid if self.scid is not None else 0,
            "vcid": self.vcid if self.vcid is not None else 0,
            "n_frames": self.total_slots,
            "crc_valid": self.total_valid,
            "crc_bad": self.total_bad,
            "byte_resyncs": self.total_resyncs,
            "rem_bytes": self.total_rem_bytes,
            "trailing_bytes": self.total_trailing_bytes,
            "gaps": list(self.gaps),
            "obc_repeats": self.obc_repeats,
            "mcfc_jumps": self.mcfc_jumps,
            "obc0": self.obc0 if self.obc0 is not None else 0,
            "obc_end": self.obc_end if self.obc_end is not None else 0,
            "duration_s": duration_s,
            "bin_unix0": self.bin_unix0,
            "first_clcw": self.first_clcw,
            "clcw_events": list(self.clcw_events),
            "first_tc": self.first_tc,
            "tc_events": list(self.tc_events),
            "first_ev124": self.first_ev124,
            "ev124_events": list(self.ev124_events),
            "mf0_u32": mf0_u32,
            "plan_events": list(self.plan_events),
            "burn_states": list(self.burn_states),
            "burn_windows": burn_windows,
            "burn460": burn460_compact,
            "att_err": att_err_series,
            "att_err_raw_n": len(self.att_err_raw),
            "m104": m104_series,
            "keyframes": list(self.keyframes),
            "orb_series": list(self.orb_series),
            "sun_series": list(self.sun_series),
            "m15_series": list(self.m15_series),
            "om13_series": list(self.om13_series),
            "q1750": q1750_series,
            "f92": f92_series,
            "rf": live_rf if live_rf is not None else self.rf_data,
        }

    def to_delta(self, since_obc: int = -1, since_fr: int = -1, live_rf: dict = None) -> dict:
        """Return only records newer than since_obc / since_fr for lightweight live updates."""
        duration_s = (self.obc_end - self.obc0) if (self.obc0 is not None and self.obc_end is not None) else 0
        since_t = (since_obc - self.obc0) if (self.obc0 is not None and since_obc >= self.obc0) else -1
        mf0_u32 = self._effective_mf0_u32()
        burn_windows = compute_burn_windows(
            self.burn_states, self.plan_events, self.orb_series, mf0_u32, self.burn460_all, duration_s
        )
        return {
            "schema": 6,
            "file": self.display_name,
            "sources": list(self.sources),
            "scid": self.scid if self.scid is not None else 0,
            "vcid": self.vcid if self.vcid is not None else 0,
            "n_frames": self.total_slots,
            "crc_valid": self.total_valid,
            "crc_bad": self.total_bad,
            "byte_resyncs": self.total_resyncs,
            "rem_bytes": self.total_rem_bytes,
            "trailing_bytes": self.total_trailing_bytes,
            "obc_repeats": self.obc_repeats,
            "mcfc_jumps": self.mcfc_jumps,
            "obc0": self.obc0 if self.obc0 is not None else 0,
            "obc_end": self.obc_end if self.obc_end is not None else 0,
            "duration_s": duration_s,
            "bin_unix0": self.bin_unix0,
            "first_clcw": self.first_clcw,
            "first_tc": self.first_tc,
            "first_ev124": self.first_ev124,
            "gaps": list(self.gaps),
            "burn_windows": burn_windows,
            "att_err_raw_n": len(self.att_err_raw),
            "clcw_events": [e for e in self.clcw_events if e["fr"] > since_fr or e["t"] > since_t],
            "tc_events": [e for e in self.tc_events if e["fr"] > since_fr or e["t"] > since_t],
            "ev124_events": [e for e in self.ev124_events if e["fr"] > since_fr or e["t"] > since_t],
            "mf0_u32": [r for r in mf0_u32 if r[0] > since_t],
            "plan_events": [e for e in self.plan_events if e["fr"] > since_fr or e["t"] > since_t],
            "burn_states": [b for b in self.burn_states if b["fr"] > since_fr or b["t"] > since_t],
            "burn460": [r for r in self.burn460_all if r[0] > since_t][-2000:],
            "att_err": [r for r in self.att_err_raw if r[0] > since_t],
            "m104": [r for r in self.m104_raw if r[0] > since_t],
            "keyframes": [k for k in self.keyframes if k["fr"] > since_fr or k["t"] > since_t],
            "orb_series": [r for r in self.orb_series if r[0] > since_t],
            "sun_series": [r for r in self.sun_series if r[0] > since_t],
            "m15_series": [r for r in self.m15_series if r[0] > since_t],
            "om13_series": [r for r in self.om13_series if r[0] > since_t],
            "q1750": [r for r in self.q1750_raw if r[0] > since_t],
            "f92": [r for r in self.f92_raw if r[0] > since_t],
            "rf": live_rf,
        }


class LiveTelemetryStore:
    """Thread-safe live-tailing store backing HTTP/SSE endpoints."""

    def __init__(self, bin_path: Path, level_path: Path = None, csv_path: Path = None,
                 poll_s: float = 0.5, follow_latest: bool = False, stale_after_s: float = 10.0):
        self.bin_path = bin_path.resolve()
        self.watch_dir = self.bin_path.parent
        self.explicit_level_path = level_path.resolve() if level_path else None
        self.explicit_csv_path = csv_path.resolve() if csv_path else None
        self.poll_s = max(0.05, float(poll_s))
        self.follow_latest = follow_latest
        self.stale_after_s = stale_after_s

        self.lock = threading.RLock()
        self.cond = threading.Condition(self.lock)
        self.stop_event = threading.Event()

        self.scanner = StreamingFrameScanner()
        self.acc = TelemetryAccumulator(self.bin_path.name)
        self.level_tailer = None
        self.csv_checked = False
        self.file_offset = 0
        self.file_size = 0
        self.version = 0
        self.reset_epoch = 0
        self.last_rx_mono = None
        self.truncated_count = 0
        self.rf_version = 0
        self._refresh_companion_paths()

    def _refresh_companion_paths(self):
        # Optional .csv UTC anchor
        if self.acc.bin_unix0 is None:
            cand_csv = self.explicit_csv_path or self.bin_path.with_suffix(".csv")
            if cand_csv.is_file():
                u0 = read_csv_unix0(cand_csv)
                if u0 is not None:
                    self.acc.bin_unix0 = u0
        # Optional .level.csv RF tailer
        cand_lvl = self.explicit_level_path or self.bin_path.with_suffix(".level.csv")
        if cand_lvl.is_file():
            if self.level_tailer is None or self.level_tailer.path != cand_lvl:
                self.level_tailer = LiveLevelCsvTailer(cand_lvl)

    def _find_latest_bin(self):
        try:
            bins = [p for p in self.watch_dir.glob("*.bin") if p.is_file()]
            if not bins:
                return None
            bins.sort(key=lambda p: p.stat().st_mtime, reverse=True)
            return bins[0].resolve()
        except OSError:
            return None

    def _reset_for_path(self, new_path: Path, reason: str):
        self.bin_path = new_path.resolve()
        self.scanner.reset()
        self.acc = TelemetryAccumulator(self.bin_path.name)
        self.file_offset = 0
        self.file_size = 0
        self.last_rx_mono = None
        self.level_tailer = None
        self.truncated_count += 1
        self.reset_epoch += 1
        self.version += 1
        self._refresh_companion_paths()
        print(f"[LIVE] Reset ({reason}): now tailing {self.bin_path.name}")
        self.cond.notify_all()

    def _sync_stats(self):
        self.acc.total_valid = self.scanner.crc_valid
        self.acc.total_bad = self.scanner.crc_bad
        self.acc.total_resyncs = self.scanner.byte_resyncs
        self.acc.total_rem_bytes = self.scanner.rem_bytes
        self.acc.total_trailing_bytes = self.scanner.trailing_bytes
        self.acc.total_slots = self.file_size // FRAME_LEN
        self.acc.sources = [{
            "file": self.bin_path.name,
            "obc0": self.acc.obc0,
            "obc_end": self.acc.obc_end,
            "crc_valid": self.scanner.crc_valid,
            "crc_bad": self.scanner.crc_bad,
            "rem_bytes": self.scanner.rem_bytes,
            "byte_resyncs": self.scanner.byte_resyncs,
        }]

    def poll_once(self) -> bool:
        """Read any newly appended bytes once. Returns True if state changed."""
        changed = False
        with self.lock:
            if self.follow_latest:
                newest = self._find_latest_bin()
                if newest is not None and newest != self.bin_path:
                    try:
                        cur_mt = self.bin_path.stat().st_mtime if self.bin_path.is_file() else 0.0
                        new_mt = newest.stat().st_mtime
                        if new_mt > cur_mt + 0.5:
                            self._reset_for_path(newest, "follow-latest")
                            changed = True
                    except OSError:
                        pass

            self._refresh_companion_paths()

            if self.bin_path.is_file():
                try:
                    st = self.bin_path.stat()
                    cur_size = st.st_size
                except OSError:
                    cur_size = self.file_size

                if cur_size < self.file_offset:
                    self._reset_for_path(self.bin_path, "file truncated/rotated")
                    changed = True

                self.file_size = cur_size
                if cur_size > self.file_offset:
                    try:
                        with self.bin_path.open("rb") as f:
                            f.seek(self.file_offset)
                            chunk = f.read()
                            self.file_offset = f.tell()
                    except OSError:
                        chunk = b""

                    if chunk:
                        frames = self.scanner.feed(chunk)
                        if frames:
                            for slot_i, fr in frames:
                                self.acc.process_frame(slot_i, fr)
                            self.last_rx_mono = time.monotonic()
                            changed = True
                        self._sync_stats()

            if self.level_tailer is not None:
                added_rf = self.level_tailer.poll()
                if added_rf > 0:
                    self.rf_version += 1
                    changed = True

            if changed:
                self.version += 1
                self.cond.notify_all()
        return changed

    def _live_meta_locked(self) -> dict:
        age = None
        if self.last_rx_mono is not None:
            age = round(max(0.0, time.monotonic() - self.last_rx_mono), 2)
        if not self.bin_path.is_file() or self.acc.total_valid == 0:
            status = "waiting"
        elif age is not None and age <= self.stale_after_s:
            status = "live"
        else:
            status = "stale"
        return {
            "enabled": True,
            "status": status,
            "version": self.version,
            "reset_epoch": self.reset_epoch,
            "poll_ms": int(self.poll_s * 1000),
            "last_rx_age_s": age,
            "file": self.bin_path.name,
            "file_size": self.file_size,
            "file_offset": self.file_offset,
            "truncated_count": self.truncated_count,
            "obc_end": self.acc.obc_end if self.acc.obc_end is not None else 0,
            "crc_valid": self.acc.total_valid,
            "crc_bad": self.acc.total_bad,
            "byte_resyncs": self.acc.total_resyncs,
            "trailing_bytes": self.acc.total_trailing_bytes,
            "keyframes_n": len(self.acc.keyframes),
        }

    def get_live_meta(self) -> dict:
        with self.lock:
            return self._live_meta_locked()

    def get_snapshot_payload(self) -> dict:
        with self.lock:
            dur = (self.acc.obc_end - self.acc.obc0) if (self.acc.obc0 is not None and self.acc.obc_end is not None) else 0
            live_rf = self.level_tailer.build_rf_dict(max_dt=dur if dur > 0 else None, ref_unix0=self.acc.bin_unix0) if self.level_tailer else None
            snap = self.acc.to_snapshot(live_rf=live_rf)
            return {"data": snap, "live": self._live_meta_locked()}

    def get_delta_payload(self, since_obc: int = -1, since_fr: int = -1, since_rf_ver: int = -1) -> dict:
        with self.lock:
            dur = (self.acc.obc_end - self.acc.obc0) if (self.acc.obc0 is not None and self.acc.obc_end is not None) else 0
            live_rf = None
            if self.level_tailer is not None and since_rf_ver != self.rf_version:
                live_rf = self.level_tailer.build_rf_dict(max_dt=dur if dur > 0 else None, ref_unix0=self.acc.bin_unix0)
            delta = self.acc.to_delta(since_obc=since_obc, since_fr=since_fr, live_rf=live_rf)
            meta = self._live_meta_locked()
            meta["rf_version"] = self.rf_version
            return {"delta": delta, "live": meta}

    def run_tail_loop(self):
        while not self.stop_event.is_set():
            try:
                self.poll_once()
            except Exception as exc:
                print(f"[LIVE] Tail error: {exc}", file=sys.stderr)
            self.stop_event.wait(self.poll_s)


def make_live_handler(store: LiveTelemetryStore):
    class LiveTelemetryHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, fmt, *args):
            # Keep terminal clean; suppress per-poll access spam
            pass

        def _send_json(self, payload: dict, status: int = 200):
            body = json.dumps(payload, separators=(",", ":"), allow_nan=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            parsed = urlparse(self.path)
            path = parsed.path

            if path in ("/", "/index.html"):
                snap_payload = store.get_snapshot_payload()
                json_str = json.dumps(snap_payload["data"], separators=(",", ":"), allow_nan=False)
                live_cfg = json.dumps(snap_payload["live"], separators=(",", ":"), allow_nan=False)
                html = (
                    HTML_TEMPLATE
                    .replace("__EMBEDDED_JSON__", json_str, 1)
                    .replace("__LIVE_CONFIG__", live_cfg, 1)
                )
                body = html.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return

            if path == "/health":
                meta = store.get_live_meta()
                self._send_json({"ok": True, **meta})
                return

            if path == "/api/state":
                self._send_json(store.get_snapshot_payload())
                return

            if path == "/api/delta":
                qs = parse_qs(parsed.query)
                try:
                    since_obc = int(qs.get("since_obc", ["-1"])[0])
                except ValueError:
                    since_obc = -1
                try:
                    since_fr = int(qs.get("since_fr", ["-1"])[0])
                except ValueError:
                    since_fr = -1
                try:
                    since_rf_ver = int(qs.get("since_rf_ver", ["-1"])[0])
                except ValueError:
                    since_rf_ver = -1
                self._send_json(store.get_delta_payload(since_obc=since_obc, since_fr=since_fr, since_rf_ver=since_rf_ver))
                return

            if path == "/events":
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Connection", "keep-alive")
                self.send_header("X-Accel-Buffering", "no")
                self.end_headers()

                def send_sse(event_name: str, obj: dict):
                    msg = f"event: {event_name}\ndata: {json.dumps(obj, separators=(',', ':'), allow_nan=False)}\n\n"
                    self.wfile.write(msg.encode("utf-8"))
                    self.wfile.flush()

                last_ver = -1
                last_epoch = -1
                last_obc = -1
                last_fr = -1
                last_rf_ver = -1
                last_keepalive = time.monotonic()

                try:
                    with store.lock:
                        last_epoch = store.reset_epoch
                        last_ver = store.version
                        last_obc = store.acc.obc_end if store.acc.obc_end is not None else -1
                        last_fr = store.acc._last_frame_idx
                        last_rf_ver = store.rf_version
                        hello = store._live_meta_locked()
                        hello["rf_version"] = store.rf_version
                    send_sse("hello", hello)

                    while not store.stop_event.is_set():
                        with store.cond:
                            if store.version == last_ver and not store.stop_event.is_set():
                                store.cond.wait(timeout=2.0)
                            cur_ver = store.version
                            cur_epoch = store.reset_epoch

                        if cur_epoch != last_epoch:
                            last_epoch = cur_epoch
                            last_ver = cur_ver
                            with store.lock:
                                last_obc = store.acc.obc_end if store.acc.obc_end is not None else -1
                                last_fr = store.acc._last_frame_idx
                                last_rf_ver = store.rf_version
                                meta = store._live_meta_locked()
                            send_sse("reset", meta)
                            last_keepalive = time.monotonic()
                            continue

                        if cur_ver != last_ver:
                            payload = store.get_delta_payload(
                                since_obc=last_obc, since_fr=last_fr, since_rf_ver=last_rf_ver
                            )
                            last_ver = payload["live"]["version"]
                            last_rf_ver = payload["live"].get("rf_version", last_rf_ver)
                            if payload["delta"]["obc_end"] > last_obc:
                                last_obc = payload["delta"]["obc_end"]
                            with store.lock:
                                if store.acc._last_frame_idx > last_fr:
                                    last_fr = store.acc._last_frame_idx
                            send_sse("delta", payload)
                            last_keepalive = time.monotonic()
                        elif time.monotonic() - last_keepalive >= 2.5:
                            send_sse("heartbeat", store.get_live_meta())
                            last_keepalive = time.monotonic()
                except (BrokenPipeError, ConnectionResetError, OSError):
                    return
                return

            self.send_response(404)
            self.end_headers()

    return LiveTelemetryHandler


def run_live_server(bin_path: Path, host: str = "127.0.0.1", port: int = 8765,
                    poll_s: float = 0.5, level_path: Path = None, csv_path: Path = None,
                    follow_latest: bool = False, open_browser: bool = False):
    store = LiveTelemetryStore(
        bin_path=bin_path,
        level_path=level_path,
        csv_path=csv_path,
        poll_s=poll_s,
        follow_latest=follow_latest,
    )
    # Initial read so clients connecting immediately see already-captured frames
    store.poll_once()

    tail_thread = threading.Thread(target=store.run_tail_loop, name="ccsds-tail", daemon=True)
    tail_thread.start()

    handler_cls = make_live_handler(store)
    ThreadingHTTPServer.allow_reuse_address = True
    server = ThreadingHTTPServer((host, port), handler_cls)

    display_host = "127.0.0.1" if host in ("0.0.0.0", "::") else host
    url = f"http://{display_host}:{port}/"

    def _handle_sig(signum, frame):
        store.stop_event.set()
        threading.Thread(target=server.shutdown, daemon=True).start()

    signal.signal(signal.SIGINT, _handle_sig)
    signal.signal(signal.SIGTERM, _handle_sig)

    meta = store.get_live_meta()
    print("=" * 84)
    print(f"[LIVE] CCSDS Telemetry Live Server listening at {url}")
    print(f"       Watching    : {store.bin_path}")
    print(f"       Poll / Mode : {store.poll_s:.2f}s | follow_latest={follow_latest}")
    print(f"       Initial     : {meta['crc_valid']} valid / {meta['crc_bad']} bad | resyncs={meta['byte_resyncs']} | tail={meta['trailing_bytes']} B | status={meta['status']}")
    print("       Endpoints   : / (dashboard) | /events (SSE) | /api/state | /api/delta | /health")
    print("       Press Ctrl+C to stop.")
    print("=" * 84)
    sys.stdout.flush()

    if open_browser:
        safe_open_browser(url)

    try:
        server.serve_forever(poll_interval=0.25)
    finally:
        store.stop_event.set()
        with store.cond:
            store.cond.notify_all()
        server.server_close()
        tail_thread.join(timeout=2.0)
        print("[LIVE] Server stopped cleanly.")

HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>CCSDS Proven Telemetry Live Replay v6 (Linux + Live)</title>
<style>
  :root {
    --bg: #070b12;
    --panel: #0f1623;
    --panel-alt: #131c2c;
    --border: #233147;
    --text: #e6edf3;
    --muted: #8b9bb4;
    --accent: #38bdf8;
    --sun: #facc15;
    --sat: #fb923c;
    --sta: #c084fc;
    --stb: #f87171;
    --ok: #22c55e;
    --warn: #f59e0b;
    --err: #ef4444;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  html, body {
    height: 100%;
    background: var(--bg);
    color: var(--text);
    font-family: "Segoe UI", system-ui, -apple-system, sans-serif;
    font-size: 13px;
    overflow: hidden;
  }
  .app { display: flex; flex-direction: column; height: 100vh; width: 100vw; }

  .topbar {
    display: flex; flex-wrap: wrap; align-items: center; gap: 7px;
    padding: 7px 12px; background: #0c121e; border-bottom: 1px solid var(--border); flex-shrink: 0;
  }
  .brand { display: flex; align-items: center; gap: 6px; font-weight: 700; font-size: 13.5px; color: #fff; white-space: nowrap; }
  .badge {
    font-family: Consolas, "Cascadia Mono", monospace; font-size: 11px; padding: 2px 6px;
    border-radius: 4px; background: #172338; border: 1px solid var(--border); color: var(--accent);
  }
  .badge.ok { color: var(--ok); border-color: #1e4d30; background: #0f291a; }
  .badge.warn { color: var(--warn); border-color: #5c3e10; background: #2b1d08; }
  .badge.hot { color: #ffedd5; border-color: #ea580c; background: #9a3412; font-weight: 700; }
  .badge.gaplive { color: #fef3c7; border-color: #f59e0b; background: #78350f; font-weight: 700; }
  .badge.live-dot { display: inline-flex; align-items: center; gap: 5px; font-weight: 700; }
  .badge.live-dot .dot { width: 7px; height: 7px; border-radius: 50%; display: inline-block; }
  .badge.live-on { color: #dcfce7; border-color: #16a34a; background: #0f291a; }
  .badge.live-on .dot { background: #22c55e; box-shadow: 0 0 6px #22c55e; animation: livePulse 1.3s ease-in-out infinite; }
  .badge.live-stale { color: #fef3c7; border-color: #d97706; background: #2b1d08; }
  .badge.live-stale .dot { background: #f59e0b; }
  .badge.live-off { color: #94a3b8; border-color: #334155; background: #141d2c; }
  .badge.live-off .dot { background: #64748b; }
  @keyframes livePulse { 0%, 100% { opacity: 1; transform: scale(1); } 50% { opacity: 0.45; transform: scale(0.85); } }
  button.follow-on { background: #14532d; border-color: #22c55e; color: #dcfce7; font-weight: 600; }
  button.follow-on:hover { background: #166534; }

  .controls { display: flex; align-items: center; gap: 5px; flex-wrap: wrap; }
  button, select, .file-btn {
    background: #182336; color: var(--text); border: 1px solid #2e405c; border-radius: 5px;
    padding: 4px 7px; font-size: 11.3px; cursor: pointer; font-family: inherit;
    transition: background 0.12s, border-color 0.12s;
  }
  button:hover, select:hover, .file-btn:hover { background: #22324d; border-color: var(--accent); }
  button.primary { background: #0284c7; border-color: #38bdf8; color: #fff; font-weight: 600; min-width: 68px; }
  button.primary:hover { background: #0369a1; }
  button.jump-burn { border-color: #9a3412; color: #fdba74; }
  button.jump-gap { border-color: #78350f; color: #fcd34d; }
  .file-btn input { display: none; }

  .scrubber-wrap { flex: 1 1 240px; display: flex; flex-direction: column; gap: 2px; min-width: 210px; }
  .scrubber-track { position: relative; height: 18px; display: flex; align-items: center; }
  .scrubber-track input[type=range] { width: 100%; accent-color: var(--accent); cursor: pointer; z-index: 2; background: transparent; }
  .event-markers { position: absolute; left: 6px; right: 6px; top: 0; bottom: 0; pointer-events: none; z-index: 1; }
  .ev-pin { position: absolute; top: 1px; width: 3px; height: 16px; border-radius: 1px; opacity: 0.85; }
  .ev-pin.rf { background: var(--err); opacity: 0.45; }
  .ev-pin.tc { background: var(--ok); width: 4px; z-index: 3; }
  .ev-pin.gap { background: var(--warn); opacity: 0.85; z-index: 2; }
  .ev-pin.reg { background: var(--sta); opacity: 0.85; }
  .ev-pin.burn { background: var(--sat); width: 4px; opacity: 0.95; z-index: 2; }
  .time-meta { display: flex; justify-content: space-between; gap: 8px; font-family: Consolas, monospace; font-size: 10.7px; color: var(--muted); }
  .time-meta strong { color: #fff; }

  .grid {
    flex: 1; display: grid; grid-template-columns: 1.08fr 1.02fr 1.05fr; grid-template-rows: 1.12fr 0.88fr;
    gap: 8px; padding: 8px; min-height: 0;
  }
  .card {
    background: var(--panel); border: 1px solid var(--border); border-radius: 7px;
    display: flex; flex-direction: column; min-height: 0; min-width: 0; overflow: hidden;
  }
  .card-hdr {
    display: flex; align-items: center; justify-content: space-between; gap: 6px;
    padding: 5px 9px; background: var(--panel-alt); border-bottom: 1px solid var(--border); flex-shrink: 0;
  }
  .card-title { font-weight: 700; font-size: 11.8px; color: #f1f5f9; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .card-sub { font-family: Consolas, monospace; font-size: 10.5px; color: var(--muted); white-space: nowrap; }
  .tabs { display: flex; gap: 3px; flex-shrink: 0; flex-wrap: nowrap; }
  .tab {
    font-size: 10.0px; padding: 2px 5px; border-radius: 4px;
    background: #101827; border: 1px solid var(--border); color: var(--muted); cursor: pointer;
  }
  .tab.active { background: #1d3250; color: #fff; border-color: var(--accent); }

  .canvas-box { position: relative; flex: 1; min-height: 0; width: 100%; }
  .canvas-box canvas { display: block; width: 100%; height: 100%; }
  .overlay-hint {
    position: absolute; right: 8px; bottom: 6px; font-size: 10px; color: #64748b;
    pointer-events: none; background: rgba(7,11,18,0.65); padding: 2px 5px; border-radius: 3px;
  }
  .legend-pill {
    position: absolute; left: 8px; top: 6px; font-size: 10.5px; font-family: Consolas, monospace;
    background: rgba(7,11,18,0.78); border: 1px solid #223047; border-radius: 4px;
    padding: 4px 7px; line-height: 1.45; pointer-events: none;
  }

  .st-wrap { flex: 1; display: flex; gap: 6px; padding: 6px; min-height: 0; }
  .st-pane {
    flex: 1; display: flex; flex-direction: column; min-width: 0; min-height: 0;
    background: #070a10; border: 1px solid #1e293b; border-radius: 5px; overflow: hidden;
  }
  .st-pane-hdr {
    font-size: 10.5px; font-family: Consolas, monospace; padding: 3px 6px;
    background: #0d1422; border-bottom: 1px solid #1e293b; display: flex; justify-content: space-between;
  }
  .star-table-wrap { flex: 1; overflow-y: auto; padding: 4px 6px; font-family: Consolas, monospace; font-size: 11px; }
  table.tlm { width: 100%; border-collapse: collapse; }
  table.tlm th, table.tlm td { padding: 3px 5px; border-bottom: 1px solid #1b2638; text-align: left; white-space: nowrap; }
  table.tlm th { color: var(--muted); font-weight: 600; position: sticky; top: 0; background: var(--panel); }

  .clcw-body { flex: 1; display: flex; flex-direction: column; min-height: 0; padding: 6px 8px; gap: 5px; }
  .led-row { display: grid; grid-template-columns: repeat(5, 1fr); gap: 5px; flex-shrink: 0; }
  .led-box { background: #0a101b; border: 1px solid var(--border); border-radius: 5px; padding: 4px 5px; text-align: center; }
  .led-lbl { font-size: 9.5px; color: var(--muted); }
  .led-val { font-family: Consolas, monospace; font-size: 12px; font-weight: 700; margin-top: 1px; }
  .ev-toolbar { display: flex; align-items: center; justify-content: space-between; gap: 4px; flex-shrink: 0; }
  .ev-list { flex: 1; overflow-y: auto; background: #0a101b; border: 1px solid var(--border); border-radius: 5px; font-family: Consolas, monospace; font-size: 10.5px; }
  .ev-row { display: flex; justify-content: space-between; gap: 6px; padding: 3px 7px; border-bottom: 1px solid #162032; cursor: pointer; }
  .ev-row:hover { background: #17253d; }
  .ev-row.active { background: #1e3a5f; }
  .ev-row.tc { color: #4ade80; font-weight: 700; }
  .ev-row.rf { color: #f87171; }
  .ev-row.cnt { color: #38bdf8; }
  .ev-row.reg { color: #c084fc; }
  .ev-row.burn { color: #fb923c; font-weight: 700; }
  .ev-row.gap { color: #fbbf24; font-weight: 700; }

  .readout-scroll { flex: 1; overflow-y: auto; padding: 6px 8px; display: grid; grid-template-columns: 1fr 1fr; gap: 6px; align-content: start; }
  .sub-panel { background: #0a101b; border: 1px solid #1d2a3f; border-radius: 5px; padding: 6px 8px; }
  .sub-panel h4 { font-size: 10.2px; text-transform: uppercase; letter-spacing: 0.5px; color: var(--accent); margin-bottom: 4px; border-bottom: 1px solid #182335; padding-bottom: 2px; }
  .kv { display: flex; justify-content: space-between; gap: 6px; font-family: Consolas, monospace; font-size: 10.4px; line-height: 1.45; }
  .kv span:first-child { color: var(--muted); }
  .kv span:last-child { color: #f1f5f9; text-align: right; }

  #starTip, #chartTip {
    position: fixed; display: none; pointer-events: none; z-index: 100;
    background: rgba(7, 11, 18, 0.94); border: 1px solid var(--accent); border-radius: 5px;
    padding: 5px 8px; font-family: Consolas, monospace; font-size: 10.8px; color: #fff; box-shadow: 0 4px 14px rgba(0,0,0,0.5);
  }
  .drop-overlay {
    position: fixed; inset: 0; z-index: 200; background: rgba(2, 132, 199, 0.25);
    border: 3px dashed var(--accent); display: none; align-items: center; justify-content: center;
    font-size: 20px; font-weight: 700; color: #fff; backdrop-filter: blur(2px);
  }
  @media (max-width: 1180px) {
    html, body { overflow: auto; height: auto; }
    .app { height: auto; }
    .grid { grid-template-columns: 1fr 1fr; grid-template-rows: 380px 380px 340px; }
  }
</style>
</head>
<body>
<div class="drop-overlay" id="dropOverlay">Drop 1 or more 596-byte CCSDS .bin files (or companion .level.csv / .csv)</div>
<div id="starTip"></div>
<div id="chartTip"></div>

<div class="app">
  <div class="topbar">
    <div class="brand">
      <span id="hdrTitle">CCSDS Replay v6</span>
      <span class="badge" id="hdrScid">SCID ---</span>
      <span class="badge ok" id="hdrCrc">CRC ---</span>
      <span class="badge ok" id="hdrGaps">0 Gaps</span>
      <span class="badge live-dot live-off" id="hdrLive"><span class="dot"></span><span id="hdrLiveTxt">OFFLINE</span></span>
      <span class="badge gaplive" id="hdrInGap" style="display:none">GAP (NO DATA)</span>
      <span class="badge" id="hdrBurn" style="display:none">@470 0x0000</span>
    </div>

    <div class="controls">
      <button id="btnReset" title="Jump to start">&#9198;</button>
      <button id="btnStepBack" title="Step back 14s">&#9664; 14s</button>
      <button id="btnPlay" class="primary" title="Play / Pause (Space)">&#9654; Play</button>
      <button id="btnStepFwd" title="Step forward 14s">14s &#9654;</button>
      <select id="selSpeed" title="Replay speed">
        <option value="1">1&times;</option>
        <option value="10">10&times;</option>
        <option value="30">30&times;</option>
        <option value="60" selected>60&times;</option>
        <option value="120">120&times;</option>
        <option value="300">300&times;</option>
        <option value="600">600&times;</option>
      </select>
      <button id="btnJumpBurn" class="jump-burn" style="display:none" title="Cycle to next 0x0077 active burn (-30s)">Burn &raquo;</button>
      <button id="btnFollowLive" style="display:none" title="Auto-scroll playhead to newest live OBC timestamp">Follow Live</button>
      <button id="btnJumpGap" class="jump-gap" style="display:none" title="Cycle to next telemetry gap (-10s)">Gap &raquo;</button>
      <label class="file-btn" title="Load one or more 596-byte CCSDS .bin captures (multi-select stitches chronologically)">
        Load .bin <input type="file" id="fileInput" accept=".bin" multiple>
      </label>
      <label class="file-btn" title="Load companion .level.csv or .csv for C/N0, Doppler & UTC clock">
        +.csv <input type="file" id="levelInput" accept=".csv">
      </label>
    </div>

    <div class="scrubber-wrap">
      <div class="scrubber-track">
        <div class="event-markers" id="eventMarkers"></div>
        <input type="range" id="scrubber" min="0" max="100" step="1" value="0">
      </div>
      <div class="time-meta">
        <span>Elapsed: <strong id="lblElapsed">00:00:00</strong> / <span id="lblDur">00:00:00</span></span>
        <span id="lblUtcWrap" style="display:none">UTC: <strong id="lblUtc">---</strong></span>
        <span>OBC: <strong id="lblObc">---</strong> s</span>
        <span>Fr: <strong id="lblFrame">0</strong> (MF <strong id="lblMf">00</strong>)</span>
        <span id="lblFile" style="color:#64748b"></span>
      </div>
    </div>
  </div>

  <div class="grid">
    <div class="card">
      <div class="card-hdr">
        <span class="card-title">1. Geostationary Orbit, Earth &amp; Sun (J2000 ECI &bull; 1.0&times; Scale)</span>
        <div class="tabs">
          <button class="tab active" id="tabOrb3d">3D ECI</button>
          <button class="tab" id="tabOrb2d">Top-Down 2D</button>
        </div>
      </div>
      <div class="canvas-box">
        <canvas id="cvOrbit"></canvas>
        <div class="legend-pill" id="legOrbit"></div>
        <div class="overlay-hint" id="hintOrbit">Drag to rotate &bull; Scroll to zoom</div>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">2. 3D Spacecraft Body Frame (MF 12/26 Quaternions + MF 0 Sun)</span>
        <span class="card-sub" id="subBody">Sun Az ---</span>
      </div>
      <div class="canvas-box">
        <canvas id="cvBody"></canvas>
        <div class="legend-pill" id="legBody"></div>
        <div class="overlay-hint">Drag to rotate &bull; Scroll to zoom</div>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">3. Dual Star Trackers (MF 13/27 &bull; Dir-Cos &plusmn;10.7&deg;)</span>
        <div class="tabs">
          <button class="tab active" id="tabStView">Cameras</button>
          <button class="tab" id="tabStTable">15-Star RA/Dec</button>
          <button class="tab" id="btnExportStars" title="Download current 15-star J2000 coordinates as CSV">CSV</button>
        </div>
      </div>
      <div class="st-wrap" id="stCameras">
        <div class="st-pane">
          <div class="st-pane-hdr">
            <span style="color:var(--sta);font-weight:700">Head A (Q2 @222)</span>
            <span id="hdrStA" style="color:var(--muted)">---</span>
          </div>
          <div class="canvas-box"><canvas id="cvStA"></canvas></div>
        </div>
        <div class="st-pane">
          <div class="st-pane-hdr">
            <span style="color:var(--stb);font-weight:700">Head B (Q3 @262)</span>
            <span id="hdrStB" style="color:var(--muted)">---</span>
          </div>
          <div class="canvas-box"><canvas id="cvStB"></canvas></div>
        </div>
      </div>
      <div class="star-table-wrap" id="stTableWrap" style="display:none">
        <table class="tlm">
          <thead>
            <tr><th>Slot</th><th>Hd</th><th>Bright</th><th>sx</th><th>sy</th><th>RA (J2000)</th><th>Dec (J2000)</th></tr>
          </thead>
          <tbody id="stTableBody"></tbody>
        </table>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">4. Curves (Click to seek)</span>
        <div class="tabs">
          <button class="tab active" id="tabChartQ" title="Body Quaternion Q1 (MF12/26 f64 vs MF%4==0 1750A)">Q1</button>
          <button class="tab" id="tabChartAtt" title="Proven 0.25 Hz Attitude Error @80 Roll, @84 Pitch, @88 Yaw (arcsec)">AttErr</button>
          <button class="tab" id="tabChartBurn" title="2 Hz Raw Burn Block @460..487 (state @470, raw u16 @462/@464/@466/@472)">Burn</button>
          <button class="tab" id="tabChartOrb" title="MF 2 Orbit Semi-major Axis a (km) & Inclination |i| (deg)">Orbit</button>
          <button class="tab" id="tabChartRate" title="MF 15 @346 & @398 + MF 13 @332 rates (rad/s)">Rate</button>
          <button class="tab" id="tabChartM104" title="0.25 Hz MF%4==1 @104, @108, @112 raw 1750A floats">MF1</button>
          <button class="tab" id="tabChartSun" title="Body-frame Sun Azimuth (MF15 @406/@382/@390 vs MF0+Q1)">Sun</button>
          <button class="tab" id="tabChartF92" title="0.25 Hz MF%4==0 @92 & @96 raw 1750A floats">@92</button>
          <button class="tab" id="tabChartInc" title="Nadir +Z Declination (Q1 vs MF2 Orbit Prediction)">Nadir</button>
          <button class="tab" id="tabChartRf" title="Companion .level.csv C/N0 & Carrier Offset (clipped to capture)">RF</button>
        </div>
      </div>
      <div class="canvas-box"><canvas id="cvChart"></canvas></div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">5. CLCW, TC Counters, @124, @470 &amp; Gap Events</span>
        <span class="card-sub" id="subClcw">Cmd VC --</span>
      </div>
      <div class="clcw-body">
        <div class="led-row">
          <div class="led-box"><div class="led-lbl">Uplink RF</div><div class="led-val" id="ledRf">---</div></div>
          <div class="led-box"><div class="led-lbl">Bit Lock</div><div class="led-val" id="ledBl">---</div></div>
          <div class="led-box"><div class="led-lbl">CLCW N(R)</div><div class="led-val" id="ledNr" style="color:var(--accent)">---</div></div>
          <div class="led-box"><div class="led-lbl">TC @18 (u16)</div><div class="led-val" id="ledTcRx" style="color:#4ade80">---</div></div>
          <div class="led-box"><div class="led-lbl">TC @20 (u16)</div><div class="led-val" id="ledTcEx" style="color:#38bdf8">---</div></div>
        </div>
        <div class="canvas-box" style="flex:0 0 68px;"><canvas id="cvClcw"></canvas></div>
        <div class="ev-toolbar">
          <div class="tabs">
            <button class="tab active" id="fltAll">All</button>
            <button class="tab" id="fltTc">TC/@124</button>
            <button class="tab" id="fltBurn">Burn</button>
            <button class="tab" id="fltGap">Gaps</button>
            <button class="tab" id="fltRf">RF</button>
          </div>
          <button class="tab" id="btnExportEvents" title="Download all proven events (including gaps) as CSV">CSV</button>
        </div>
        <div class="ev-list" id="evList"></div>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <span class="card-title">6. Proven Telemetry Readouts (Zero-Guesswork Labeling)</span>
        <span class="card-sub" id="subRfLive">RF CSV: none</span>
      </div>
      <div class="readout-scroll">
        <div class="sub-panel">
          <h4>Orbit &amp; RTN Plan (MF 2)</h4>
          <div class="kv"><span>Semi-major a</span><span id="roA">---</span></div>
          <div class="kv"><span>Eq. Altitude</span><span id="roAlt">---</span></div>
          <div class="kv"><span>Sub-Sat Lon</span><span id="roLon">---</span></div>
          <div class="kv"><span>GMST (MF2 / live)</span><span id="roGmst">---</span></div>
          <div class="kv"><span>Incl |i| / z_sat</span><span id="roInc">---</span></div>
          <div class="kv"><span>Oscul. |e|</span><span id="roEcc">---</span></div>
          <div class="kv"><span>RTN &Delta;v (@210..218)</span><span id="roDv">---</span></div>
          <div class="kv"><span>Plan Dur (@226)</span><span id="roDvDur">---</span></div>
          <div class="kv"><span>Burn Gauss Check</span><span id="roGauss">---</span></div>
        </div>
        <div class="sub-panel">
          <h4>Sun &amp; Solar Time (MF 0 &amp; 15)</h4>
          <div class="kv"><span>Sun ECI RA / Dec</span><span id="roSunRd">---</span></div>
          <div class="kv"><span>Sun Unit Vec</span><span id="roSunVec">---</span></div>
          <div class="kv"><span>Local Solar Time</span><span id="roLst">---</span></div>
          <div class="kv"><span>Az Calc (MF0+Q1)</span><span id="roAzCalc">---</span></div>
          <div class="kv"><span>MF 15 @406 / @382</span><span id="roAz406">---</span></div>
          <div class="kv"><span>MF 15 @390 (Step)</span><span id="roAz390">---</span></div>
          <div class="kv"><span>MF 15 @346 / @398</span><span id="roM15Rates">---</span></div>
          <div class="kv"><span>MF%4=0 @92/@96 raw</span><span id="roF92">---</span></div>
        </div>
        <div class="sub-panel">
          <h4>Attitude &amp; Error (MF 12/26 &amp; %4)</h4>
          <div class="kv"><span>Q1 (IEEE f64)</span><span id="roQ1">---</span></div>
          <div class="kv"><span>|Q1 - Q1_1750A|</span><span id="roQDiff">---</span></div>
          <div class="kv"><span>Err @80/@84/@88 (&Prime;)</span><span id="roAttErr">---</span></div>
          <div class="kv"><span>+Z Nadir RA/Dec</span><span id="roNadir">---</span></div>
          <div class="kv"><span>+X East / +Y South</span><span id="roAxes">---</span></div>
          <div class="kv"><span>Pitch Rate @332</span><span id="roOm13">---</span></div>
          <div class="kv"><span>Instant Rot Rate</span><span id="roRate">---</span></div>
          <div class="kv"><span>MF%4=1 @104..112</span><span id="roM104">---</span></div>
        </div>
        <div class="sub-panel">
          <h4>Star Trackers, @460 &amp; Raw Regs</h4>
          <div class="kv"><span>Head A RA / Dec</span><span id="roStA">---</span></div>
          <div class="kv"><span>Head B RA / Dec</span><span id="roStB">---</span></div>
          <div class="kv"><span>Head A&harr;B Angle</span><span id="roStSep">---</span></div>
          <div class="kv"><span>Active Star Locks</span><span id="roStCnt">---</span></div>
          <div class="kv"><span>RF C/N0 &amp; Level</span><span id="roRfCn0">---</span></div>
          <div class="kv"><span>Carrier Offset</span><span id="roRfOff">---</span></div>
          <div class="kv"><span>@470 St / @462,@464</span><span id="roBurn1">---</span></div>
          <div class="kv"><span>@466 / @472 (u16)</span><span id="roBurn2">---</span></div>
          <div class="kv"><span>@124 OBC / u16@130</span><span id="roEv124">---</span></div>
          <div class="kv"><span>@124..129 Hex</span><span id="roEvCode">---</span></div>
          <div class="kv"><span>MF0 u32 @386/@394</span><span id="roU386">---</span></div>
          <div class="kv"><span>MF0 u32 @402/@410</span><span id="roU402">---</span></div>
        </div>
      </div>
    </div>
  </div>
</div>

<script>
let DATA = __EMBEDDED_JSON__;
const LIVE_CONFIG = __LIVE_CONFIG__;

const RAD = Math.PI / 180;
const DEG = 180 / Math.PI;
const RAD_TO_ARCSEC = DEG * 3600;
const EARTH_R_KM = 6371.0;
const EARTH_EQ_KM = 6378.137;
const MU_EARTH_KM3_S2 = 398600.4418;
const SIDEREAL_RATE = 7.292115e-5;
const FOV_DC = 0.185;
const FOV_DEG = Math.asin(FOV_DC) * DEG;

function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }
function mod360(a) { return ((a % 360) + 360) % 360; }
function mod2pi(a) { return ((a % (2*Math.PI)) + 2*Math.PI) % (2*Math.PI); }
function dot3(a, b) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; }
function norm3(a) { const n = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0]/n, a[1]/n, a[2]/n]; }
function angDeg(a, b) { return Math.acos(clamp(dot3(norm3(a), norm3(b)), -1, 1)) * DEG; }
function hex4(v) { return "0x" + (v >>> 0).toString(16).toUpperCase().padStart(4, "0"); }

function qToR(q) {
  const [w, x, y, z] = q;
  return [
    [1 - 2*(y*y + z*z), 2*(x*y - w*z),     2*(x*z + w*y)],
    [2*(x*y + w*z),     1 - 2*(x*x + z*z), 2*(y*z - w*x)],
    [2*(x*z - w*y),     2*(y*z + w*x),     1 - 2*(x*x + y*y)],
  ];
}
function matVec(R, v) {
  return [
    R[0][0]*v[0] + R[0][1]*v[1] + R[0][2]*v[2],
    R[1][0]*v[0] + R[1][1]*v[1] + R[1][2]*v[2],
    R[2][0]*v[0] + R[2][1]*v[1] + R[2][2]*v[2],
  ];
}
function matTVec(R, v) {
  return [
    R[0][0]*v[0] + R[1][0]*v[1] + R[2][0]*v[2],
    R[0][1]*v[0] + R[1][1]*v[1] + R[2][1]*v[2],
    R[0][2]*v[0] + R[1][2]*v[1] + R[2][2]*v[2],
  ];
}
function matTMul(A, B) {
  const out = [[0,0,0],[0,0,0],[0,0,0]];
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      out[i][j] = A[0][i]*B[0][j] + A[1][i]*B[1][j] + A[2][i]*B[2][j];
  return out;
}
function slerp(qa, qb, t) {
  let d = qa[0]*qb[0] + qa[1]*qb[1] + qa[2]*qb[2] + qa[3]*qb[3];
  let b = qb;
  if (d < 0) { d = -d; b = [-qb[0], -qb[1], -qb[2], -qb[3]]; }
  if (d > 0.99995) {
    const q = [qa[0]+t*(b[0]-qa[0]), qa[1]+t*(b[1]-qa[1]), qa[2]+t*(b[2]-qa[2]), qa[3]+t*(b[3]-qa[3])];
    const n = Math.hypot(q[0], q[1], q[2], q[3]) || 1;
    return [q[0]/n, q[1]/n, q[2]/n, q[3]/n];
  }
  const th = Math.acos(clamp(d, -1, 1));
  const s = Math.sin(th);
  const w0 = Math.sin((1-t)*th)/s, w1 = Math.sin(t*th)/s;
  return [w0*qa[0]+w1*b[0], w0*qa[1]+w1*b[1], w0*qa[2]+w1*b[2], w0*qa[3]+w1*b[3]];
}
function vecRaDec(v) {
  const vn = norm3(v);
  return [mod360(Math.atan2(vn[1], vn[0]) * DEG), Math.asin(clamp(vn[2], -1, 1)) * DEG];
}
function fmtHMS(raDeg) {
  const hrs = mod360(raDeg) / 15;
  const h = Math.floor(hrs);
  const m = Math.floor((hrs - h) * 60);
  const s = ((hrs - h) * 60 - m) * 60;
  return `${String(h).padStart(2,'0')}h${String(m).padStart(2,'0')}m${s.toFixed(1).padStart(4,'0')}s`;
}
function fmtDMS(decDeg) {
  const sgn = decDeg < 0 ? '-' : '+';
  const ad = Math.abs(decDeg);
  const d = Math.floor(ad);
  const m = Math.floor((ad - d) * 60);
  const s = ((ad - d) * 60 - m) * 60;
  return `${sgn}${String(d).padStart(2,'0')}\u00b0${String(m).padStart(2,'0')}'${s.toFixed(0).padStart(2,'0')}"`;
}
function fmtClock(sec) {
  const s = Math.max(0, Math.floor(sec));
  const hh = Math.floor(s / 3600);
  const mm = Math.floor((s % 3600) / 60);
  const ss = s % 60;
  return `${String(hh).padStart(2,'0')}:${String(mm).padStart(2,'0')}:${String(ss).padStart(2,'0')}`;
}
function fmtUtc(unixSec) {
  const d = new Date(unixSec * 1000);
  return d.toISOString().replace("T", " ").slice(0, 19) + "Z";
}
function fmtLST(satRaDeg, sunRaDeg) {
  const ha = ((satRaDeg - sunRaDeg + 180) % 360 + 360) % 360 - 180;
  const lst = ((12 + ha / 15) % 24 + 24) % 24;
  let hh = Math.floor(lst), mm = Math.round((lst - hh) * 60);
  if (mm === 60) { hh = (hh + 1) % 24; mm = 0; }
  return `~${String(hh).padStart(2,'0')}:${String(mm).padStart(2,'0')}`;
}

// In-browser CCSDS .bin & .level.csv decoders (exact v6 parity with Python extractor)
const CRC_TBL = new Uint16Array(256);
for (let i = 0; i < 256; i++) {
  let c = i << 8;
  for (let b = 0; b < 8; b++) c = (c & 0x8000) ? (((c << 1) ^ 0x1021) & 0xFFFF) : ((c << 1) & 0xFFFF);
  CRC_TBL[i] = c;
}
function checkCRC16(u8, off) {
  let crc = 0xFFFF;
  for (let j = 0; j < 594; j++) crc = ((crc << 8) ^ CRC_TBL[((crc >> 8) ^ u8[off + j]) & 0xFF]) & 0xFFFF;
  return crc === ((u8[off + 594] << 8) | u8[off + 595]);
}
function dec1750(u8, off) {
  let m = (u8[off] << 16) | (u8[off + 1] << 8) | u8[off + 2];
  if (m >= 0x800000) m -= 0x1000000;
  const e = u8[off + 3] >= 128 ? u8[off + 3] - 256 : u8[off + 3];
  return (m / 8388608.0) * Math.pow(2.0, e);
}
function scanCcsdsFramesJs(u8) {
  const nRaw = u8.length, end = nRaw - 596;
  const stats = {
    n_slots: Math.floor(nRaw / 596),
    rem_bytes: nRaw % 596,
    crc_valid: 0, crc_bad: 0, byte_resyncs: 0, trailing_bytes: 0
  };
  const validOffs = [];
  let pos = 0, slotIdx = 0, hdrB0 = -1, hdrB1Hi = -1, lastValidEnd = 0;
  while (pos <= end) {
    if (checkCRC16(u8, pos)) {
      if (hdrB0 < 0) { hdrB0 = u8[pos]; hdrB1Hi = u8[pos + 1] & 0xF0; }
      stats.crc_valid++;
      lastValidEnd = pos + 596;
      validOffs.push([slotIdx, pos]);
      pos += 596;
      slotIdx++;
    } else {
      stats.crc_bad++;
      const nxt = pos + 596;
      if (nxt <= end && checkCRC16(u8, nxt)) {
        pos = nxt; slotIdx++; continue;
      }
      let resynced = false;
      const scanHi = Math.min(end + 1, nxt);
      if (hdrB0 >= 0) {
        for (let c = pos + 1; c < scanHi; c++) {
          if (u8[c] === hdrB0 && (u8[c + 1] & 0xF0) === hdrB1Hi && checkCRC16(u8, c)) {
            stats.byte_resyncs++;
            pos = c; slotIdx++; resynced = true; break;
          }
        }
      } else {
        for (let c = pos + 1; c < scanHi; c++) {
          if ((u8[c] & 0xC0) === 0x00 && checkCRC16(u8, c)) {
            stats.byte_resyncs++;
            pos = c; slotIdx++; resynced = true; break;
          }
        }
      }
      if (!resynced) { pos = nxt; slotIdx++; }
    }
  }
  stats.trailing_bytes = lastValidEnd > 0 ? (nRaw - lastValidEnd) : nRaw;
  return { validOffs, stats };
}
function decimateMinMax(series, maxPts, valCols, gapThresh = 20.0) {
  const n = series.length;
  if (n <= maxPts || maxPts < 8) return series;
  const keep = new Set([0, n - 1]);
  if (gapThresh > 0) {
    for (let idx = 1; idx < n; idx++) {
      if ((series[idx][0] - series[idx - 1][0]) > gapThresh) {
        keep.add(idx - 1);
        keep.add(idx);
      }
    }
  }
  let nB = Math.max(1, Math.floor((maxPts - keep.size) / (2 * valCols.length)));
  nB = Math.max(1, Math.min(nB, n - 2));
  const span = n - 2;
  for (let b = 0; b < nB; b++) {
    const i0 = 1 + Math.floor((b * span) / nB);
    const i1 = 1 + Math.floor(((b + 1) * span) / nB);
    if (i0 >= i1) continue;
    for (const c of valCols) {
      let loI = i0, hiI = i0, loV = series[i0][c], hiV = series[i0][c];
      for (let k = i0 + 1; k < i1; k++) {
        const v = series[k][c];
        if (v < loV) { loV = v; loI = k; }
        if (v > hiV) { hiV = v; hiI = k; }
      }
      keep.add(loI);
      keep.add(hiI);
    }
  }
  return Array.from(keep).sort((a, b) => a - b).map(idx => series[idx]);
}
function compactBurn460Js(burn460All, maxPts = 1600) {
  const n = burn460All.length;
  if (n === 0) return [];
  const nonflat = [];
  for (let i = 0; i < n; i++) {
    const cur = burn460All[i];
    if (i === 0 || i === n - 1) nonflat.push(cur);
    else {
      const p = burn460All[i - 1], nx = burn460All[i + 1];
      const sameP = cur[1]===p[1] && cur[2]===p[2] && cur[3]===p[3] && cur[4]===p[4] && cur[5]===p[5];
      const sameN = cur[1]===nx[1] && cur[2]===nx[2] && cur[3]===nx[3] && cur[4]===nx[4] && cur[5]===nx[5];
      if ((cur[0] - p[0]) > 2 || (nx[0] - cur[0]) > 2 || !sameP || !sameN) nonflat.push(cur);
    }
  }
  const m = nonflat.length;
  if (m <= maxPts) return nonflat;
  const keep = new Set([0, m - 1]);
  for (let i = 1; i < m; i++) {
    const p = nonflat[i - 1], c = nonflat[i];
    const isStep = (
      (c[0] - p[0]) > 2
      || c[5] !== p[5]
      || Math.abs(c[1] - p[1]) > 15
      || Math.abs(c[2] - p[2]) > 50
      || Math.abs(c[3] - p[3]) > 20
      || Math.abs(c[4] - p[4]) > 50
    );
    if (isStep) { keep.add(i - 1); keep.add(i); }
  }
  for (let i = 1; i < m - 1; i++) {
    const p1 = nonflat[i - 1][1], c1 = nonflat[i][1], n1 = nonflat[i + 1][1];
    if ((c1 >= p1 && c1 > n1) || (c1 <= p1 && c1 < n1)) {
      if ((nonflat[i][0] - nonflat[i - 1][0]) <= 3 && (nonflat[i + 1][0] - nonflat[i][0]) <= 3) keep.add(i);
    }
  }
  const rem = Math.max(200, maxPts - keep.size);
  const step = Math.max(2, Math.floor(m / rem));
  for (let i = 0; i < m; i += step) keep.add(i);
  return Array.from(keep).sort((a, b) => a - b).map(idx => nonflat[idx]);
}
function computeBurnWindowsJs(burnStates, planEvents, orbSeries, mf0U32, burn460All, durS) {
  const wins = [];
  let st0 = null;
  for (const b of burnStates) {
    if (b.st === 0x0077 && st0 === null) st0 = b.t;
    else if (b.st !== 0x0077 && st0 !== null) { wins.push([st0, b.t]); st0 = null; }
  }
  if (st0 !== null) wins.push([st0, durS]);
  return wins.map(([t0, t1]) => {
    const dur = +(t1 - t0).toFixed(1);
    let plan = null;
    for (const p of planEvents) { if (p.t <= t0) plan = p; else break; }

    let ramps = 0, inUp = false, upStartV = 0, prevV = null;
    for (const rec of burn460All) {
      if (rec[0] < t0 - 1 || rec[0] > t1 + 1) continue;
      const v = rec[1];
      if (prevV !== null) {
        if ((v - prevV) > 10 && !inUp) { inUp = true; upStartV = prevV; }
        else if ((v - prevV) <= 0 && inUp) { inUp = false; if ((prevV - upStartV) > 50) ramps++; }
      }
      prevV = v;
    }
    if (inUp && prevV !== null && (prevV - upStartV) > 50) ramps++;

    let uPre = null, uPost = null;
    for (const rec of mf0U32) {
      if (rec[0] <= t0) uPre = rec[1];
      if (rec[0] <= t1 + 35) uPost = rec[1];
    }
    const u386Delta = (uPre !== null && uPost !== null) ? (uPost - uPre) : null;

    let gauss = null;
    if (plan && orbSeries && orbSeries.length > 0) {
      let preO = null, postO = null;
      const mids = [];
      for (const o of orbSeries) {
        if (o[0] <= t0) preO = o;
        if (o[0] >= t0 && o[0] <= t1) mids.push(o);
        if (postO === null && o[0] >= t1) postO = o;
      }
      if (preO && postO && mids.length > 0) {
        const midO = mids[Math.floor(mids.length / 2)];
        const a0 = preO[1];
        const vOrb = Math.sqrt(MU_EARTH_KM3_S2 / a0) * 1000.0;
        const daPred = (2.0 * a0 * 1000.0 / vOrb) * plan.dv_e;
        const daObs = (postO[1] - preO[1]) * 1000.0;
        const uMid = mod2pi(midO[6] + midO[7]);
        const dth = SIDEREAL_RATE * (plan.dur_s > 0 ? plan.dur_s : dur);
        const arc = dth > 1e-6 ? (Math.sin(dth / 2) / (dth / 2)) : 1.0;
        const dixO = postO[4] - preO[4], diyO = postO[5] - preO[5];
        const dixP = (plan.dv_n / vOrb) * Math.cos(uMid) * arc;
        const diyP = (plan.dv_n / vOrb) * Math.sin(uMid) * arc;
        const diO = Math.hypot(dixO, diyO), diP = Math.hypot(dixP, diyP);
        let angErr = null;
        if (diO > 1e-7 && diP > 1e-7) {
          angErr = +(Math.acos(clamp((dixO*dixP + diyO*diyP) / (diO * diP), -1, 1)) * DEG).toFixed(2);
        }
        gauss = {
          da_pred_m: +daPred.toFixed(2),
          da_obs_m: +daObs.toFixed(2),
          di_pred_deg: +(diP * DEG).toFixed(5),
          di_obs_deg: +(diO * DEG).toFixed(5),
          di_err_deg: angErr
        };
      }
    }
    return {
      t0: +t0.toFixed(1), t1: +t1.toFixed(1), dur_s: dur,
      plan_dur_s: plan ? plan.dur_s : null,
      dv: plan ? [plan.dv_e, plan.dv_n, plan.dv_r] : null,
      ramps_462: ramps, u386_delta: u386Delta, gauss
    };
  });
}

function parseLevelCsvText(text, filename, maxDt = null, refUnix0 = null) {
  const lines = text.trim().split(/\r?\n/);
  if (lines.length < 2) throw new Error("Empty CSV file.");
  const hdr = lines[0].split(",").map(s => s.trim());
  const iU = hdr.indexOf("unix_s"), iO = hdr.indexOf("offset_hz"), iC = hdr.indexOf("cn0_dbhz"),
        iL = hdr.indexOf("level_db"), iK = hdr.indexOf("locked");
  if (iU < 0 || iO < 0 || iC < 0) throw new Error("Missing unix_s / offset_hz / cn0_dbhz columns.");
  const needIdx = Math.max(iU, iO, iC, iL, iK);
  const rows = [];
  let skippedBad = 0;
  for (let i = 1; i < lines.length; i++) {
    const cols = lines[i].split(",");
    if (cols.length <= needIdx) { skippedBad++; continue; }
    if (!cols[iU].trim() || !cols[iO].trim() || !cols[iC].trim()) { skippedBad++; continue; }
    const u = Number(cols[iU]), o = Number(cols[iO]), c = Number(cols[iC]);
    const l = iL >= 0 ? Number(cols[iL]) : 0;
    const kr = iK >= 0 ? Number(cols[iK]) : 1;
    if (isFinite(u) && isFinite(o) && isFinite(c) && isFinite(l) && isFinite(kr)) {
      rows.push([u, o, c, l, kr >= 0.5 ? 1 : 0]);
    } else {
      skippedBad++;
    }
  }
  if (!rows.length) throw new Error("No numeric rows in .level.csv.");

  const rawU0 = rows[0][0];
  const u0 = (refUnix0 !== null && isFinite(refUnix0)) ? refUnix0 : rawU0;
  const rawSpan = Math.max(0, rows[rows.length - 1][0] - u0);
  let useRows = rows, clippedTail = 0;
  if (maxDt !== null && maxDt > 0) {
    const inRange = rows.filter(r => (r[0] - u0) >= -1.0 && (r[0] - u0) <= (maxDt + 1.0));
    if (inRange.length > 0) {
      if (rawSpan > maxDt + 2.0) clippedTail = +(rawSpan - maxDt).toFixed(1);
      useRows = inRange;
    }
  }

  const unlockSpans = [];
  let uStart = null;
  for (const r of useRows) {
    const dt = Math.max(0, r[0] - u0);
    if (r[4] === 0 && uStart === null) uStart = dt;
    else if (r[4] === 1 && uStart !== null) {
      unlockSpans.push([+uStart.toFixed(2), +dt.toFixed(2)]);
      uStart = null;
    }
  }
  if (uStart !== null) unlockSpans.push([+uStart.toFixed(2), +Math.max(0, useRows[useRows.length - 1][0] - u0).toFixed(2)]);

  const step = Math.max(1, Math.floor(useRows.length / 800));
  const pts = [];
  const pushPt = (r) => {
    let dt = +Math.max(0, r[0] - u0).toFixed(2);
    if (maxDt !== null && dt > maxDt) dt = +maxDt.toFixed(2);
    pts.push([dt, +r[1].toFixed(2), +r[2].toFixed(2), +r[3].toFixed(2), r[4]]);
  };
  for (let i = 0; i < useRows.length; i += step) pushPt(useRows[i]);
  if ((useRows.length - 1) % step !== 0) pushPt(useRows[useRows.length - 1]);

  return {
    file: filename, unix0: +u0.toFixed(3), unix1: +useRows[useRows.length - 1][0].toFixed(3),
    anchored_csv: (refUnix0 !== null && isFinite(refUnix0)),
    rows: useRows.length, raw_rows: rows.length, skipped_bad: skippedBad,
    clipped_tail_s: clippedTail, unlock_spans: unlockSpans, pts
  };
}

function parseBinBuffers(entries) {
  // entries: array of { name, buf }; auto-sorts chronologically by first valid OBC and stitches
  const scanned = [];
  for (const ent of entries) {
    const u8 = new Uint8Array(ent.buf);
    const dv = new DataView(ent.buf);
    const res = scanCcsdsFramesJs(u8);
    if (res.validOffs.length === 0) throw new Error(`No valid CRC-16 frames found in ${ent.name}.`);
    const off0 = res.validOffs[0][1];
    const b01 = dv.getUint16(off0, false);
    const firstScid = (b01 >> 4) & 0x3FF;
    const firstObc = dv.getUint32(off0 + 12, false);
    scanned.push({ name: ent.name, u8, dv, validOffs: res.validOffs, stats: res.stats, firstScid, firstObc });
  }
  scanned.sort((a, b) => a.firstObc - b.firstObc);
  const scidSet = new Set(scanned.map(s => s.firstScid));
  if (scidSet.size > 1) throw new Error(`Cannot stitch captures from multiple SCIDs: ${Array.from(scidSet).join(", ")}`);

  let totalSlots = 0, totalValid = 0, totalBad = 0, totalResyncs = 0, totalRemBytes = 0, totalTrailingBytes = 0;
  let obcRepeats = 0, mcfcJumps = 0;
  const gaps = [], sources = [];
  let scid = 0, vcid = 0, obc0 = null, obcEnd = 0, prevObc = null, prevMcfc = null;
  let firstClcw = null, prevOcf = null;
  let firstTc = null, prevTc = null;
  let firstEv124 = null, prevEv124Hex = null;
  const ev124Events = [], mf0U32 = [], planEvents = [], burnStates = [], burn460All = [];
  let lastMf0U32Rec = null, lastPlan = null, prevBurnSt = null;
  const clcwEvents = [], tcEvents = [], q1750Raw = [], f92Raw = [], keyframes = [];
  const orbSeries = [], sunSeries = [], m15Series = [], om13Series = [];
  const attErrRaw = [], m104Raw = [];
  let pendingQ = null, globalFrOffset = 0;
  const recOffs = [142,154,166,178,190,204,216,228,240,252,266,278,290,302,314];

  const decClcw = (val) => ({
    raw: val, vc: (val >>> 18) & 0x3F, cop: (val >>> 24) & 3, farm_b: (val >>> 9) & 3,
    no_rf: (val >>> 15) & 1, no_bl: (val >>> 14) & 1,
    lockout: (val >>> 13) & 1, wait: (val >>> 12) & 1, retx: (val >>> 11) & 1,
    nr: val & 0xFF
  });

  for (let sIdx = 0; sIdx < scanned.length; sIdx++) {
    const src = scanned[sIdx];
    const { u8, dv, validOffs, stats } = src;
    let srcObc0 = null, srcObcEnd = null;
    let atBoundary = sIdx > 0;
    pendingQ = null;

    for (const [slotI, off] of validOffs) {
      const i = globalFrOffset + slotI;
      const b01 = dv.getUint16(off, false);
      if (obc0 === null) { scid = (b01 >> 4) & 0x3FF; vcid = (b01 >> 1) & 0x7; }
      const obc = dv.getUint32(off + 12, false);
      if (obc0 === null) obc0 = obc;
      if (srcObc0 === null) srcObc0 = obc;
      if (prevObc !== null && atBoundary && obc < prevObc) continue;

      const mcfc = u8[off + 2];
      if (prevMcfc !== null && (((mcfc - prevMcfc) & 0xFF) !== 1)) mcfcJumps++;
      prevMcfc = mcfc;

      if (prevObc !== null) {
        const dObc = obc - prevObc;
        if (dObc > 1) gaps.push([prevObc - obc0, obc - obc0, dObc - 1, atBoundary ? "stitch" : "fade"]);
        else if (dObc === 0 && !atBoundary) obcRepeats++;
      }
      atBoundary = false;
      prevObc = obc;
      obcEnd = obc;
      srcObcEnd = obc;
      const tEl = obc - obc0;
      const mf = u8[off + 7];

      const w462 = dv.getUint16(off + 462, false), w464 = dv.getUint16(off + 464, false), w466 = dv.getUint16(off + 466, false);
      const st470 = dv.getUint16(off + 470, false), w472 = dv.getUint16(off + 472, false), st486 = dv.getUint16(off + 486, false);
      for (const [half, sv] of [[0.0, st470], [0.5, st486]]) {
        if (prevBurnSt === null || sv !== prevBurnSt) {
          burnStates.push({ t: +(tEl + half).toFixed(1), obc: +(obc + half).toFixed(1), fr: i, st: sv });
          prevBurnSt = sv;
        }
      }
      burn460All.push([tEl, w462, w464, w466, w472, st470]);

      const tcRx = dv.getUint16(off + 18, false), tcEx = dv.getUint16(off + 20, false);
      if (firstTc === null) firstTc = { rx: tcRx, ex: tcEx };
      if (prevTc !== null && (tcRx !== prevTc[0] || tcEx !== prevTc[1])) {
        const tags = [];
        if (tcRx !== prevTc[0]) tags.push(`TC_CNT1(@18) ${prevTc[0]}->${tcRx}`);
        if (tcEx !== prevTc[1]) tags.push(`TC_CNT2(@20) ${prevTc[1]}->${tcEx}`);
        tcEvents.push({ fr: i, t: tEl, obc, rx: tcRx, ex: tcEx, ev: tags.join("; ") });
      }
      prevTc = [tcRx, tcEx];

      const ocf = dv.getUint32(off + 590, false);
      if (firstClcw === null) { firstClcw = decClcw(ocf); firstClcw.t = tEl; firstClcw.fr = i; }
      if (prevOcf !== null && ocf !== prevOcf) {
        const cp = decClcw(prevOcf), cc = decClcw(ocf), tags = [];
        if (cc.nr !== cp.nr) tags.push(`TC_ACCEPTED N(R) ${cp.nr}->${cc.nr}`);
        if (cc.no_bl !== cp.no_bl) tags.push(cc.no_bl === 0 ? "BITLOCK_ACQ" : "BITLOCK_LOST");
        if (cc.no_rf !== cp.no_rf) tags.push(cc.no_rf === 1 ? "RF_LOST" : "RF_OK");
        if (cc.lockout !== cp.lockout) tags.push(cc.lockout === 1 ? "LOCKOUT_SET" : "LOCKOUT_CLR");
        if (cc.wait !== cp.wait) tags.push(cc.wait === 1 ? "WAIT_SET" : "WAIT_CLR");
        if (cc.retx !== cp.retx) tags.push(cc.retx === 1 ? "RETX_SET" : "RETX_CLR");
        if (cc.vc !== cp.vc) tags.push(`VC ${cp.vc}->${cc.vc}`);
        if (cc.farm_b !== cp.farm_b) tags.push(`FARM-B ${cp.farm_b}->${cc.farm_b}`);
        if (!tags.length) tags.push("CLCW 0x" + ocf.toString(16).toUpperCase().padStart(8, "0"));
        clcwEvents.push({
          fr: i, t: tEl, obc, hex: "0x" + ocf.toString(16).toUpperCase().padStart(8, "0"),
          no_rf: cc.no_rf, no_bl: cc.no_bl, lockout: cc.lockout, wait: cc.wait, retx: cc.retx,
          nr: cc.nr, vc: cc.vc, farm_b: cc.farm_b, ev: tags.join("; ")
        });
      }
      prevOcf = ocf;

      if ((mf % 7) === 0) {
        let evHex = "";
        for (let k = 124; k < 136; k++) evHex += u8[off + k].toString(16).toUpperCase().padStart(2, "0");
        if (evHex !== prevEv124Hex) {
          const evObj = {
            fr: i, mf, t: tEl, obc,
            code: evHex.slice(0, 12),
            u16_130: dv.getUint16(off + 130, false),
            obc_132: dv.getUint32(off + 132, false),
          };
          if (firstEv124 === null) firstEv124 = evObj;
          else ev124Events.push(evObj);
          prevEv124Hex = evHex;
        }
      }
      if ((mf % 4) === 0) {
        const e80 = dec1750(u8, off+80), e84 = dec1750(u8, off+84), e88 = dec1750(u8, off+88);
        if (isFinite(e80) && isFinite(e84) && isFinite(e88) && Math.abs(e80)<0.5 && Math.abs(e84)<0.5 && Math.abs(e88)<0.5) {
          attErrRaw.push([tEl, +(e80*RAD_TO_ARCSEC).toFixed(2), +(e84*RAD_TO_ARCSEC).toFixed(2), +(e88*RAD_TO_ARCSEC).toFixed(2)]);
        }
        const q = [dec1750(u8, off+100), dec1750(u8, off+104), dec1750(u8, off+108), dec1750(u8, off+112)];
        if (q.every(isFinite)) {
          const n = Math.hypot(q[0], q[1], q[2], q[3]);
          if (n > 0.99 && n < 1.01) q1750Raw.push([tEl, q[0]/n, q[1]/n, q[2]/n, q[3]/n]);
        }
        const v92 = dec1750(u8, off+92), v96 = dec1750(u8, off+96);
        if (isFinite(v92) && isFinite(v96) && Math.abs(v92) < 10 && Math.abs(v96) < 10) f92Raw.push([tEl, v92, v96]);
      } else if ((mf % 4) === 1) {
        const v104 = dec1750(u8, off+104), v108 = dec1750(u8, off+108), v112 = dec1750(u8, off+112);
        if (isFinite(v104) && isFinite(v108) && isFinite(v112) && Math.abs(v104)<100 && Math.abs(v108)<100 && Math.abs(v112)<100) {
          m104Raw.push([tEl, +v104.toFixed(5), +v108.toFixed(5), +v112.toFixed(5)]);
        }
      }
      if (mf === 0) {
        const s = [dec1750(u8, off+170), dec1750(u8, off+174), dec1750(u8, off+178)];
        if (s.every(isFinite)) {
          const sn = Math.hypot(s[0], s[1], s[2]);
          if (sn > 0.99 && sn < 1.01) sunSeries.push([tEl, s[0]/sn, s[1]/sn, s[2]/sn]);
        }
        const u386 = dv.getUint32(off+386, false), u394 = dv.getUint32(off+394, false);
        const u402 = dv.getUint32(off+402, false), u410 = dv.getUint32(off+410, false);
        const uRec = [tEl, u386, u394, u402, u410];
        const prevU = mf0U32.length > 0 ? mf0U32[mf0U32.length - 1] : null;
        if (!prevU || prevU[1]!==u386 || prevU[2]!==u394 || prevU[3]!==u402 || prevU[4]!==u410) mf0U32.push(uRec);
        lastMf0U32Rec = uRec;
      } else if (mf === 2) {
        const a = dec1750(u8, off+146) / 1000.0;
        const ex = dec1750(u8, off+150), ey = dec1750(u8, off+154);
        const ix = dec1750(u8, off+158), iy = dec1750(u8, off+162);
        const lon = dec1750(u8, off+166), gmst = dec1750(u8, off+170);
        if ([a,ex,ey,ix,iy,lon,gmst].every(isFinite) && a > 35000 && a < 50000) {
          orbSeries.push([tEl, a, ex, ey, ix, iy, lon, gmst]);
        }
        const dvE = dec1750(u8, off+210), dvN = dec1750(u8, off+214), dvR = dec1750(u8, off+218);
        const f222 = dec1750(u8, off+222), durS = dec1750(u8, off+226);
        if ([dvE,dvN,dvR,f222,durS].every(isFinite) && durS >= 0 && durS < 86400 && Math.abs(dvE) < 100) {
          const pt = [+dvE.toFixed(5), +dvN.toFixed(5), +dvR.toFixed(5), +f222.toFixed(4), +durS.toFixed(1)];
          if (!lastPlan || pt.some((v, idx) => Math.abs(v - lastPlan[idx]) > 1e-4)) {
            planEvents.push({ fr: i, t: tEl, obc, dv_e: pt[0], dv_n: pt[1], dv_r: pt[2], f222: pt[3], dur_s: pt[4] });
            lastPlan = pt;
          }
        }
      } else if (mf === 15) {
        const a382 = dec1750(u8, off+382), a390 = dec1750(u8, off+390), a406 = dec1750(u8, off+406);
        const r346 = dec1750(u8, off+346), r398 = dec1750(u8, off+398);
        if ([a382,a390,a406,r346,r398].every(isFinite)) m15Series.push([tEl, a382, a390, a406, r346, r398]);
      }
      if (mf === 12 || mf === 26) {
        const q1 = [dv.getFloat64(off+150,false), dv.getFloat64(off+158,false), dv.getFloat64(off+166,false), dv.getFloat64(off+174,false)];
        const q2 = [dv.getFloat64(off+222,false), dv.getFloat64(off+230,false), dv.getFloat64(off+238,false), dv.getFloat64(off+246,false)];
        const q3 = [dv.getFloat64(off+262,false), dv.getFloat64(off+270,false), dv.getFloat64(off+278,false), dv.getFloat64(off+286,false)];
        const normQ = (q) => {
          if (!q.every(isFinite)) return null;
          const n = Math.hypot(q[0], q[1], q[2], q[3]);
          return (n > 0.99 && n < 1.01) ? [q[0]/n, q[1]/n, q[2]/n, q[3]/n] : null;
        };
        const n1 = normQ(q1), n2 = normQ(q2), n3 = normQ(q3);
        pendingQ = (n1 && n2 && n3) ? { fr: i, t: tEl, obc, mf, q1: n1, q2: n2, q3: n3 } : null;
      } else if (mf === 13 || mf === 27) {
        if (mf === 13) {
          const om = dec1750(u8, off+332);
          if (isFinite(om) && Math.abs(om) < 0.01) om13Series.push([tEl, om]);
        }
        if (pendingQ && pendingQ.mf === mf - 1 && (i - pendingQ.fr) === 1 && (tEl - pendingQ.t) >= 0 && (tEl - pendingQ.t) <= 1) {
          const st = [];
          for (let s = 0; s < recOffs.length; s++) {
            const ro = off + recOffs[s];
            const tag = u8[ro];
            const head = ((tag & 0xC0) === 0x40) ? 0 : (((tag & 0xC0) === 0x80) ? 1 : -1);
            const u16 = dv.getUint16(ro + 2, false);
            const sx = dv.getFloat32(ro + 4, false), sy = dv.getFloat32(ro + 8, false);
            if (head >= 0 && isFinite(sx) && isFinite(sy) && Math.abs(sx) <= 1 && Math.abs(sy) <= 1) st.push([s, head, u16, sx, sy]);
          }
          keyframes.push({
            fr: pendingQ.fr, t: pendingQ.t, obc: pendingQ.obc, mf: pendingQ.mf,
            q1: pendingQ.q1, q2: pendingQ.q2, q3: pendingQ.q3, st
          });
          pendingQ = null;
        }
      }
    }

    totalSlots += stats.n_slots;
    totalValid += stats.crc_valid;
    totalBad += stats.crc_bad;
    totalResyncs += stats.byte_resyncs;
    totalRemBytes += stats.rem_bytes;
    totalTrailingBytes += stats.trailing_bytes;
    sources.push({
      file: src.name, obc0: srcObc0, obc_end: srcObcEnd,
      crc_valid: stats.crc_valid, crc_bad: stats.crc_bad,
      rem_bytes: stats.rem_bytes, byte_resyncs: stats.byte_resyncs
    });
    globalFrOffset += stats.n_slots;
  }

  if (totalValid === 0 || keyframes.length === 0) {
    throw new Error(`No valid CCSDS AOCS keyframes found (${totalValid}/${totalSlots} passed CRC-16).`);
  }
  for (const key of ["q1","q2","q3"]) {
    for (let i = 1; i < keyframes.length; i++) {
      const a = keyframes[i-1][key], b = keyframes[i][key];
      if (a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3] < 0) keyframes[i][key] = [-b[0],-b[1],-b[2],-b[3]];
    }
  }
  if (q1750Raw.length > 0) {
    const r0 = keyframes[0].q1, q0 = q1750Raw[0];
    if (r0[0]*q0[1]+r0[1]*q0[2]+r0[2]*q0[3]+r0[3]*q0[4] < 0) q1750Raw[0] = [q0[0],-q0[1],-q0[2],-q0[3],-q0[4]];
    for (let i = 1; i < q1750Raw.length; i++) {
      const a = q1750Raw[i-1], b = q1750Raw[i];
      if (a[1]*b[1]+a[2]*b[2]+a[3]*b[3]+a[4]*b[4] < 0) q1750Raw[i] = [b[0],-b[1],-b[2],-b[3],-b[4]];
    }
  }
  if (lastMf0U32Rec && mf0U32.length > 0 && mf0U32[mf0U32.length - 1][0] !== lastMf0U32Rec[0]) {
    mf0U32.push(lastMf0U32Rec);
  }
  const durS = obcEnd - obc0;
  const burnWindows = computeBurnWindowsJs(burnStates, planEvents, orbSeries, mf0U32, burn460All, durS);
  const durScale = Math.max(1.0, Math.min(2.5, durS / 86400.0));
  const burnBudget = Math.min(4000, Math.floor(1600 * Math.max(1.0, burnWindows.length / 2.0)));
  const dispName = scanned.length === 1 ? scanned[0].name : `${scanned[0].name} (+${scanned.length - 1} stitched)`;

  return {
    schema: 6, file: dispName, sources, scid, vcid,
    n_frames: totalSlots, crc_valid: totalValid, crc_bad: totalBad,
    byte_resyncs: totalResyncs, rem_bytes: totalRemBytes, trailing_bytes: totalTrailingBytes,
    gaps, obc_repeats: obcRepeats, mcfc_jumps: mcfcJumps,
    obc0, obc_end: obcEnd, duration_s: durS, bin_unix0: null,
    first_clcw: firstClcw, clcw_events: clcwEvents,
    first_tc: firstTc, tc_events: tcEvents,
    first_ev124: firstEv124, ev124_events: ev124Events,
    mf0_u32: mf0U32, plan_events: planEvents, burn_states: burnStates,
    burn_windows: burnWindows,
    burn460: compactBurn460Js(burn460All, burnBudget),
    att_err: decimateMinMax(attErrRaw, Math.floor(1800 * durScale), [1, 2, 3], 20.0),
    att_err_raw_n: attErrRaw.length,
    m104: decimateMinMax(m104Raw, Math.floor(1200 * durScale), [1, 2, 3], 20.0),
    keyframes, orb_series: orbSeries, sun_series: sunSeries, m15_series: m15Series, om13_series: om13Series,
    q1750: decimateMinMax(q1750Raw, Math.floor(1200 * durScale), [1, 2, 3, 4], 20.0),
    f92: decimateMinMax(f92Raw, Math.floor(1200 * durScale), [1, 2], 20.0),
    rf: null
  };
}

const state = {
  playing: false,
  speed: 60,
  tCur: 0,
  lastTs: null,
  orbMode: "3d",
  stMode: "cam",
  chartMode: "quat",
  evFilter: "all",
  mergedEvents: [],
  camOrb: { yaw: -0.65, pitch: 0.42, zoom: 1.0 },
  camBody: { yaw: 0.65, pitch: 0.38, zoom: 1.0 },
  starScreenPts: [],
  lastEval: null,
  lastChartMeta: null,
  liveEnabled: Boolean(LIVE_CONFIG && LIVE_CONFIG.enabled),
  followLive: Boolean(LIVE_CONFIG && LIVE_CONFIG.enabled),
  liveStatus: (LIVE_CONFIG && LIVE_CONFIG.enabled) ? (LIVE_CONFIG.status || "waiting") : "offline",
  liveSse: null,
  livePollTimer: null,
  liveDirty: false,
  lastEventSig: "",
  lastRfVer: -1,
};

function setupDragRotate(canvas, camObj) {
  let drag = false, lx = 0, ly = 0;
  canvas.addEventListener("mousedown", e => { drag = true; lx = e.clientX; ly = e.clientY; });
  window.addEventListener("mouseup", () => { drag = false; });
  window.addEventListener("mousemove", e => {
    if (!drag) return;
    camObj.yaw += (e.clientX - lx) * 0.008;
    camObj.pitch = clamp(camObj.pitch + (e.clientY - ly) * 0.008, -1.45, 1.45);
    lx = e.clientX; ly = e.clientY;
    renderAll();
  });
  canvas.addEventListener("wheel", e => {
    e.preventDefault();
    camObj.zoom = clamp(camObj.zoom * (e.deltaY > 0 ? 0.92 : 1.09), 0.5, 3.0);
    renderAll();
  }, { passive: false });
}

function project3D(p, cam, cx, cy, scale) {
  const cyaw = Math.cos(cam.yaw), syaw = Math.sin(cam.yaw);
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch);
  const x1 =  p[0]*cyaw - p[1]*syaw;
  const y1 =  p[0]*syaw + p[1]*cyaw;
  const z1 =  p[2];
  const y2 =  y1*cp - z1*sp;
  const z2 =  y1*sp + z1*cp;
  const dist = 3.8;
  const k = (dist / (dist - y2 * 0.28)) * scale * cam.zoom;
  return [cx + x1 * k, cy - z2 * k, y2];
}

function fitCanvas(cv) {
  const rect = cv.parentElement.getBoundingClientRect();
  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  const w = Math.max(10, Math.floor(rect.width));
  const h = Math.max(10, Math.floor(rect.height));
  if (cv.width !== Math.floor(w * dpr) || cv.height !== Math.floor(h * dpr)) {
    cv.width = Math.floor(w * dpr);
    cv.height = Math.floor(h * dpr);
  }
  const ctx = cv.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  return { ctx, w, h };
}

function drawArrow2D(ctx, x0, y0, x1, y1, color, lw, headLen = 8) {
  ctx.save();
  ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = lw;
  ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
  const a = Math.atan2(y1 - y0, x1 - x0);
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  ctx.lineTo(x1 - headLen * Math.cos(a - 0.38), y1 - headLen * Math.sin(a - 0.38));
  ctx.lineTo(x1 - headLen * Math.cos(a + 0.38), y1 - headLen * Math.sin(a + 0.38));
  ctx.closePath(); ctx.fill();
  ctx.restore();
}

function hasGapBetween(t0, t1) {
  const gs = DATA.gaps;
  if (!gs || gs.length === 0 || t1 <= t0) return false;
  for (let i = 0; i < gs.length; i++) {
    const g0 = gs[i][0], g1 = gs[i][1];
    if (g0 >= t1) break;
    if (g1 > t0) return true;
  }
  return false;
}
function findGapAt(t) {
  const gs = DATA.gaps;
  if (!gs || gs.length === 0) return null;
  for (let i = 0; i < gs.length; i++) {
    const g = gs[i];
    if (t < g[0]) break;
    if (t > g[0] && t < g[1]) return { g0: g[0], g1: g[1], missing_s: g[2], kind: g[3] || "fade" };
  }
  return null;
}

function bsearchObj(arr, t) {
  if (!arr || arr.length === 0) return -1;
  if (t < arr[0].t) return -1;
  let lo = 0, hi = arr.length - 1;
  while (lo < hi) {
    const m = (lo + hi + 1) >> 1;
    if (arr[m].t <= t) lo = m; else hi = m - 1;
  }
  return lo;
}
function findKfIndex(t) {
  const kfs = DATA.keyframes;
  let lo = 0, hi = kfs.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (kfs[mid].t <= t) lo = mid; else hi = mid - 1;
  }
  return lo;
}
function bsearchSeriesIdx(arr, t) {
  if (!arr || arr.length === 0) return -1;
  let lo = 0, hi = arr.length - 1;
  while (lo < hi) {
    const m = (lo + hi + 1) >> 1;
    if (arr[m][0] <= t) lo = m; else hi = m - 1;
  }
  return lo;
}
function bsearchSeries(arr, t) {
  const idx = bsearchSeriesIdx(arr, t);
  return idx >= 0 ? arr[idx] : null;
}
function orbRowToObj(r) {
  return r ? { t: r[0], a: r[1], ex: r[2], ey: r[3], ix: r[4], iy: r[5], lon: r[6], gmst: r[7] } : null;
}
function m15RowToObj(r) {
  return r ? { t: r[0], a382: r[1], a390: r[2], a406: r[3], r346: r[4], r398: r[5] } : null;
}
function evalSunAt(t) {
  const ss = DATA.sun_series || [];
  if (!ss.length) return null;
  const i0 = bsearchSeriesIdx(ss, t);
  const i1 = Math.min(i0 + 1, ss.length - 1);
  const s0 = ss[i0], s1 = ss[i1];
  const dt = s1[0] - s0[0];
  const a = dt > 0 ? clamp((t - s0[0]) / dt, 0, 1) : 0;
  return norm3([s0[1] + a*(s1[1]-s0[1]), s0[2] + a*(s1[2]-s0[2]), s0[3] + a*(s1[3]-s0[3])]);
}
function evalRfAt(t) {
  if (!DATA.rf || !DATA.rf.pts || DATA.rf.pts.length === 0) return null;
  const p = bsearchSeries(DATA.rf.pts, t);
  if (!p) return null;
  return { unix: DATA.rf.unix0 + t, offset_hz: p[1], cn0: p[2], level: p[3], locked: p[4] };
}

function evalAtTime(t) {
  const kfs = DATA.keyframes;
  const idx = findKfIndex(t);
  const k0 = kfs[idx];
  const k1 = kfs[Math.min(idx + 1, kfs.length - 1)];
  const dt = k1.t - k0.t;
  const alpha = (dt > 0) ? clamp((t - k0.t) / dt, 0, 1) : 0;
  const inGap = findGapAt(t);

  const q1 = slerp(k0.q1, k1.q1, alpha);
  const q2 = slerp(k0.q2, k1.q2, alpha);
  const q3 = slerp(k0.q3, k1.q3, alpha);
  const R_body = qToR(q1), R_stA = qToR(q2), R_stB = qToR(q3);

  let instRateDegHr = 15.0411;
  if (dt > 0) {
    const dot = clamp(Math.abs(k0.q1[0]*k1.q1[0]+k0.q1[1]*k1.q1[1]+k0.q1[2]*k1.q1[2]+k0.q1[3]*k1.q1[3]), 0, 1);
    instRateDegHr = (2 * Math.acos(dot) * DEG) / (dt / 3600);
  }

  const q17row = bsearchSeries(DATA.q1750, t);
  let q17 = null, qDiff = 0;
  if (q17row) {
    q17 = q17row.slice(1);
    const sgn = (q1[0]*q17[0]+q1[1]*q17[1]+q1[2]*q17[2]+q1[3]*q17[3]) < 0 ? -1 : 1;
    qDiff = Math.hypot(q1[0]-sgn*q17[0], q1[1]-sgn*q17[1], q1[2]-sgn*q17[2], q1[3]-sgn*q17[3]);
  }

  const sun = evalSunAt(t);
  let sunBody = null, sunAzCalc = NaN;
  if (sun) {
    sunBody = matTVec(R_body, sun);
    sunAzCalc = mod2pi(Math.atan2(sunBody[0], sunBody[2]));
  }

  const orb = orbRowToObj(bsearchSeries(DATA.orb_series, t));
  const m15 = m15RowToObj(bsearchSeries(DATA.m15_series, t));
  const omRow = bsearchSeries(DATA.om13_series, t);
  const om13 = omRow ? omRow[1] : -SIDEREAL_RATE;
  const om = Math.abs(om13);

  let gmstLive = NaN, satRa = NaN, rSat = NaN, posEci = null, earthBody = null;
  if (orb) {
    gmstLive = mod2pi(orb.gmst + (t - orb.t) * om);
    satRa = mod2pi(orb.lon + gmstLive);
    rSat = orb.a * (1 - orb.ex*Math.cos(satRa) - orb.ey*Math.sin(satRa));
    posEci = [
      rSat * Math.cos(satRa),
      rSat * Math.sin(satRa),
      rSat * (orb.ix * Math.sin(satRa) - orb.iy * Math.cos(satRa)),
    ];
    earthBody = matTVec(R_body, norm3([-posEci[0], -posEci[1], -posEci[2]]));
  }

  const clcw = Object.assign({}, DATA.first_clcw || { no_rf: 0, no_bl: 1, lockout: 0, wait: 0, retx: 0, nr: 0, vc: 0, cop: 1, farm_b: 0 });
  const cIdx = bsearchObj(DATA.clcw_events, t);
  if (cIdx >= 0) {
    const ev = DATA.clcw_events[cIdx];
    clcw.no_rf = ev.no_rf; clcw.no_bl = ev.no_bl; clcw.nr = ev.nr;
    clcw.vc = ev.vc; clcw.farm_b = ev.farm_b;
    clcw.lockout = ev.lockout || 0; clcw.wait = ev.wait || 0; clcw.retx = ev.retx || 0;
  }

  const tc = Object.assign({}, DATA.first_tc || { rx: 0, ex: 0 });
  const tIdx = bsearchObj(DATA.tc_events, t);
  if (tIdx >= 0) { tc.rx = DATA.tc_events[tIdx].rx; tc.ex = DATA.tc_events[tIdx].ex; }

  let ev124 = DATA.first_ev124 ? Object.assign({}, DATA.first_ev124) : null;
  const eIdx = bsearchObj(DATA.ev124_events, t);
  if (eIdx >= 0) ev124 = DATA.ev124_events[eIdx];

  const pevs = DATA.plan_events || [];
  let planLive = pevs.length > 0 ? pevs[0] : null;
  const pIdx = bsearchObj(pevs, t);
  if (pIdx >= 0) planLive = pevs[pIdx];

  // Nearest or active burn window for Panel 6 Gauss check
  const bwins = DATA.burn_windows || [];
  let burnWinLive = null;
  if (bwins.length > 0) {
    for (const bw of bwins) {
      if (t >= bw.t0 - 1800 && t <= bw.t1 + 3600) { burnWinLive = bw; break; }
    }
    if (!burnWinLive) {
      for (const bw of bwins) { if (bw.t0 <= t) burnWinLive = bw; }
      if (!burnWinLive) burnWinLive = bwins[0];
    }
  }

  const bss = DATA.burn_states || [];
  const bIdx = bsearchObj(bss, t);
  const burnStateLive = bIdx >= 0 ? bss[bIdx].st : 0;
  const burnRow = bsearchSeries(DATA.burn460, t);
  const burnLive = burnRow ? { w462: burnRow[1], w464: burnRow[2], w466: burnRow[3], w472: burnRow[4], st: burnStateLive } : null;

  const attRow = bsearchSeries(DATA.att_err, t);
  const attErrLive = attRow ? { r: attRow[1], p: attRow[2], y: attRow[3] } : null;

  const m104Row = bsearchSeries(DATA.m104, t);
  const m104Live = m104Row ? [m104Row[1], m104Row[2], m104Row[3]] : null;

  const f92Row = bsearchSeries(DATA.f92, t);
  const f92Live = f92Row ? { v92: f92Row[1], v96: f92Row[2] } : null;

  const u32arr = DATA.mf0_u32 || [];
  const u32First = u32arr.length > 0 ? u32arr[0] : null;
  const u32Live = bsearchSeries(u32arr, t);

  const frApprox = inGap ? null : clamp(
    dt > 0 ? Math.round(k0.fr + alpha * (k1.fr - k0.fr)) : Math.round(k0.fr + (t - k0.t)),
    0, DATA.n_frames - 1
  );
  const mfApprox = inGap ? null : ((((k0.mf + Math.round(t - k0.t)) % 28) + 28) % 28);

  const stars = [];
  const k1Map = new Map();
  for (const s of k1.st) k1Map.set(s[0], s);
  for (const s0 of k0.st) {
    const [slot, head, u16, sx0, sy0] = s0;
    let sx = sx0, sy = sy0;
    const s1 = k1Map.get(slot);
    if (!inGap && s1 && s1[1] === head && dt > 0 && dt <= 28 && Math.hypot(s1[3] - sx0, s1[4] - sy0) < 0.015) {
      sx = sx0 + alpha * (s1[3] - sx0);
      sy = sy0 + alpha * (s1[4] - sy0);
    }
    const sz = Math.sqrt(Math.max(0, 1 - sx*sx - sy*sy));
    const vCam = [sx, sy, sz];
    const Rst = head === 0 ? R_stA : R_stB;
    const vEci = matVec(Rst, vCam);
    const vBody = matTVec(R_body, vEci);
    const [ra, dec] = vecRaDec(vEci);
    stars.push({ slot, head, u16, sx, sy, vBody, ra, dec });
  }

  const rfLive = evalRfAt(t);
  const utcLive = (DATA.bin_unix0 !== null && isFinite(DATA.bin_unix0))
    ? (DATA.bin_unix0 + t)
    : (rfLive ? rfLive.unix : null);

  return {
    idx, t, obc: DATA.obc0 + Math.floor(t), frApprox, mfApprox, inGap, utcLive,
    q1, q2, q3, q17, qDiff, R_body, R_stA, R_stB, instRateDegHr,
    sun, sunBody, sunAzCalc, orb, om13, om, gmstLive, satRa, rSat, posEci, earthBody,
    m15, clcw, tc, ev124, planLive, burnWinLive, burnLive, attErrLive, m104Live,
    f92Live, u32Live, u32First, stars, rfLive
  };
}

function drawOrbitPanel(st) {
  const { ctx, w, h } = fitCanvas(document.getElementById("cvOrbit"));
  ctx.fillStyle = "#0b101b";
  ctx.fillRect(0, 0, w, h);
  const orbs = DATA.orb_series || [];
  if (!st.orb || !st.posEci || orbs.length === 0) {
    ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
    ctx.fillText("Waiting for valid MF 2 orbit frame...", 20, 40);
    return;
  }

  const cx = w * 0.52, cy = h * 0.52;
  const orb = st.orb;
  const scaleKm = (Math.min(w, h) * 0.42) / 46000;
  const scaleNorm = Math.min(w, h) * 0.36;
  const aRef = orb.a;
  const pSatN = [st.posEci[0]/aRef, st.posEci[1]/aRef, st.posEci[2]/aRef];
  const stAZ = [st.R_stA[0][2], st.R_stA[1][2], st.R_stA[2][2]];
  const stBZ = [st.R_stB[0][2], st.R_stB[1][2], st.R_stB[2][2]];
  const bodyX = [st.R_body[0][0], st.R_body[1][0], st.R_body[2][0]];
  const orbStep = Math.max(1, Math.floor(orbs.length / 500));

  if (state.orbMode === "2d") {
    document.getElementById("hintOrbit").textContent = "Top-Down North Pole View (J2000 ECI)";
    const toXY = (kmX, kmY) => [cx + kmX * scaleKm, cy - kmY * scaleKm];

    ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(0, cy); ctx.lineTo(w, cy); ctx.moveTo(cx, 0); ctx.lineTo(cx, h); ctx.stroke();

    ctx.strokeStyle = "#475569"; ctx.setLineDash([5, 5]); ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.arc(cx, cy, orb.a * scaleKm, 0, Math.PI * 2); ctx.stroke();
    ctx.setLineDash([]);

    ctx.strokeStyle = "rgba(251, 146, 60, 0.35)"; ctx.lineWidth = 3;
    ctx.beginPath();
    let prevT = null;
    for (let i = 0; i < orbs.length; i += orbStep) {
      const o = orbs[i], ra = mod2pi(o[6] + o[7]);
      const [px, py] = toXY(o[1] * Math.cos(ra), o[1] * Math.sin(ra));
      if (prevT === null || hasGapBetween(prevT, o[0])) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      prevT = o[0];
    }
    const oLast = orbs[orbs.length - 1], raLast = mod2pi(oLast[6] + oLast[7]);
    const [lx, ly] = toXY(oLast[1] * Math.cos(raLast), oLast[1] * Math.sin(raLast));
    if (prevT !== null && !hasGapBetween(prevT, oLast[0])) ctx.lineTo(lx, ly);
    ctx.stroke();

    ctx.strokeStyle = "#fb923c"; ctx.lineWidth = 3.2;
    ctx.beginPath();
    prevT = null;
    for (let i = 0; i < orbs.length && orbs[i][0] <= st.t; i += orbStep) {
      const o = orbs[i], ra = mod2pi(o[6] + o[7]);
      const [px, py] = toXY(o[1] * Math.cos(ra), o[1] * Math.sin(ra));
      if (prevT === null || hasGapBetween(prevT, o[0])) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      prevT = o[0];
    }
    const [sx, sy] = toXY(st.posEci[0], st.posEci[1]);
    if (prevT !== null && !hasGapBetween(prevT, st.t)) ctx.lineTo(sx, sy);
    ctx.stroke();

    const rE = Math.max(10, EARTH_R_KM * scaleKm);
    ctx.fillStyle = "#1d4ed8"; ctx.strokeStyle = "#60a5fa"; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(cx, cy, rE, 0, Math.PI*2); ctx.fill(); ctx.stroke();
    if (st.sun) {
      const sunAng = Math.atan2(st.sun[1], st.sun[0]);
      ctx.fillStyle = "rgba(8, 12, 24, 0.72)";
      ctx.beginPath(); ctx.moveTo(cx, cy);
      ctx.arc(cx, cy, rE, -(sunAng + Math.PI/2), -(sunAng + 3*Math.PI/2), true);
      ctx.closePath(); ctx.fill();
      const [sunX, sunY] = toXY(st.sun[0]*34000, st.sun[1]*34000);
      drawArrow2D(ctx, cx, cy, sunX, sunY, "#facc15", 2.3, 9);
    }

    const [gx, gy] = [cx + rE*Math.cos(st.gmstLive), cy - rE*Math.sin(st.gmstLive)];
    ctx.strokeStyle = "#e2e8f0"; ctx.setLineDash([3, 3]); ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(gx, gy); ctx.stroke();
    ctx.setLineDash([]);
    const [ssx, ssy] = [cx + rE*Math.cos(st.satRa), cy - rE*Math.sin(st.satRa)];
    ctx.fillStyle = "#22c55e"; ctx.beginPath(); ctx.arc(ssx, ssy, 3.5, 0, Math.PI*2); ctx.fill();

    ctx.strokeStyle = "#38bdf8"; ctx.setLineDash([4, 4]); ctx.lineWidth = 1.6;
    ctx.beginPath(); ctx.moveTo(sx, sy); ctx.lineTo(ssx, ssy); ctx.stroke();
    ctx.setLineDash([]);

    const [vx, vy] = toXY(st.posEci[0] + bodyX[0]*13000, st.posEci[1] + bodyX[1]*13000);
    drawArrow2D(ctx, sx, sy, vx, vy, "#fb7185", 1.8, 7);
    const [ax, ay] = toXY(st.posEci[0] + stAZ[0]*19000, st.posEci[1] + stAZ[1]*19000);
    drawArrow2D(ctx, sx, sy, ax, ay, "#c084fc", 1.8, 7);
    const [bx, by] = toXY(st.posEci[0] + stBZ[0]*19000, st.posEci[1] + stBZ[1]*19000);
    drawArrow2D(ctx, sx, sy, bx, by, "#f87171", 1.8, 7);

    ctx.fillStyle = st.inGap ? "#f59e0b" : "#fb923c"; ctx.strokeStyle = "#fff"; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(sx, sy, 5.5, 0, Math.PI*2); ctx.fill(); ctx.stroke();
  } else {
    document.getElementById("hintOrbit").textContent = "Drag to rotate 3D \u2022 Scroll to zoom";
    const P = (v) => project3D(v, state.camOrb, cx, cy, scaleNorm);

    ctx.strokeStyle = "#192438"; ctx.lineWidth = 1;
    const g1 = P([-1.1,0,0]), g2 = P([1.1,0,0]), g3 = P([0,-1.1,0]), g4 = P([0,1.1,0]);
    ctx.beginPath(); ctx.moveTo(g1[0],g1[1]); ctx.lineTo(g2[0],g2[1]); ctx.moveTo(g3[0],g3[1]); ctx.lineTo(g4[0],g4[1]); ctx.stroke();

    ctx.strokeStyle = "#475569"; ctx.setLineDash([4, 4]); ctx.lineWidth = 1.1;
    ctx.beginPath();
    for (let d = 0; d <= 360; d += 4) {
      const th = d * RAD;
      const pz = orb.ix * Math.sin(th) - orb.iy * Math.cos(th);
      const q = P([Math.cos(th), Math.sin(th), pz]);
      if (d === 0) ctx.moveTo(q[0], q[1]); else ctx.lineTo(q[0], q[1]);
    }
    ctx.stroke(); ctx.setLineDash([]);

    ctx.strokeStyle = "rgba(251,146,60,0.32)"; ctx.lineWidth = 2.6;
    ctx.beginPath();
    let prevT = null;
    for (let i = 0; i < orbs.length; i += orbStep) {
      const o = orbs[i], ra = mod2pi(o[6] + o[7]);
      const q = P([Math.cos(ra), Math.sin(ra), o[4]*Math.sin(ra)-o[5]*Math.cos(ra)]);
      if (prevT === null || hasGapBetween(prevT, o[0])) ctx.moveTo(q[0], q[1]); else ctx.lineTo(q[0], q[1]);
      prevT = o[0];
    }
    const oLast = orbs[orbs.length - 1], raLast = mod2pi(oLast[6] + oLast[7]);
    const qLast = P([Math.cos(raLast), Math.sin(raLast), oLast[4]*Math.sin(raLast)-oLast[5]*Math.cos(raLast)]);
    if (prevT !== null && !hasGapBetween(prevT, oLast[0])) ctx.lineTo(qLast[0], qLast[1]);
    ctx.stroke();

    ctx.strokeStyle = "#fb923c"; ctx.lineWidth = 3.0;
    ctx.beginPath();
    prevT = null;
    for (let i = 0; i < orbs.length && orbs[i][0] <= st.t; i += orbStep) {
      const o = orbs[i], ra = mod2pi(o[6] + o[7]);
      const q = P([Math.cos(ra), Math.sin(ra), o[4]*Math.sin(ra)-o[5]*Math.cos(ra)]);
      if (prevT === null || hasGapBetween(prevT, o[0])) ctx.moveTo(q[0], q[1]); else ctx.lineTo(q[0], q[1]);
      prevT = o[0];
    }
    const pSat2 = P(pSatN);
    if (prevT !== null && !hasGapBetween(prevT, st.t)) ctx.lineTo(pSat2[0], pSat2[1]);
    ctx.stroke();

    const rE = EARTH_R_KM / aRef;
    const pO = P([0, 0, 0]);
    const pN = P([0, 0, rE * 2.1]), pS = P([0, 0, -rE * 1.8]);
    ctx.strokeStyle = "#64748b"; ctx.lineWidth = 1.1;
    ctx.beginPath(); ctx.moveTo(pS[0], pS[1]); ctx.lineTo(pN[0], pN[1]); ctx.stroke();
    ctx.fillStyle = "#94a3b8"; ctx.font = "10px Consolas"; ctx.fillText("N", pN[0]-3, pN[1]-4);

    const earthPx = Math.max(9, rE * scaleNorm * state.camOrb.zoom);
    const grad = ctx.createRadialGradient(pO[0]-earthPx*0.3, pO[1]-earthPx*0.3, earthPx*0.1, pO[0], pO[1], earthPx);
    grad.addColorStop(0, "#3b82f6"); grad.addColorStop(1, "#1e3a8a");
    ctx.fillStyle = grad; ctx.strokeStyle = "#60a5fa"; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.arc(pO[0], pO[1], earthPx, 0, Math.PI*2); ctx.fill(); ctx.stroke();

    ctx.strokeStyle = "#e2e8f0"; ctx.setLineDash([2, 2]); ctx.lineWidth = 1.1;
    ctx.beginPath();
    for (let l = -90; l <= 90; l += 15) {
      const lr = l * RAD;
      const q = P([rE*Math.cos(lr)*Math.cos(st.gmstLive), rE*Math.cos(lr)*Math.sin(st.gmstLive), rE*Math.sin(lr)]);
      if (l === -90) ctx.moveTo(q[0], q[1]); else ctx.lineTo(q[0], q[1]);
    }
    ctx.stroke(); ctx.setLineDash([]);

    const pSub = P([rE*Math.cos(st.satRa), rE*Math.sin(st.satRa), 0]);
    ctx.fillStyle = "#22c55e"; ctx.beginPath(); ctx.arc(pSub[0], pSub[1], 3.5, 0, Math.PI*2); ctx.fill();

    ctx.strokeStyle = "#38bdf8"; ctx.setLineDash([4, 4]); ctx.lineWidth = 1.7;
    ctx.beginPath(); ctx.moveTo(pSat2[0], pSat2[1]); ctx.lineTo(pSub[0], pSub[1]); ctx.stroke();
    ctx.setLineDash([]);

    if (st.sun) {
      const pSunTip = P([pSatN[0] + st.sun[0]*0.82, pSatN[1] + st.sun[1]*0.82, pSatN[2] + st.sun[2]*0.82]);
      drawArrow2D(ctx, pSat2[0], pSat2[1], pSunTip[0], pSunTip[1], "#facc15", 2.3, 8);
    }

    const pStA = P([pSatN[0] + stAZ[0]*0.55, pSatN[1] + stAZ[1]*0.55, pSatN[2] + stAZ[2]*0.55]);
    const pStB = P([pSatN[0] + stBZ[0]*0.55, pSatN[1] + stBZ[1]*0.55, pSatN[2] + stBZ[2]*0.55]);
    drawArrow2D(ctx, pSat2[0], pSat2[1], pStA[0], pStA[1], "#c084fc", 1.8, 7);
    drawArrow2D(ctx, pSat2[0], pSat2[1], pStB[0], pStB[1], "#f87171", 1.8, 7);

    ctx.fillStyle = st.inGap ? "#f59e0b" : "#fb923c"; ctx.strokeStyle = "#fff"; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(pSat2[0], pSat2[1], 5.5, 0, Math.PI*2); ctx.fill(); ctx.stroke();
  }

  const [sunRa, sunDec] = st.sun ? vecRaDec(st.sun) : [NaN, NaN];
  const altKm = orb.a - EARTH_EQ_KM;
  document.getElementById("legOrbit").innerHTML =
    `<span style="color:#fb923c">&#9679;</span> GEO a=${orb.a.toFixed(0)} km (alt ${altKm.toFixed(0)} km)<br>` +
    `<span style="color:#22c55e">&#9679;</span> Lon ${(orb.lon*DEG).toFixed(2)}&deg;E &bull; GMST ${(st.gmstLive*DEG).toFixed(1)}&deg;<br>` +
    `<span style="color:#facc15">&#10140;</span> Sun ${st.sun ? `RA ${sunRa.toFixed(1)}&deg;, Dec ${sunDec.toFixed(1)}&deg;` : 'N/A'}<br>` +
    `<span style="color:#c084fc">&#10140;</span> ST-A &nbsp; <span style="color:#f87171">&#10140;</span> ST-B &nbsp; <span style="color:#38bdf8">&middot;&middot;</span> Nadir`;
}

function drawBodyPanel(st) {
  const { ctx, w, h } = fitCanvas(document.getElementById("cvBody"));
  ctx.fillStyle = "#0b101b";
  ctx.fillRect(0, 0, w, h);

  const cx = w * 0.52, cy = h * 0.54;
  const sc = Math.min(w, h) * 0.34;
  const P = (v) => project3D(v, state.camBody, cx, cy, sc);

  ctx.strokeStyle = "#162033"; ctx.lineWidth = 0.9;
  for (let g = -1.0; g <= 1.01; g += 0.5) {
    const a = P([g, -1, -0.85]), b = P([g, 1, -0.85]);
    const c = P([-1, g, -0.85]), d = P([1, g, -0.85]);
    ctx.beginPath(); ctx.moveTo(a[0],a[1]); ctx.lineTo(b[0],b[1]); ctx.moveTo(c[0],c[1]); ctx.lineTo(d[0],d[1]); ctx.stroke();
  }

  const p0 = P([0, 0, 0]);
  const R_stA_b = matTMul(st.R_body, st.R_stA);
  const R_stB_b = matTMul(st.R_body, st.R_stB);
  const cz = Math.sqrt(1 - 2*FOV_DC*FOV_DC);
  const drawCone = (Rcam, colFill, colLine) => {
    const L = 1.05;
    const corners = [
      [-FOV_DC,-FOV_DC,cz], [FOV_DC,-FOV_DC,cz], [FOV_DC,FOV_DC,cz], [-FOV_DC,FOV_DC,cz]
    ].map(c => { const vb = matVec(Rcam, c); return P([vb[0]*L, vb[1]*L, vb[2]*L]); });
    const bore = matVec(Rcam, [0, 0, 1]);
    const pBore = P([bore[0]*L, bore[1]*L, bore[2]*L]);

    ctx.fillStyle = colFill;
    for (let i = 0; i < 4; i++) {
      const c1 = corners[i], c2 = corners[(i+1)%4];
      ctx.beginPath(); ctx.moveTo(p0[0], p0[1]); ctx.lineTo(c1[0], c1[1]); ctx.lineTo(c2[0], c2[1]); ctx.closePath(); ctx.fill();
    }
    ctx.strokeStyle = colLine; ctx.lineWidth = 1.1; ctx.globalAlpha = 0.65;
    for (const c of corners) { ctx.beginPath(); ctx.moveTo(p0[0], p0[1]); ctx.lineTo(c[0], c[1]); ctx.stroke(); }
    ctx.globalAlpha = 1; ctx.lineWidth = 1.6;
    ctx.beginPath(); ctx.moveTo(corners[0][0], corners[0][1]);
    for (let i = 1; i <= 4; i++) ctx.lineTo(corners[i%4][0], corners[i%4][1]);
    ctx.stroke();
    drawArrow2D(ctx, p0[0], p0[1], pBore[0], pBore[1], colLine, 1.8, 7);
  };
  drawCone(R_stA_b, "rgba(192,132,252,0.12)", "#c084fc");
  drawCone(R_stB_b, "rgba(248,113,113,0.12)", "#f87171");

  for (const s of st.stars) {
    const ps = P([s.vBody[0]*1.05, s.vBody[1]*1.05, s.vBody[2]*1.05]);
    ctx.fillStyle = s.head === 0 ? "#f5d0fe" : "#fef08a";
    ctx.beginPath(); ctx.arc(ps[0], ps[1], 2.7, 0, Math.PI*2); ctx.fill();
  }

  const bx = 0.14, by = 0.14, bz = 0.18;
  const verts = [
    [-bx,-by,-bz],[bx,-by,-bz],[bx,by,-bz],[-bx,by,-bz],
    [-bx,-by,bz],[bx,-by,bz],[bx,by,bz],[-bx,by,bz]
  ].map(P);
  const faces = [
    [0,1,2,3],[4,5,6,7],[0,1,5,4],[2,3,7,6],[1,2,6,5],[4,7,3,0]
  ].map(f => ({ f, z: (verts[f[0]][2]+verts[f[1]][2]+verts[f[2]][2]+verts[f[3]][2])/4 }))
   .sort((a,b) => a.z - b.z);
  for (const { f } of faces) {
    ctx.fillStyle = (st.burnLive && st.burnLive.st === 0x0077) ? "rgba(234,88,12,0.72)" : "rgba(100,116,139,0.78)";
    ctx.strokeStyle = "#e2e8f0"; ctx.lineWidth = 0.9;
    ctx.beginPath(); ctx.moveTo(verts[f[0]][0], verts[f[0]][1]);
    for (let i = 1; i < 4; i++) ctx.lineTo(verts[f[i]][0], verts[f[i]][1]);
    ctx.closePath(); ctx.fill(); ctx.stroke();
  }

  const axes = [
    [[1.02,0,0], "#fb7185", "+X East"],
    [[0,1.02,0], "#4ade80", "+Y South"],
    [[0,0,1.06], "#38bdf8", "+Z Nadir"],
  ];
  ctx.font = "bold 11px Segoe UI";
  for (const [v, col, lbl] of axes) {
    const pt = P(v);
    drawArrow2D(ctx, p0[0], p0[1], pt[0], pt[1], col, 2.2, 8);
    ctx.fillStyle = col;
    ctx.fillText(lbl, pt[0] + 5, pt[1] + 3);
  }

  if (st.earthBody) {
    const pEarth = P([st.earthBody[0]*1.06, st.earthBody[1]*1.06, st.earthBody[2]*1.06]);
    ctx.fillStyle = "#38bdf8"; ctx.strokeStyle = "#fff"; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(pEarth[0], pEarth[1], 5, 0, Math.PI*2); ctx.fill(); ctx.stroke();
  }

  if (st.sunBody) {
    const pSun = P([st.sunBody[0]*1.14, st.sunBody[1]*1.14, st.sunBody[2]*1.14]);
    drawArrow2D(ctx, p0[0], p0[1], pSun[0], pSun[1], "#facc15", 2.8, 9);
    ctx.fillStyle = "#facc15"; ctx.fillText("Sun", pSun[0] + 6, pSun[1] + 3);
  }

  const azCalc = isFinite(st.sunAzCalc) ? (st.sunAzCalc * DEG).toFixed(1) + "\u00b0" : "N/A";
  const az406 = st.m15 ? (st.m15.a406 * DEG).toFixed(1) + "\u00b0" : "N/A";
  document.getElementById("subBody").textContent = `Sun Az ${azCalc} (MF15=${az406})`;
  document.getElementById("legBody").innerHTML =
    `<span style="color:#38bdf8">&#9679;</span> Earth Center (MF 2)<br>` +
    `<span style="color:#facc15">&#10140;</span> Sun (Az ${azCalc})<br>` +
    `<span style="color:#c084fc">&#9633;</span> ST-A (${(2*FOV_DEG).toFixed(1)}&deg;) &nbsp; <span style="color:#f87171">&#9633;</span> ST-B`;
}

function drawStarTrackers(st) {
  const [raA, decA] = vecRaDec([st.R_stA[0][2], st.R_stA[1][2], st.R_stA[2][2]]);
  const [raB, decB] = vecRaDec([st.R_stB[0][2], st.R_stB[1][2], st.R_stB[2][2]]);
  document.getElementById("hdrStA").textContent = `RA ${raA.toFixed(1)}\u00b0 Dec ${decA.toFixed(1)}\u00b0`;
  document.getElementById("hdrStB").textContent = `RA ${raB.toFixed(1)}\u00b0 Dec ${decB.toFixed(1)}\u00b0`;

  if (state.stMode === "table") {
    const tbody = document.getElementById("stTableBody");
    tbody.innerHTML = st.stars.map(s =>
      `<tr><td>S${s.slot}</td><td style="color:${s.head===0?'var(--sta)':'var(--stb)'}">${s.head===0?'A':'B'}</td>` +
      `<td>${s.u16}</td><td>${s.sx>=0?'+':''}${s.sx.toFixed(4)}</td><td>${s.sy>=0?'+':''}${s.sy.toFixed(4)}</td>` +
      `<td>${fmtHMS(s.ra)}</td><td>${fmtDMS(s.dec)}</td></tr>`
    ).join("");
    return;
  }

  state.starScreenPts = [];
  const kfs = DATA.keyframes;
  const trailLen = 14;

  for (const [headId, cvId, accent] of [[0, "cvStA", "#c084fc"], [1, "cvStB", "#f87171"]]) {
    const cv = document.getElementById(cvId);
    const { ctx, w, h } = fitCanvas(cv);
    const rect = cv.getBoundingClientRect();
    ctx.fillStyle = "#06090f";
    ctx.fillRect(0, 0, w, h);

    const pad = 18;
    const side = Math.max(20, Math.min(w, h) - pad * 2);
    const cx = w / 2, cy = h / 2;
    const limDeg = 12.2;
    const toPx = (dx, dy) => [cx + (dx / limDeg) * (side / 2), cy - (dy / limDeg) * (side / 2)];

    ctx.strokeStyle = "#162033"; ctx.lineWidth = 0.8;
    for (const d of [-10, -5, 0, 5, 10]) {
      const [gx] = toPx(d, 0), [, gy] = toPx(0, d);
      ctx.beginPath(); ctx.moveTo(gx, cy - side/2); ctx.lineTo(gx, cy + side/2); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(cx - side/2, gy); ctx.lineTo(cx + side/2, gy); ctx.stroke();
    }
    const [fx0, fy0] = toPx(-FOV_DEG, FOV_DEG), [fx1, fy1] = toPx(FOV_DEG, -FOV_DEG);
    ctx.strokeStyle = accent; ctx.setLineDash([4, 4]); ctx.lineWidth = 1.3;
    ctx.strokeRect(fx0, fy0, fx1 - fx0, fy1 - fy0);
    ctx.setLineDash([]);

    ctx.strokeStyle = accent; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(cx - 5, cy); ctx.lineTo(cx + 5, cy); ctx.moveTo(cx, cy - 5); ctx.lineTo(cx, cy + 5); ctx.stroke();

    const headStars = st.stars.filter(s => s.head === headId);
    for (const s of headStars) {
      const pts = [];
      let prevSx = s.sx, prevSy = s.sy;
      pts.push([Math.asin(clamp(s.sx,-1,1))*DEG, Math.asin(clamp(s.sy,-1,1))*DEG]);
      for (let back = 0; back < trailLen; back++) {
        const ki = st.idx - back;
        if (ki < 0) break;
        if (back > 0 && hasGapBetween(kfs[ki].t, kfs[ki + 1].t)) break;
        const rec = kfs[ki].st.find(r => r[0] === s.slot && r[1] === headId);
        if (!rec) break;
        if (Math.hypot(rec[3] - prevSx, rec[4] - prevSy) > 0.015) break;
        pts.push([Math.asin(clamp(rec[3],-1,1))*DEG, Math.asin(clamp(rec[4],-1,1))*DEG]);
        prevSx = rec[3]; prevSy = rec[4];
      }
      if (pts.length > 1) {
        ctx.strokeStyle = headId === 0 ? "rgba(192,132,252,0.5)" : "rgba(248,113,113,0.5)";
        ctx.lineWidth = 1.5;
        ctx.beginPath();
        const pStart = toPx(pts[0][0], pts[0][1]);
        ctx.moveTo(pStart[0], pStart[1]);
        for (let j = 1; j < pts.length; j++) {
          const pj = toPx(pts[j][0], pts[j][1]);
          ctx.lineTo(pj[0], pj[1]);
        }
        ctx.stroke();
      }
    }

    ctx.font = "10px Consolas";
    for (const s of headStars) {
      const dx = Math.asin(clamp(s.sx,-1,1))*DEG, dy = Math.asin(clamp(s.sy,-1,1))*DEG;
      const [px, py] = toPx(dx, dy);
      const rGlow = clamp(5.2 - (s.u16 - 120) / 140, 2.5, 5.2);
      ctx.fillStyle = "#ffffff";
      ctx.strokeStyle = accent; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.arc(px, py, rGlow, 0, Math.PI*2); ctx.fill(); ctx.stroke();

      ctx.fillStyle = "#cbd5e1";
      const lbl = `S${s.slot}:${s.u16}`;
      const lx = (px > cx + side*0.26) ? px - 44 : px + 6;
      const ly = (py < cy - side*0.35) ? py + 12 : py - 4;
      ctx.fillText(lbl, lx, ly);

      state.starScreenPts.push({
        gx: rect.left + px, gy: rect.top + py,
        head: headId === 0 ? "Head A" : "Head B",
        slot: s.slot, u16: s.u16, ra: s.ra, dec: s.dec, dx, dy
      });
    }

    ctx.fillStyle = st.inGap ? "#fbbf24" : "#64748b"; ctx.font = "9.5px Consolas";
    ctx.fillText(st.inGap ? `GAP (held prior locks)` : `${headStars.length} locks \u2022 \u00b1${FOV_DEG.toFixed(1)}\u00b0`, 6, h - 5);
  }
}

function drawBurnShade(ctx, toX, padT, ph, dur) {
  const bss = DATA.burn_states || [];
  if (bss.length === 0) return;
  for (let i = 0; i < bss.length; i++) {
    const st = bss[i].st;
    if (st === 0) continue;
    const t0 = bss[i].t;
    const t1 = (i + 1 < bss.length) ? bss[i + 1].t : dur;
    ctx.fillStyle = (st === 0x0077) ? "rgba(251, 146, 60, 0.16)" : "rgba(250, 204, 21, 0.11)";
    ctx.fillRect(toX(t0), padT, Math.max(1.5, toX(t1) - toX(t0)), ph);
  }
}

function drawGapShade(ctx, toX, padT, ph) {
  for (const g of (DATA.gaps || [])) {
    ctx.fillStyle = (g[3] === "stitch") ? "rgba(56, 189, 248, 0.18)" : "rgba(245, 158, 11, 0.20)";
    ctx.fillRect(toX(g[0]), padT, Math.max(2, toX(g[1]) - toX(g[0])), ph);
  }
}

function drawChartPanel(st) {
  const cv = document.getElementById("cvChart");
  const { ctx, w, h } = fitCanvas(cv);
  ctx.fillStyle = "#0a101b";
  ctx.fillRect(0, 0, w, h);

  const kfs = DATA.keyframes;
  const dur = Math.max(1, DATA.duration_s);
  const padL = 52, padR = 52, padT = 22, padB = 24;
  const pw = Math.max(20, w - padL - padR), ph = Math.max(20, h - padT - padB);
  const toX = (t) => padL + clamp(t / dur, 0, 1) * pw;
  state.lastChartMeta = { padL, padR, padT, pw, ph, dur, mode: state.chartMode };

  // 1. Dual-axis MF 2 Orbit (a & |i|) mode
  if (state.chartMode === "orb") {
    const orbs = DATA.orb_series || [];
    if (orbs.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No MF 2 orbit records available in this capture.", 18, h / 2);
      return;
    }
    const pts = orbs.map(o => [o[0], o[1], Math.hypot(o[4], o[5]) * DEG]);
    const as = pts.map(p => p[1]), incs = pts.map(p => p[2]);
    const aMinRaw = Math.min(...as), aMaxRaw = Math.max(...as);
    const aSpan = Math.max(0.02, aMaxRaw - aMinRaw);
    const aMin = aMinRaw - aSpan * 0.25, aMax = aMaxRaw + aSpan * 0.25;
    const iMinRaw = Math.min(...incs), iMaxRaw = Math.max(...incs);
    const iSpan = Math.max(0.0005, iMaxRaw - iMinRaw);
    const iMin = iMinRaw - iSpan * 0.2, iMax = iMaxRaw + iSpan * 0.2;
    const toYa = (v) => padT + ph - ((v - aMin) / Math.max(1e-9, aMax - aMin)) * ph;
    const toYi = (v) => padT + ph - ((v - iMin) / Math.max(1e-9, iMax - iMin)) * ph;

    drawBurnShade(ctx, toX, padT, ph, dur);
    drawGapShade(ctx, toX, padT, ph);
    ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1; ctx.font = "10px Consolas";
    for (let i = 0; i <= 4; i++) {
      const y = padT + (i / 4) * ph;
      ctx.beginPath(); ctx.moveTo(padL, y); ctx.lineTo(w - padR, y); ctx.stroke();
      const va = aMax - (i / 4) * (aMax - aMin);
      const vi = iMax - (i / 4) * (iMax - iMin);
      ctx.fillStyle = "#fb923c"; ctx.fillText(va.toFixed(2), 2, y + 3);
      ctx.fillStyle = "#38bdf8"; ctx.fillText(vi.toFixed(4) + "\u00b0", w - padR + 3, y + 3);
    }
    for (let i = 0; i <= 4; i++) {
      const t = (i / 4) * dur; const x = toX(t);
      ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
      ctx.fillStyle = "#64748b"; ctx.fillText(fmtClock(t), x - 22, h - 7);
    }
    ctx.strokeStyle = "#fb923c"; ctx.lineWidth = 1.9; ctx.beginPath();
    pts.forEach((p, i) => {
      const x = toX(p[0]), y = toYa(p[1]);
      if (i === 0 || hasGapBetween(pts[i - 1][0], p[0])) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();
    ctx.strokeStyle = "#38bdf8"; ctx.lineWidth = 1.7; ctx.beginPath();
    pts.forEach((p, i) => {
      const x = toX(p[0]), y = toYi(p[2]);
      if (i === 0 || hasGapBetween(pts[i - 1][0], p[0])) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();

    const pxCur = toX(st.t);
    ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(pxCur, padT); ctx.lineTo(pxCur, padT + ph); ctx.stroke();

    const daM = (pts[pts.length - 1][1] - pts[0][1]) * 1000;
    const diDeg = pts[pts.length - 1][2] - pts[0][2];
    ctx.fillStyle = "#fb923c"; ctx.fillRect(padL, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(`MF2 @146 a km (\u0394${daM>=0?'+':''}${daM.toFixed(1)}m)`, padL + 14, 12);
    ctx.fillStyle = "#38bdf8"; ctx.fillRect(padL + 190, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(`|i| deg (\u0394${diDeg>=0?'+':''}${diDeg.toFixed(4)}\u00b0)`, padL + 204, 12);
    return;
  }

  // 2. 2 Hz Raw Burn Block (@460..487) mode
  if (state.chartMode === "burn") {
    const pts = DATA.burn460 || [];
    if (pts.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No @460..487 records available.", 18, h / 2);
      return;
    }
    const maxVal = Math.max(100, ...pts.map(p => Math.max(p[1], p[2], p[3], p[4])));
    const yMax = Math.ceil((maxVal * 1.08) / 200) * 200;
    const toY = (v) => padT + ph - (clamp(v, 0, yMax) / yMax) * ph;

    drawBurnShade(ctx, toX, padT, ph, dur);
    drawGapShade(ctx, toX, padT, ph);
    ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1; ctx.font = "10px Consolas";
    for (let i = 0; i <= 4; i++) {
      const y = padT + (i / 4) * ph;
      ctx.beginPath(); ctx.moveTo(padL, y); ctx.lineTo(w - padR, y); ctx.stroke();
      ctx.fillStyle = "#64748b";
      ctx.fillText(Math.round(yMax * (1 - i / 4)).toString(), 6, y + 3);
    }
    for (let i = 0; i <= 4; i++) {
      const t = (i / 4) * dur; const x = toX(t);
      ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
      ctx.fillStyle = "#64748b"; ctx.fillText(fmtClock(t), x - 22, h - 7);
    }

    const bSeries = [
      [1, "#38bdf8", "u16@462"],
      [2, "#fb923c", "u16@464"],
      [3, "#c084fc", "u16@466"],
      [4, "#4ade80", "u16@472"],
    ];
    for (const [ci, col] of bSeries) {
      ctx.strokeStyle = col; ctx.lineWidth = 1.6;
      ctx.beginPath();
      pts.forEach((p, i) => {
        const x = toX(p[0]), y = toY(p[ci]);
        if (i === 0 || hasGapBetween(pts[i - 1][0], p[0])) ctx.moveTo(x, y); else ctx.lineTo(x, y);
      });
      ctx.stroke();
    }

    ctx.font = "9.5px Consolas";
    let lastLblX = -100;
    for (const bs of (DATA.burn_states || [])) {
      if (bs.st === 0x0077 || (bs.st === 0 && bs.t > 0)) {
        const x = toX(bs.t);
        ctx.strokeStyle = bs.st === 0x0077 ? "#fb923c" : "#facc15";
        ctx.setLineDash([2, 2]); ctx.lineWidth = 1.1;
        ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
        ctx.setLineDash([]);
        if (x - lastLblX > 36) {
          ctx.fillStyle = bs.st === 0x0077 ? "#fb923c" : "#facc15";
          ctx.fillText(hex4(bs.st), clamp(x + 2, padL, w - padR - 38), padT + 11);
          lastLblX = x;
        }
      }
    }

    const pxCur = toX(st.t);
    ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(pxCur, padT); ctx.lineTo(pxCur, padT + ph); ctx.stroke();

    let lx = padL;
    ctx.font = "10px Consolas";
    for (const [, col, lbl] of bSeries) {
      ctx.fillStyle = col; ctx.fillRect(lx, 7, 10, 3);
      ctx.fillStyle = "#cbd5e1"; ctx.fillText(lbl, lx + 13, 12);
      lx += ctx.measureText(lbl).width + 22;
    }
    const hasAct = (DATA.burn_states || []).some(b => b.st !== 0);
    if (!hasAct) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "11px Consolas";
      ctx.fillText("Bytes 460..487 identically zero throughout capture (no active burn).", padL + 10, padT + ph/2);
    }
    return;
  }

  // 3. Dual-axis 0.25 Hz raw MIL-STD-1750A @92 & @96 mode
  if (state.chartMode === "f92") {
    const pts = DATA.f92 || [];
    if (pts.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No MF%4==0 @92/@96 1750A records available.", 18, h / 2);
      return;
    }
    const v1s = pts.map(p => p[1]), v2s = pts.map(p => p[2]);
    const min1 = Math.min(...v1s), max1 = Math.max(...v1s);
    const min2 = Math.min(...v2s), max2 = Math.max(...v2s);
    const sp1 = max1 - min1, sp2 = max2 - min2;
    const pad1 = Math.max(0.01, sp1 * 0.15), pad2 = Math.max(0.002, sp2 * 0.25);
    const lo1 = min1 - pad1, hi1 = max1 + pad1;
    const lo2 = min2 - pad2, hi2 = max2 + pad2;
    const toY1 = (v) => padT + ph - ((v - lo1) / Math.max(1e-9, hi1 - lo1)) * ph;
    const toY2 = (v) => padT + ph - ((v - lo2) / Math.max(1e-9, hi2 - lo2)) * ph;

    drawGapShade(ctx, toX, padT, ph);
    ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1; ctx.font = "10px Consolas";
    for (let i = 0; i <= 4; i++) {
      const y = padT + (i / 4) * ph;
      ctx.beginPath(); ctx.moveTo(padL, y); ctx.lineTo(w - padR, y); ctx.stroke();
      const val1 = hi1 - (i / 4) * (hi1 - lo1);
      const val2 = hi2 - (i / 4) * (hi2 - lo2);
      ctx.fillStyle = "#facc15"; ctx.fillText(val1.toFixed(3), 4, y + 3);
      ctx.fillStyle = "#c084fc"; ctx.fillText(val2.toFixed(4), w - padR + 3, y + 3);
    }
    for (let i = 0; i <= 4; i++) {
      const t = (i / 4) * dur; const x = toX(t);
      ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
      ctx.fillStyle = "#64748b"; ctx.fillText(fmtClock(t), x - 22, h - 7);
    }
    ctx.strokeStyle = "#facc15"; ctx.lineWidth = 1.8; ctx.beginPath();
    pts.forEach((p, i) => {
      const x = toX(p[0]), y = toY1(p[1]);
      if (i === 0 || hasGapBetween(pts[i - 1][0], p[0])) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();
    ctx.strokeStyle = "#c084fc"; ctx.lineWidth = 1.6; ctx.beginPath();
    pts.forEach((p, i) => {
      const x = toX(p[0]), y = toY2(p[2]);
      if (i === 0 || hasGapBetween(pts[i - 1][0], p[0])) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.stroke();

    const pxCur = toX(st.t);
    ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(pxCur, padT); ctx.lineTo(pxCur, padT + ph); ctx.stroke();

    const c1Tag = sp1 < 1e-6 ? " (const)" : "";
    const c2Tag = sp2 < 1e-6 ? " (const)" : "";
    ctx.fillStyle = "#facc15"; ctx.fillRect(padL, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(`1750A @92 raw${c1Tag} (left)`, padL + 14, 12);
    ctx.fillStyle = "#c084fc"; ctx.fillRect(padL + 185, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(`1750A @96 raw${c2Tag} (right)`, padL + 199, 12);
    return;
  }

  // 4. Hardened Dual-axis RF/Doppler mode
  if (state.chartMode === "rf") {
    if (!DATA.rf || !DATA.rf.pts || DATA.rf.pts.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No companion .level.csv loaded. Click '+.csv' or drop one here.", 18, h / 2);
      return;
    }
    const pts = DATA.rf.pts.filter(p => p[0] >= 0 && p[0] <= dur + 0.5);
    if (pts.length === 0) return;
    const lockedPts = pts.filter(p => p[4] === 1);
    const cn0Ref = (lockedPts.length > 0 ? lockedPts : pts).map(p => p[2]);
    const offs = (lockedPts.length > 0 ? lockedPts : pts).map(p => p[1]);
    const cMin = Math.floor((Math.min(...cn0Ref) - 0.8) * 2) / 2;
    const cMax = Math.ceil((Math.max(...cn0Ref) + 0.8) * 2) / 2;
    const oMin = Math.min(...offs) - 20, oMax = Math.max(...offs) + 20;
    const toYc = (v) => padT + ph - ((clamp(v, cMin, cMax) - cMin) / Math.max(0.1, cMax - cMin)) * ph;
    const toYo = (v) => padT + ph - ((clamp(v, oMin, oMax) - oMin) / Math.max(1, oMax - oMin)) * ph;

    for (const [u0, u1] of (DATA.rf.unlock_spans || [])) {
      if (u0 <= dur) {
        const x0 = toX(u0), x1 = toX(Math.min(u1, dur));
        ctx.fillStyle = "rgba(239, 68, 68, 0.25)";
        ctx.fillRect(x0, padT, Math.max(2, x1 - x0), ph);
      }
    }

    ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1; ctx.font = "10px Consolas";
    for (let i = 0; i <= 4; i++) {
      const y = padT + (i / 4) * ph;
      ctx.beginPath(); ctx.moveTo(padL, y); ctx.lineTo(w - padR, y); ctx.stroke();
      const vc = cMax - (i / 4) * (cMax - cMin);
      const vo = oMax - (i / 4) * (oMax - oMin);
      ctx.fillStyle = "#4ade80"; ctx.fillText(vc.toFixed(1) + "dB", 4, y + 3);
      ctx.fillStyle = "#38bdf8"; ctx.fillText((vo / 1000).toFixed(2) + "k", w - padR + 4, y + 3);
    }
    for (let i = 0; i <= 4; i++) {
      const t = (i / 4) * dur; const x = toX(t);
      ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
      ctx.fillStyle = "#64748b"; ctx.fillText(fmtClock(t), x - 22, h - 7);
    }

    ctx.save();
    ctx.beginPath(); ctx.rect(padL, padT, pw, ph); ctx.clip();
    ctx.strokeStyle = "#4ade80"; ctx.lineWidth = 1.5; ctx.beginPath();
    pts.forEach((p, i) => { const x = toX(p[0]), y = toYc(p[2]); if (i===0) ctx.moveTo(x,y); else ctx.lineTo(x,y); });
    ctx.stroke();
    ctx.strokeStyle = "#38bdf8"; ctx.lineWidth = 1.8; ctx.beginPath();
    pts.forEach((p, i) => { const x = toX(p[0]), y = toYo(p[1]); if (i===0) ctx.moveTo(x,y); else ctx.lineTo(x,y); });
    ctx.stroke();
    ctx.restore();

    const pxCur = toX(st.t);
    ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(pxCur, padT); ctx.lineTo(pxCur, padT + ph); ctx.stroke();

    ctx.fillStyle = "#4ade80"; ctx.fillRect(padL, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText("C/N0 dB-Hz (locked scale)", padL + 14, 12);
    ctx.fillStyle = "#38bdf8"; ctx.fillRect(padL + 178, 7, 10, 3);
    const clipNote = (DATA.rf.clipped_tail_s > 0) ? ` [clipped +${DATA.rf.clipped_tail_s}s LOS]` : "";
    const ancNote = DATA.rf.anchored_csv ? " [CSV-sync]" : "";
    ctx.fillStyle = "#cbd5e1"; ctx.fillText("Offset kHz" + ancNote + clipNote, padL + 192, 12);
    return;
  }

  // 5. Shared single-axis modes: quat, att, rate, m104, sun, inc
  let yMin = -1, yMax = 1, series = [], yFmt = (v) => v.toFixed(2);
  if (state.chartMode === "quat") {
    yMin = -0.82; yMax = 0.82;
    const cols = ["#38bdf8", "#f87171", "#4ade80", "#c084fc"];
    const lbls = ["qw", "qx", "qy", "qz"];
    const kStep = Math.max(1, Math.floor(kfs.length / 900));
    const kfSub = [];
    for (let i = 0; i < kfs.length; i += kStep) kfSub.push(kfs[i]);
    if (kfSub[kfSub.length - 1] !== kfs[kfs.length - 1]) kfSub.push(kfs[kfs.length - 1]);
    for (let c = 0; c < 4; c++) {
      series.push({ name: lbls[c], col: cols[c], lw: 1.7, dash: [], pts: kfSub.map(k => [k.t, k.q1[c]]) });
      if (DATA.q1750 && DATA.q1750.length > 0)
        series.push({ name: null, col: "#e2e8f0", lw: 0.9, dash: [2, 2], pts: DATA.q1750.map(r => [r[0], r[c+1]]) });
    }
  } else if (state.chartMode === "att") {
    const pts = DATA.att_err || [];
    if (pts.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No MF%4==0 @80/@84/@88 records available.", 18, h / 2);
      return;
    }
    let absMax = 2.0;
    for (const p of pts) absMax = Math.max(absMax, Math.abs(p[1]), Math.abs(p[2]), Math.abs(p[3]));
    const lim = Math.ceil(absMax * 1.12);
    yMin = -lim; yMax = lim;
    yFmt = (v) => (v >= 0 ? "+" : "") + v.toFixed(1) + '"';
    series = [
      { name: "Roll X @80 (\")", col: "#fb7185", lw: 1.5, dash: [], pts: pts.map(p => [p[0], p[1]]) },
      { name: "Pitch Y @84 (\")", col: "#4ade80", lw: 1.3, dash: [], pts: pts.map(p => [p[0], p[2]]) },
      { name: "Yaw Z @88 (\")", col: "#38bdf8", lw: 1.4, dash: [], pts: pts.map(p => [p[0], p[3]]) },
    ];
  } else if (state.chartMode === "rate") {
    const m15 = DATA.m15_series || [];
    const om13 = DATA.om13_series || [];
    if (m15.length === 0 && om13.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No MF 15 @346/@398 or MF 13 @332 rate records available.", 18, h / 2);
      return;
    }
    const s346 = m15.map(r => [r[0], r[4] * 1e5]);
    const s398 = m15.map(r => [r[0], r[5] * 1e5]);
    const s332 = om13.map(r => [r[0], r[1] * 1e5]);
    let mn = Infinity, mx = -Infinity;
    for (const arr of [s346, s398, s332]) for (const p of arr) { if (p[1] < mn) mn = p[1]; if (p[1] > mx) mx = p[1]; }
    const padY = Math.max(0.5, (mx - mn) * 0.1);
    yMin = mn - padY; yMax = mx + padY;
    yFmt = (v) => (v >= 0 ? "+" : "") + v.toFixed(1) + "e-5";
    series = [
      { name: "MF15 @346 (r/s)", col: "#fb7185", lw: 1.6, dash: [], pts: s346 },
      { name: "MF15 @398 (r/s)", col: "#4ade80", lw: 1.6, dash: [], pts: s398 },
      { name: "MF13 @332 (r/s)", col: "#38bdf8", lw: 1.3, dash: [3, 2], pts: s332 },
    ];
  } else if (state.chartMode === "m104") {
    const pts = DATA.m104 || [];
    if (pts.length === 0) {
      ctx.fillStyle = "#94a3b8"; ctx.font = "12px Consolas";
      ctx.fillText("No MF%4==1 @104/@108/@112 records available.", 18, h / 2);
      return;
    }
    let mn = Infinity, mx = -Infinity;
    for (const p of pts) {
      mn = Math.min(mn, p[1], p[2], p[3]);
      mx = Math.max(mx, p[1], p[2], p[3]);
    }
    const padY = Math.max(0.1, (mx - mn) * 0.12);
    yMin = mn - padY; yMax = mx + padY;
    yFmt = (v) => v.toFixed(2);
    series = [
      { name: "MF1 @104 raw", col: "#fb923c", lw: 1.7, dash: [], pts: pts.map(p => [p[0], p[1]]) },
      { name: "MF1 @108 raw", col: "#4ade80", lw: 1.5, dash: [], pts: pts.map(p => [p[0], p[2]]) },
      { name: "MF1 @112 raw", col: "#38bdf8", lw: 1.6, dash: [], pts: pts.map(p => [p[0], p[3]]) },
    ];
  } else if (state.chartMode === "sun") {
    const m15 = DATA.m15_series || [];
    const raw406 = m15.map(r => [r[0], mod360(r[3] * DEG)]);
    const raw382 = m15.map(r => [r[0], mod360(r[1] * DEG)]);
    const raw390 = m15.map(r => [r[0], mod360(r[2] * DEG)]);
    const kStep = Math.max(1, Math.floor(kfs.length / 700));
    const rawCalc = [];
    for (let i = 0; i < kfs.length; i += kStep) {
      const k = kfs[i], sunV = evalSunAt(k.t);
      if (sunV) {
        const sb = matTVec(qToR(k.q1), sunV);
        rawCalc.push([k.t, mod360(Math.atan2(sb[0], sb[2]) * DEG)]);
      }
    }
    const allRaw = [...raw406, ...raw382, ...raw390, ...rawCalc].map(p => p[1]);
    if (!allRaw.length) return;
    const crossesZero = (Math.max(...allRaw) - Math.min(...allRaw)) > 180;
    const mapAng = (a) => crossesZero ? (a > 180 ? a - 360 : a) : a;
    const s406 = raw406.map(p => [p[0], mapAng(p[1])]);
    const s382 = raw382.map(p => [p[0], mapAng(p[1])]);
    const s390 = raw390.map(p => [p[0], mapAng(p[1])]);
    const sCalc = rawCalc.map(p => [p[0], mapAng(p[1])]);
    const allY = [...s406, ...s382, ...s390, ...sCalc].map(p => p[1]);
    yMin = Math.min(...allY) - 2; yMax = Math.max(...allY) + 2;
    yFmt = (v) => mod360(v).toFixed(0) + "\u00b0";
    series = [
      { name: "MF15 @406", col: "#4ade80", lw: 1.8, dash: [], pts: s406 },
      { name: "MF15 @382", col: "#38bdf8", lw: 1.4, dash: [], pts: s382 },
      { name: "MF15 @390", col: "#fb923c", lw: 1.5, dash: [], pts: s390 },
      { name: "MF0+Q1 calc", col: "#facc15", lw: 1.3, dash: [4, 3], pts: sCalc },
    ];
  } else {
    const kStep = Math.max(1, Math.floor(kfs.length / 800));
    const sQ1 = [];
    for (let i = 0; i < kfs.length; i += kStep) sQ1.push([kfs[i].t, Math.asin(clamp(qToR(kfs[i].q1)[2][2], -1, 1)) * DEG]);
    if (kfs.length > 0 && sQ1[sQ1.length - 1][0] !== kfs[kfs.length - 1].t)
      sQ1.push([kfs[kfs.length - 1].t, Math.asin(clamp(qToR(kfs[kfs.length - 1].q1)[2][2], -1, 1)) * DEG]);
    const orbs = DATA.orb_series || [];
    const sOrb = orbs.map(o => {
      const ra = mod2pi(o[6] + o[7]);
      const nz = -(o[4] * Math.sin(ra) - o[5] * Math.cos(ra));
      return [o[0], Math.asin(clamp(nz, -1, 1)) * DEG];
    });
    const allY = [...sQ1, ...sOrb].map(p => p[1]);
    const padY = Math.max(0.015, (Math.max(...allY) - Math.min(...allY)) * 0.15);
    yMin = Math.min(...allY) - padY; yMax = Math.max(...allY) + padY;
    yFmt = (v) => v.toFixed(3) + "\u00b0";
    series = [
      { name: "Q1 Nadir Dec", col: "#38bdf8", lw: 2.0, dash: [], pts: sQ1 },
      { name: "MF2 Orbit Pred", col: "#facc15", lw: 1.5, dash: [4, 3], pts: sOrb },
    ];
  }

  const toY = (v) => padT + ph - ((v - yMin) / Math.max(1e-9, yMax - yMin)) * ph;

  if (state.chartMode === "att" || state.chartMode === "m104" || state.chartMode === "rate") {
    drawBurnShade(ctx, toX, padT, ph, dur);
  }
  drawGapShade(ctx, toX, padT, ph);

  ctx.strokeStyle = "#1a2538"; ctx.lineWidth = 1;
  ctx.fillStyle = "#64748b"; ctx.font = "10px Consolas";
  for (let i = 0; i <= 4; i++) {
    const v = yMin + (i / 4) * (yMax - yMin);
    const y = toY(v);
    ctx.beginPath(); ctx.moveTo(padL, y); ctx.lineTo(w - padR, y); ctx.stroke();
    ctx.fillText(yFmt(v), 4, y + 3);
  }
  for (let i = 0; i <= 4; i++) {
    const t = (i / 4) * dur; const x = toX(t);
    ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, padT + ph); ctx.stroke();
    ctx.fillText(fmtClock(t), x - 22, h - 7);
  }

  for (const s of series) {
    ctx.strokeStyle = s.col; ctx.lineWidth = s.lw; ctx.setLineDash(s.dash);
    ctx.beginPath();
    for (let i = 0; i < s.pts.length; i++) {
      const [px, py] = [toX(s.pts[i][0]), toY(s.pts[i][1])];
      const brk = (i === 0)
        || hasGapBetween(s.pts[i - 1][0], s.pts[i][0])
        || (state.chartMode === "sun" && Math.abs(s.pts[i][1] - s.pts[i - 1][1]) > 180);
      if (brk) ctx.moveTo(px, py);
      else ctx.lineTo(px, py);
    }
    ctx.stroke();
  }
  ctx.setLineDash([]);

  const pxCur = toX(st.t);
  ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.4;
  ctx.beginPath(); ctx.moveTo(pxCur, padT); ctx.lineTo(pxCur, padT + ph); ctx.stroke();

  let lx = padL;
  ctx.font = "10px Consolas";
  for (const s of series) {
    if (!s.name) continue;
    ctx.fillStyle = s.col; ctx.fillRect(lx, 7, 10, 3);
    ctx.fillStyle = "#cbd5e1"; ctx.fillText(s.name, lx + 14, 12);
    lx += ctx.measureText(s.name).width + 22;
  }
}

function drawClcwTimeline(st) {
  const { ctx, w, h } = fitCanvas(document.getElementById("cvClcw"));
  ctx.fillStyle = "#080d16";
  ctx.fillRect(0, 0, w, h);

  const dur = Math.max(1, DATA.duration_s);
  const padL = 8, padR = 8, padT = 12, padB = 12;
  const pw = Math.max(20, w - padL - padR);
  const toX = (t) => padL + clamp(t / dur, 0, 1) * pw;

  const segs = [];
  let curRf = 1 - (DATA.first_clcw ? DATA.first_clcw.no_rf : 0);
  let curT = 0;
  for (const ev of (DATA.clcw_events || [])) {
    segs.push([curT, ev.t, curRf]);
    curRf = 1 - ev.no_rf;
    curT = ev.t;
  }
  segs.push([curT, dur, curRf]);

  const yBar = padT + 13;
  for (const [t0, t1, rf] of segs) {
    ctx.fillStyle = rf ? "#166534" : "#dc2626";
    ctx.fillRect(toX(t0), yBar, Math.max(2, toX(t1) - toX(t0)), 12);
  }
  for (const g of (DATA.gaps || [])) {
    ctx.fillStyle = (g[3] === "stitch") ? "#38bdf8" : "#f59e0b";
    ctx.fillRect(toX(g[0]), yBar, Math.max(2, toX(g[1]) - toX(g[0])), 12);
  }
  const bss = DATA.burn_states || [];
  for (let i = 0; i < bss.length; i++) {
    if (bss[i].st === 0) continue;
    const t0 = bss[i].t;
    const t1 = (i + 1 < bss.length) ? bss[i + 1].t : dur;
    ctx.fillStyle = (bss[i].st === 0x0077) ? "#fb923c" : "#facc15";
    ctx.fillRect(toX(t0), yBar + 14, Math.max(2, toX(t1) - toX(t0)), 5);
  }

  for (const ev of (DATA.clcw_events || [])) {
    if (ev.ev.includes("TC_ACCEPTED")) {
      const x = toX(ev.t);
      ctx.strokeStyle = "#4ade80"; ctx.lineWidth = 2.2;
      ctx.beginPath(); ctx.moveTo(x, padT); ctx.lineTo(x, h - padB); ctx.stroke();
      ctx.fillStyle = "#4ade80"; ctx.font = "bold 9.5px Consolas";
      ctx.fillText(`TC N(R)=${ev.nr}`, Math.min(w - 72, x + 4), padT + 8);
    }
  }
  const px = toX(st.t);
  ctx.strokeStyle = "#fff"; ctx.lineWidth = 1.5;
  ctx.beginPath(); ctx.moveTo(px, 2); ctx.lineTo(px, h - 2); ctx.stroke();

  ctx.fillStyle = "#64748b"; ctx.font = "9.5px Consolas";
  ctx.fillText("RF: Green=OK, Red=NoRF, Amber=Fade, Cyan=Stitch | Sub-bar: @470 != 0", padL, h - 2);

  const rfOk = st.clcw.no_rf === 0;
  const blOk = st.clcw.no_bl === 0;
  const elRf = document.getElementById("ledRf");
  elRf.textContent = rfOk ? "OK" : "NO RF";
  elRf.style.color = rfOk ? "var(--ok)" : "var(--err)";
  const elBl = document.getElementById("ledBl");
  elBl.textContent = blOk ? "LOCK" : "IDLE";
  elBl.style.color = blOk ? "var(--ok)" : "var(--muted)";
  document.getElementById("ledNr").textContent = st.clcw.nr;
  document.getElementById("ledTcRx").textContent = st.tc.rx;
  document.getElementById("ledTcEx").textContent = st.tc.ex;

  const extraFlags = [];
  if (st.clcw.lockout) extraFlags.push("LOCKOUT");
  if (st.clcw.wait) extraFlags.push("WAIT");
  if (st.clcw.retx) extraFlags.push("RETX");
  const flagStr = extraFlags.length ? ` [${extraFlags.join(",")}]` : "";
  document.getElementById("subClcw").textContent = `Cmd VC ${st.clcw.vc} \u2022 COP-${st.clcw.cop} / FARM-B ${st.clcw.farm_b}${flagStr}`;

  const rows = document.querySelectorAll("#evList .ev-row[data-t]");
  let activeRow = null;
  rows.forEach(r => {
    r.classList.remove("active");
    if (Number(r.dataset.t) <= st.t) activeRow = r;
  });
  if (activeRow) activeRow.classList.add("active");
}

function updateReadouts(st) {
  const gapBadge = document.getElementById("hdrInGap");
  if (st.inGap) {
    gapBadge.style.display = "inline-block";
    gapBadge.textContent = st.inGap.kind === "stitch"
      ? `STITCH GAP (-${st.inGap.missing_s}s)`
      : `GAP / NO DATA (-${st.inGap.missing_s}s)`;
  } else {
    gapBadge.style.display = "none";
  }

  const hasAnyBurn = (DATA.burn_states || []).some(b => b.st !== 0);
  const bEl = document.getElementById("hdrBurn");
  if (hasAnyBurn && st.burnLive) {
    bEl.style.display = "inline-block";
    if (st.burnLive.st === 0x0077) {
      bEl.textContent = "@470 0x0077 ACTIVE";
      bEl.className = "badge hot";
    } else if (st.burnLive.st !== 0) {
      bEl.textContent = `@470 ${hex4(st.burnLive.st)}`;
      bEl.className = "badge warn";
    } else {
      bEl.textContent = "@470 0x0000";
      bEl.className = "badge";
    }
  } else {
    bEl.style.display = "none";
  }

  const o = st.orb;
  if (o && st.posEci) {
    const altKm = o.a - EARTH_EQ_KM;
    const inclDeg = Math.hypot(o.ix, o.iy) * DEG;
    const eccMag = Math.hypot(o.ex, o.ey);
    document.getElementById("roA").textContent = `${o.a.toFixed(4)} km`;
    document.getElementById("roAlt").textContent = `${altKm.toFixed(3)} km`;
    document.getElementById("roLon").textContent = `${(o.lon*DEG).toFixed(4)}\u00b0 E`;
    document.getElementById("roGmst").textContent = `${(o.gmst*DEG).toFixed(2)}\u00b0 / ${(st.gmstLive*DEG).toFixed(2)}\u00b0`;
    document.getElementById("roInc").textContent = `${inclDeg.toFixed(4)}\u00b0 / ${st.posEci[2]>=0?'+':''}${st.posEci[2].toFixed(1)} km`;
    document.getElementById("roEcc").textContent = `${eccMag.toExponential(2)} (osc.)`;
  } else {
    for (const id of ["roA","roAlt","roLon","roGmst","roInc","roEcc"]) document.getElementById(id).textContent = "---";
  }

  if (st.planLive) {
    const p = st.planLive;
    const mag = Math.hypot(p.dv_e, p.dv_n, p.dv_r);
    document.getElementById("roDv").textContent = `[${p.dv_e>=0?'+':''}${p.dv_e.toFixed(4)}, ${p.dv_n>=0?'+':''}${p.dv_n.toFixed(4)}, ${p.dv_r>=0?'+':''}${p.dv_r.toFixed(4)}] m/s`;
    document.getElementById("roDvDur").textContent = `${p.dur_s.toFixed(1)} s (|\u0394v|=${mag.toFixed(4)} m/s)`;
  } else {
    document.getElementById("roDv").textContent = "---";
    document.getElementById("roDvDur").textContent = "---";
  }

  const gEl = document.getElementById("roGauss");
  if (st.burnWinLive && st.burnWinLive.gauss) {
    const bw = st.burnWinLive, g = bw.gauss;
    const errStr = g.di_err_deg !== null ? ` (\u2220${g.di_err_deg}\u00b0)` : "";
    const rStr = bw.u386_delta !== null ? ` \u2022 ${bw.ramps_462}/+${bw.u386_delta}` : "";
    gEl.textContent = `\u0394a ${g.da_obs_m>=0?'+':''}${g.da_obs_m}/${g.da_pred_m>=0?'+':''}${g.da_pred_m}m${errStr}${rStr}`;
    gEl.title = `Window ${fmtClock(bw.t0)}..${fmtClock(bw.t1)} (${bw.dur_s}s vs plan ${bw.plan_dur_s}s) | |di| obs ${g.di_obs_deg}\u00b0 vs pred ${g.di_pred_deg}\u00b0 | @462 ramps=${bw.ramps_462}, MF0@386=+${bw.u386_delta}`;
  } else if (st.burnWinLive) {
    gEl.textContent = `${st.burnWinLive.dur_s}s (ramps ${st.burnWinLive.ramps_462})`;
    gEl.title = "";
  } else {
    gEl.textContent = "No 0x0077 burn";
    gEl.title = "";
  }

  if (st.sun) {
    const [sunRa, sunDec] = vecRaDec(st.sun);
    document.getElementById("roSunRd").textContent = `${sunRa.toFixed(2)}\u00b0 / ${sunDec>=0?'+':''}${sunDec.toFixed(2)}\u00b0`;
    document.getElementById("roSunVec").textContent = `[${st.sun.map(v=>v.toFixed(3)).join(", ")}]`;
    document.getElementById("roLst").textContent = isFinite(st.satRa) ? fmtLST(st.satRa * DEG, sunRa) : "---";
    document.getElementById("roAzCalc").textContent = `${(st.sunAzCalc*DEG).toFixed(2)}\u00b0 (${st.sunAzCalc.toFixed(4)} r)`;
  } else {
    for (const id of ["roSunRd","roSunVec","roLst","roAzCalc"]) document.getElementById(id).textContent = "---";
  }
  document.getElementById("roAz406").textContent = st.m15 ? `${(st.m15.a406*DEG).toFixed(2)}\u00b0 / ${(st.m15.a382*DEG).toFixed(2)}\u00b0` : "---";
  document.getElementById("roAz390").textContent = st.m15 ? `${(st.m15.a390*DEG).toFixed(2)}\u00b0 (${st.m15.a390.toFixed(4)} r)` : "---";
  document.getElementById("roM15Rates").textContent = st.m15 ? `${st.m15.r346.toExponential(3)} / ${st.m15.r398.toExponential(3)} r/s` : "---";
  document.getElementById("roF92").textContent = st.f92Live ? `${st.f92Live.v92.toFixed(5)} / ${st.f92Live.v96.toFixed(5)}` : "---";

  const [nadRa, nadDec] = vecRaDec([st.R_body[0][2], st.R_body[1][2], st.R_body[2][2]]);
  const [xRa] = vecRaDec([st.R_body[0][0], st.R_body[1][0], st.R_body[2][0]]);
  const [, yDec] = vecRaDec([st.R_body[0][1], st.R_body[1][1], st.R_body[2][1]]);
  document.getElementById("roQ1").textContent = `[${st.q1.map(v=>v.toFixed(3)).join(", ")}]`;
  document.getElementById("roQDiff").textContent = st.q17 ? st.qDiff.toExponential(2) : "---";
  document.getElementById("roAttErr").textContent = st.attErrLive
    ? `${st.attErrLive.r>=0?'+':''}${st.attErrLive.r.toFixed(2)} / ${st.attErrLive.p>=0?'+':''}${st.attErrLive.p.toFixed(2)} / ${st.attErrLive.y>=0?'+':''}${st.attErrLive.y.toFixed(2)}`
    : "---";
  document.getElementById("roNadir").textContent = `${nadRa.toFixed(2)}\u00b0 / ${nadDec>=0?'+':''}${nadDec.toFixed(3)}\u00b0`;
  document.getElementById("roAxes").textContent = `X:${xRa.toFixed(1)}\u00b0 / Y:${yDec.toFixed(2)}\u00b0`;
  document.getElementById("roOm13").textContent = `${(st.om13 || 0).toExponential(4)} r/s`;
  document.getElementById("roRate").textContent = `${st.instRateDegHr.toFixed(3)}\u00b0/hr (sid 15.041)`;
  document.getElementById("roM104").textContent = st.m104Live
    ? `[${st.m104Live.map(v=>(v>=0?'+':'')+v.toFixed(3)).join(", ")}]`
    : "---";

  const stAZ = [st.R_stA[0][2], st.R_stA[1][2], st.R_stA[2][2]];
  const stBZ = [st.R_stB[0][2], st.R_stB[1][2], st.R_stB[2][2]];
  const [raA, decA] = vecRaDec(stAZ);
  const [raB, decB] = vecRaDec(stBZ);
  document.getElementById("roStA").textContent = `${raA.toFixed(2)}\u00b0 / ${decA.toFixed(2)}\u00b0`;
  document.getElementById("roStB").textContent = `${raB.toFixed(2)}\u00b0 / ${decB.toFixed(2)}\u00b0`;
  document.getElementById("roStSep").textContent = `${angDeg(stAZ, stBZ).toFixed(4)}\u00b0`;
  const nA = st.stars.filter(s => s.head === 0).length;
  const nB = st.stars.filter(s => s.head === 1).length;
  document.getElementById("roStCnt").textContent = `Head A: ${nA} / Head B: ${nB}`;

  if (st.rfLive) {
    const tailTag = (DATA.rf.clipped_tail_s > 0) ? ` (+${DATA.rf.clipped_tail_s}s LOS clipped)` : "";
    const syncTag = DATA.rf.anchored_csv ? " [CSV-sync]" : "";
    document.getElementById("subRfLive").textContent = `RF: ${DATA.rf.file}${syncTag}${tailTag}`;
    const lkTag = st.rfLive.locked ? "" : " [UNLOCKED]";
    document.getElementById("roRfCn0").textContent = `${st.rfLive.cn0.toFixed(2)} dB-Hz / ${st.rfLive.level.toFixed(2)} dB${lkTag}`;
    document.getElementById("roRfOff").textContent = `${st.rfLive.offset_hz >= 0 ? '+' : ''}${st.rfLive.offset_hz.toFixed(2)} Hz`;
  } else {
    document.getElementById("subRfLive").textContent = "RF CSV: none";
    document.getElementById("roRfCn0").textContent = "Load .level.csv";
    document.getElementById("roRfOff").textContent = "---";
  }

  if (st.utcLive !== null) {
    document.getElementById("lblUtcWrap").style.display = "inline";
    document.getElementById("lblUtc").textContent = fmtUtc(st.utcLive);
  } else {
    document.getElementById("lblUtcWrap").style.display = "none";
  }

  if (st.burnLive) {
    document.getElementById("roBurn1").textContent = `${hex4(st.burnLive.st)} / ${st.burnLive.w462}, ${st.burnLive.w464}`;
    document.getElementById("roBurn2").textContent = `${st.burnLive.w466} / ${st.burnLive.w472}`;
  } else {
    document.getElementById("roBurn1").textContent = "---";
    document.getElementById("roBurn2").textContent = "---";
  }

  if (st.ev124) {
    document.getElementById("roEv124").textContent = `${st.ev124.obc_132.toLocaleString()} / ${st.ev124.u16_130}`;
    document.getElementById("roEvCode").textContent = `0x${st.ev124.code}`;
  } else {
    document.getElementById("roEv124").textContent = "---";
    document.getElementById("roEvCode").textContent = "---";
  }

  if (st.u32Live && st.u32First) {
    const d1 = st.u32Live[1] - st.u32First[1], d2 = st.u32Live[2] - st.u32First[2];
    const d3 = st.u32Live[3] - st.u32First[3], d4 = st.u32Live[4] - st.u32First[4];
    document.getElementById("roU386").textContent = `${st.u32Live[1]}(+${d1}) / ${st.u32Live[2]}(+${d2})`;
    document.getElementById("roU402").textContent = `${st.u32Live[3]}(+${d3}) / ${st.u32Live[4]}(+${d4})`;
  } else {
    document.getElementById("roU386").textContent = "---";
    document.getElementById("roU402").textContent = "---";
  }
}

function renderEventList() {
  const evList = document.getElementById("evList");
  evList.innerHTML = "";
  const flt = state.evFilter;
  const shown = state.mergedEvents.filter(ev => {
    if (flt === "all") return true;
    return ev.cat === flt;
  });
  if (shown.length === 0) {
    evList.innerHTML = `<div class="ev-row" style="color:var(--muted);cursor:default">No events match filter "${flt}".</div>`;
    return;
  }
  for (const ev of shown) {
    const row = document.createElement("div");
    row.dataset.t = String(ev.t);
    row.className = "ev-row" + (ev.cls ? " " + ev.cls : "");
    const frStr = ev.fr !== "-" ? ` (fr ${ev.fr})` : "";
    row.innerHTML = `<span>${fmtClock(ev.t)}${frStr}</span><span>${ev.text}</span><span>${ev.tag}</span>`;
    row.title = "Click to jump to 5s before this event";
    row.addEventListener("click", () => { if (state.liveEnabled) setFollowLive(false); state.tCur = Math.max(0, ev.t - 5); renderAll(); });
    evList.appendChild(row);
  }
}

function renderAll() {
  if (!DATA || !DATA.keyframes || DATA.keyframes.length === 0) return;
  const st = evalAtTime(state.tCur);
  state.lastEval = st;

  document.getElementById("scrubber").value = Math.round(state.tCur);
  document.getElementById("lblElapsed").textContent = fmtClock(state.tCur);
  document.getElementById("lblObc").textContent = st.obc.toLocaleString();
  document.getElementById("lblFrame").textContent = st.inGap ? "GAP" : st.frApprox;
  document.getElementById("lblMf").textContent = st.inGap ? "--" : String(st.mfApprox).padStart(2, "0");

  drawOrbitPanel(st);
  drawBodyPanel(st);
  drawStarTrackers(st);
  drawChartPanel(st);
  drawClcwTimeline(st);
  updateReadouts(st);
}

function updateLiveBadge(status, ageS = null, extraTitle = "") {
  const el = document.getElementById("hdrLive");
  const txt = document.getElementById("hdrLiveTxt");
  if (!el || !txt) return;
  state.liveStatus = status;
  if (!state.liveEnabled || status === "offline") {
    el.className = "badge live-dot live-off";
    txt.textContent = "OFFLINE";
    el.title = extraTitle || "Static offline replay mode";
    return;
  }
  if (status === "live") {
    el.className = "badge live-dot live-on";
    txt.textContent = "LIVE";
    el.title = `Connected & receiving fresh frames (last rx ${ageS !== null ? ageS.toFixed(1) + "s" : "now"} ago)` + (extraTitle ? " | " + extraTitle : "");
  } else if (status === "waiting") {
    el.className = "badge live-dot live-stale";
    txt.textContent = "WAITING";
    el.title = "Waiting for valid CCSDS frames..." + (extraTitle ? " | " + extraTitle : "");
  } else if (status === "reconnecting") {
    el.className = "badge live-dot live-stale";
    txt.textContent = "POLLING";
    el.title = "SSE disconnected; using HTTP JSON polling fallback" + (extraTitle ? " | " + extraTitle : "");
  } else {
    el.className = "badge live-dot live-stale";
    txt.textContent = "STALE";
    el.title = `No fresh frames recently (last rx ${ageS !== null ? ageS.toFixed(1) + "s" : "unknown"} ago)` + (extraTitle ? " | " + extraTitle : "");
  }
}

function updateFollowBtn() {
  const btn = document.getElementById("btnFollowLive");
  if (!btn) return;
  btn.style.display = state.liveEnabled ? "inline-block" : "none";
  btn.classList.toggle("follow-on", state.liveEnabled && state.followLive);
  btn.textContent = state.followLive ? "Follow: ON" : "Follow Live";
}

function setFollowLive(on) {
  state.followLive = Boolean(on && state.liveEnabled);
  if (state.followLive && DATA) {
    state.playing = false;
    document.getElementById("btnPlay").innerHTML = "&#9654; Play";
    state.tCur = Math.max(0, DATA.duration_s || 0);
  }
  updateFollowBtn();
}

function refreshHeaderStats() {
  const scidVal = DATA.scid || 0;
  document.getElementById("hdrScid").textContent = scidVal
    ? `SCID ${scidVal} (0x${scidVal.toString(16).toUpperCase().padStart(3,'0')})`
    : "SCID ---";
  const crcEl = document.getElementById("hdrCrc");
  crcEl.textContent = `CRC ${DATA.crc_valid}/${DATA.n_frames}`;
  crcEl.className = "badge " + (DATA.crc_bad === 0 ? "ok" : "warn");
  const nSrc = (DATA.sources || []).length || 1;
  crcEl.title = `Sources: ${nSrc} | Bad CRC: ${DATA.crc_bad} | Byte resyncs: ${DATA.byte_resyncs || 0} | Rem bytes: ${DATA.rem_bytes || 0} B | Unvalidated tail: ${DATA.trailing_bytes || 0} B`;

  const gs = DATA.gaps || [];
  const nGaps = gs.length;
  const maxGapS = nGaps > 0 ? Math.max(...gs.map(g => g[2])) : 0;
  const gapEl = document.getElementById("hdrGaps");
  gapEl.textContent = nGaps === 0 ? "0 Gaps" : `${nGaps} Gap${nGaps>1?'s':''}`;
  gapEl.className = "badge " + (nGaps === 0 ? "ok" : "warn");
  gapEl.title = `Max gap: ${maxGapS}s | OBC d=0 repeats: ${DATA.obc_repeats || 0} | MCFC jumps: ${DATA.mcfc_jumps || 0}`;

  const bwins = DATA.burn_windows || [];
  const jBurn = document.getElementById("btnJumpBurn");
  jBurn.style.display = bwins.length > 0 ? "inline-block" : "none";
  jBurn.textContent = bwins.length > 1 ? `Burn (1/${bwins.length}) \u00bb` : "Burn \u00bb";
  const jGap = document.getElementById("btnJumpGap");
  jGap.style.display = nGaps > 0 ? "inline-block" : "none";
  jGap.textContent = nGaps > 1 ? `Gap (${nGaps}) \u00bb` : "Gap \u00bb";

  document.getElementById("lblDur").textContent = fmtClock(DATA.duration_s || 0);
  document.getElementById("lblFile").textContent = DATA.file || "";
  const scrub = document.getElementById("scrubber");
  scrub.min = 0;
  scrub.max = Math.max(1, DATA.duration_s || 0);
}

function rebuildEventsAndMarkers(force = false) {
  const gs = DATA.gaps || [];
  const sig = [
    (DATA.clcw_events || []).length,
    (DATA.tc_events || []).length,
    (DATA.ev124_events || []).length,
    (DATA.plan_events || []).length,
    (DATA.burn_states || []).length,
    gs.length,
    DATA.duration_s || 0
  ].join(":");
  if (!force && sig === state.lastEventSig) return;
  state.lastEventSig = sig;

  const markers = document.getElementById("eventMarkers");
  markers.innerHTML = "";
  const merged = [];
  for (const ev of (DATA.clcw_events || [])) {
    const isTc = ev.ev.includes("TC_ACCEPTED") || ev.ev.includes("BITLOCK") || ev.ev.includes("LOCKOUT") || ev.ev.includes("WAIT") || ev.ev.includes("RETX");
    const cat = isTc ? "tc" : "rf";
    const cls = ev.ev.includes("TC_ACCEPTED") ? "tc" : (ev.ev.includes("RF_LOST") ? "rf" : (isTc ? "cnt" : ""));
    merged.push({ kind: "clcw", cat, cls, t: ev.t, obc: ev.obc, fr: ev.fr, text: ev.ev, tag: ev.hex });
  }
  for (const ev of (DATA.tc_events || [])) {
    merged.push({ kind: "cnt", cat: "tc", cls: "cnt", t: ev.t, obc: ev.obc, fr: ev.fr, text: ev.ev, tag: `${ev.rx}/${ev.ex}` });
  }
  for (const ev of (DATA.ev124_events || [])) {
    merged.push({ kind: "reg", cat: "tc", cls: "reg", t: ev.t, obc: ev.obc, fr: ev.fr, text: `@124(MF${String(ev.mf).padStart(2,'0')}) ${ev.code} u16=${ev.u16_130}`, tag: `OBC:${ev.obc_132}` });
  }
  const pevs = DATA.plan_events || [];
  for (let i = 1; i < pevs.length; i++) {
    const p = pevs[i];
    merged.push({ kind: "plan", cat: "burn", cls: "burn", t: p.t, obc: p.obc, fr: p.fr, text: `MF2 Plan -> [${p.dv_e.toFixed(4)},${p.dv_n.toFixed(4)},${p.dv_r.toFixed(4)}] m/s`, tag: `${p.dur_s}s` });
  }
  const bss = DATA.burn_states || [];
  for (let i = 1; i < bss.length; i++) {
    const b = bss[i], prev = bss[i - 1];
    merged.push({ kind: "burn", cat: "burn", cls: "burn", t: b.t, obc: b.obc, fr: b.fr, text: `@470 State ${hex4(prev.st)} -> ${hex4(b.st)}`, tag: hex4(b.st) });
  }
  for (const g of gs) {
    const gKind = g[3] || "fade";
    const gLabel = gKind === "stitch" ? "STITCH GAP" : "CRC FADE GAP";
    merged.push({
      kind: gKind === "stitch" ? "stitch_gap" : "fade_gap",
      cat: "gap", cls: "gap", t: g[0], obc: (DATA.obc0 || 0) + g[0], fr: "-",
      text: `${gLabel} (${g[2]}s missing -> ${fmtClock(g[1])})`,
      tag: `-${g[2]}s`
    });
  }
  merged.sort((a, b) => (a.t - b.t) || (a.kind === "clcw" ? -1 : 1));
  state.mergedEvents = merged;

  const nAll = merged.length;
  const nTc = merged.filter(e => e.cat === "tc").length;
  const nBurn = merged.filter(e => e.cat === "burn").length;
  const nGapEv = merged.filter(e => e.cat === "gap").length;
  const nRf = merged.filter(e => e.cat === "rf").length;
  document.getElementById("fltAll").textContent = `All (${nAll})`;
  document.getElementById("fltTc").textContent = `TC/@124 (${nTc})`;
  document.getElementById("fltBurn").textContent = `Burn (${nBurn})`;
  document.getElementById("fltGap").textContent = `Gaps (${nGapEv})`;
  document.getElementById("fltRf").textContent = `RF (${nRf})`;

  const durDen = Math.max(1, DATA.duration_s || 0);
  for (const g of gs) {
    const pin = document.createElement("div");
    pin.className = "ev-pin gap";
    pin.style.left = ((g[0] / durDen) * 100).toFixed(2) + "%";
    markers.appendChild(pin);
  }
  for (const ev of merged) {
    const pct = (ev.t / durDen) * 100;
    const isTc = ev.text.includes("TC_ACCEPTED");
    const isRf = ev.text.includes("RF_LOST");
    const isReg = ev.kind === "reg";
    const isBurn = ev.cat === "burn";
    if (isTc || isRf || isReg || isBurn) {
      const pin = document.createElement("div");
      pin.className = "ev-pin " + (isTc ? "tc" : (isBurn ? "burn" : (isRf ? "rf" : "reg")));
      pin.style.left = pct.toFixed(2) + "%";
      markers.appendChild(pin);
    }
  }
  renderEventList();
}

function appendSeriesDedup(target, incoming, maxKeep = 8000) {
  if (!incoming || !incoming.length) return;
  let lastT = target.length ? target[target.length - 1][0] : -Infinity;
  for (const row of incoming) {
    if (row[0] > lastT) {
      target.push(row);
      lastT = row[0];
    }
  }
  if (target.length > maxKeep) {
    target.splice(0, target.length - maxKeep);
  }
}

function appendObjDedup(target, incoming, keyFn) {
  if (!incoming || !incoming.length) return;
  const seen = new Set(target.map(keyFn));
  for (const obj of incoming) {
    const k = keyFn(obj);
    if (!seen.has(k)) {
      target.push(obj);
      seen.add(k);
    }
  }
}

function applyLiveDelta(payload) {
  if (!payload || !payload.delta) return;
  const d = payload.delta;
  const live = payload.live || {};
  if (live.rf_version !== undefined) state.lastRfVer = live.rf_version;

  // Header & summary fields
  DATA.file = d.file;
  DATA.sources = d.sources;
  DATA.scid = d.scid;
  DATA.vcid = d.vcid;
  DATA.n_frames = d.n_frames;
  DATA.crc_valid = d.crc_valid;
  DATA.crc_bad = d.crc_bad;
  DATA.byte_resyncs = d.byte_resyncs;
  DATA.rem_bytes = d.rem_bytes;
  DATA.trailing_bytes = d.trailing_bytes;
  DATA.obc_repeats = d.obc_repeats;
  DATA.mcfc_jumps = d.mcfc_jumps;
  DATA.obc0 = d.obc0;
  DATA.obc_end = d.obc_end;
  DATA.duration_s = d.duration_s;
  if (d.bin_unix0 !== null && d.bin_unix0 !== undefined) DATA.bin_unix0 = d.bin_unix0;
  if (d.first_clcw) DATA.first_clcw = d.first_clcw;
  if (d.first_tc) DATA.first_tc = d.first_tc;
  if (d.first_ev124) DATA.first_ev124 = d.first_ev124;
  DATA.gaps = d.gaps || [];
  DATA.burn_windows = d.burn_windows || [];
  DATA.att_err_raw_n = d.att_err_raw_n || DATA.att_err_raw_n;
  if (d.rf) DATA.rf = d.rf;

  appendObjDedup(DATA.clcw_events, d.clcw_events, e => `${e.fr}:${e.t}:${e.hex}`);
  appendObjDedup(DATA.tc_events, d.tc_events, e => `${e.fr}:${e.t}:${e.rx}:${e.ex}`);
  appendObjDedup(DATA.ev124_events, d.ev124_events, e => `${e.fr}:${e.t}:${e.code}`);
  appendObjDedup(DATA.plan_events, d.plan_events, e => `${e.fr}:${e.t}`);
  appendObjDedup(DATA.burn_states, d.burn_states, e => `${e.fr}:${e.t}:${e.st}`);
  appendSeriesDedup(DATA.mf0_u32, d.mf0_u32, 4000);
  appendSeriesDedup(DATA.burn460, d.burn460, 6000);
  appendSeriesDedup(DATA.att_err, d.att_err, 6000);
  appendSeriesDedup(DATA.m104, d.m104, 6000);
  appendSeriesDedup(DATA.orb_series, d.orb_series, 4000);
  appendSeriesDedup(DATA.sun_series, d.sun_series, 4000);
  appendSeriesDedup(DATA.m15_series, d.m15_series, 4000);
  appendSeriesDedup(DATA.om13_series, d.om13_series, 4000);
  appendSeriesDedup(DATA.q1750, d.q1750, 6000);
  appendSeriesDedup(DATA.f92, d.f92, 6000);

  if (d.keyframes && d.keyframes.length) {
    const existingFr = new Set(DATA.keyframes.map(k => k.fr));
    for (const kf of d.keyframes) {
      if (!existingFr.has(kf.fr)) {
        if (DATA.keyframes.length) {
          const prev = DATA.keyframes[DATA.keyframes.length - 1];
          for (const key of ["q1", "q2", "q3"]) {
            if (prev[key][0]*kf[key][0]+prev[key][1]*kf[key][1]+prev[key][2]*kf[key][2]+prev[key][3]*kf[key][3] < 0) {
              kf[key] = [-kf[key][0], -kf[key][1], -kf[key][2], -kf[key][3]];
            }
          }
        }
        DATA.keyframes.push(kf);
        existingFr.add(kf.fr);
      }
    }
  }

  refreshHeaderStats();
  rebuildEventsAndMarkers(false);
  updateLiveBadge(live.status || "live", live.last_rx_age_s ?? null, live.file || "");

  if (state.followLive) {
    state.tCur = Math.max(0, DATA.duration_s || 0);
  }
  state.liveDirty = true;
}

function disconnectLiveStream() {
  if (state.liveSse) {
    try { state.liveSse.close(); } catch (_) {}
    state.liveSse = null;
  }
  if (state.livePollTimer) {
    clearInterval(state.livePollTimer);
    state.livePollTimer = null;
  }
}

function startPollingFallback() {
  if (state.livePollTimer || !state.liveEnabled) return;
  const intervalMs = Math.max(250, (LIVE_CONFIG && LIVE_CONFIG.poll_ms) || 500);
  updateLiveBadge("reconnecting", null, "HTTP polling fallback");
  state.livePollTimer = setInterval(() => {
    if (!state.liveEnabled) return;
    const sinceObc = DATA.obc_end || -1;
    const lastKfFr = (DATA.keyframes && DATA.keyframes.length) ? DATA.keyframes[DATA.keyframes.length - 1].fr : -1;
    const url = `/api/delta?since_obc=${encodeURIComponent(sinceObc)}&since_fr=${encodeURIComponent(lastKfFr)}&since_rf_ver=${encodeURIComponent(state.lastRfVer)}`;
    fetch(url, { cache: "no-store" })
      .then(r => r.json())
      .then(p => applyLiveDelta(p))
      .catch(() => updateLiveBadge("stale", null, "Server unreachable"));
  }, intervalMs);
}

function fetchFullLiveState() {
  fetch("/api/state", { cache: "no-store" })
    .then(r => r.json())
    .then(p => {
      if (p && p.data) {
        initDataset(p.data, true);
        if (p.live) updateLiveBadge(p.live.status || "live", p.live.last_rx_age_s ?? null, p.live.file || "");
      }
    })
    .catch(() => updateLiveBadge("stale", null, "Failed to refresh state"));
}

function connectLiveStream() {
  if (!state.liveEnabled) {
    updateLiveBadge("offline");
    updateFollowBtn();
    return;
  }
  disconnectLiveStream();
  updateFollowBtn();
  updateLiveBadge(LIVE_CONFIG.status || "waiting", LIVE_CONFIG.last_rx_age_s ?? null, LIVE_CONFIG.file || "");

  if (typeof EventSource === "undefined") {
    startPollingFallback();
    return;
  }

  const es = new EventSource("/events");
  state.liveSse = es;

  es.addEventListener("hello", e => {
    try {
      const m = JSON.parse(e.data);
      if (m.rf_version !== undefined) state.lastRfVer = m.rf_version;
      updateLiveBadge(m.status || "waiting", m.last_rx_age_s ?? null, m.file || "");
    } catch (_) {}
  });
  es.addEventListener("delta", e => {
    try {
      if (state.livePollTimer) { clearInterval(state.livePollTimer); state.livePollTimer = null; }
      applyLiveDelta(JSON.parse(e.data));
    } catch (_) {}
  });
  es.addEventListener("heartbeat", e => {
    try {
      const m = JSON.parse(e.data);
      updateLiveBadge(m.status || "stale", m.last_rx_age_s ?? null, m.file || "");
    } catch (_) {}
  });
  es.addEventListener("reset", () => {
    fetchFullLiveState();
  });
  es.onerror = () => {
    startPollingFallback();
  };
}

function initDataset(newData, keepLive = false) {
  DATA = newData;
  state.playing = false;
  if (!keepLive) {
    state.tCur = (DATA.keyframes && DATA.keyframes[0]) ? DATA.keyframes[0].t : 0;
  } else if (state.followLive) {
    state.tCur = Math.max(0, DATA.duration_s || 0);
  }
  document.getElementById("btnPlay").innerHTML = "&#9654; Play";

  refreshHeaderStats();
  rebuildEventsAndMarkers(true);
  updateFollowBtn();
  document.getElementById("scrubber").value = Math.round(state.tCur);
  if (DATA.keyframes && DATA.keyframes.length > 0) {
    renderAll();
  } else {
    document.getElementById("lblElapsed").textContent = fmtClock(0);
    document.getElementById("lblObc").textContent = DATA.obc_end ? DATA.obc_end.toLocaleString() : "---";
    document.getElementById("lblFrame").textContent = "WAIT";
    document.getElementById("lblMf").textContent = "--";
  }
}

function tick(ts) {
  let didRender = false;
  if (state.playing) {
    if (state.lastTs !== null) {
      const dtReal = Math.min(0.1, (ts - state.lastTs) / 1000);
      state.tCur += dtReal * state.speed;
      if (state.tCur >= DATA.duration_s) {
        state.tCur = DATA.duration_s;
        state.playing = false;
        document.getElementById("btnPlay").innerHTML = "&#9654; Play";
      }
      renderAll();
      didRender = true;
    }
    state.lastTs = ts;
  } else {
    state.lastTs = null;
  }
  if (!didRender && state.liveDirty) {
    state.liveDirty = false;
    renderAll();
  }
  requestAnimationFrame(tick);
}

// Transport & quick-jump controls
document.getElementById("btnFollowLive").addEventListener("click", () => {
  if (!state.liveEnabled) return;
  if (state.followLive) {
    setFollowLive(false);
  } else {
    setFollowLive(true);
    renderAll();
  }
});
document.getElementById("btnPlay").addEventListener("click", () => {
  if (state.followLive) setFollowLive(false);
  if (state.tCur >= DATA.duration_s) state.tCur = 0;
  state.playing = !state.playing;
  document.getElementById("btnPlay").innerHTML = state.playing ? "&#10074;&#10074; Pause" : "&#9654; Play";
});
document.getElementById("btnReset").addEventListener("click", () => { setFollowLive(false); state.tCur = 0; renderAll(); });
document.getElementById("btnStepBack").addEventListener("click", () => { setFollowLive(false); state.tCur = Math.max(0, state.tCur - 14); renderAll(); });
document.getElementById("btnStepFwd").addEventListener("click", () => { state.tCur = Math.min(DATA.duration_s, state.tCur + 14); if (state.tCur < DATA.duration_s) setFollowLive(false); renderAll(); });
document.getElementById("selSpeed").addEventListener("change", e => { state.speed = Number(e.target.value); });
document.getElementById("scrubber").addEventListener("input", e => {
  const v = Number(e.target.value);
  state.tCur = v;
  if (state.liveEnabled && v < Math.max(0, (DATA.duration_s || 0) - 2)) setFollowLive(false);
  renderAll();
});

document.getElementById("btnJumpBurn").addEventListener("click", () => {
  const bwins = DATA.burn_windows || [];
  if (!bwins.length) return;
  let nextIdx = bwins.findIndex(w => (w.t0 - 30) > state.tCur + 5);
  if (nextIdx < 0) nextIdx = 0;
  state.tCur = Math.max(0, bwins[nextIdx].t0 - 30);
  if (bwins.length > 1) {
    document.getElementById("btnJumpBurn").textContent = `Burn (${nextIdx + 1}/${bwins.length}) \u00bb`;
  }
  renderAll();
});
document.getElementById("btnJumpGap").addEventListener("click", () => {
  const gs = DATA.gaps || [];
  if (!gs.length) return;
  let nextIdx = gs.findIndex(g => (g[0] - 10) > state.tCur + 2);
  if (nextIdx < 0) nextIdx = 0;
  state.tCur = Math.max(0, gs[nextIdx][0] - 10);
  renderAll();
});

window.addEventListener("keydown", e => {
  if (e.code === "Space" && e.target.tagName !== "INPUT" && e.target.tagName !== "SELECT") {
    e.preventDefault(); document.getElementById("btnPlay").click();
  }
});

// Panel tabs & filters
document.getElementById("tabOrb3d").addEventListener("click", () => {
  state.orbMode = "3d";
  document.getElementById("tabOrb3d").classList.add("active");
  document.getElementById("tabOrb2d").classList.remove("active");
  renderAll();
});
document.getElementById("tabOrb2d").addEventListener("click", () => {
  state.orbMode = "2d";
  document.getElementById("tabOrb2d").classList.add("active");
  document.getElementById("tabOrb3d").classList.remove("active");
  renderAll();
});
document.getElementById("tabStView").addEventListener("click", () => {
  state.stMode = "cam";
  document.getElementById("tabStView").classList.add("active");
  document.getElementById("tabStTable").classList.remove("active");
  document.getElementById("stCameras").style.display = "flex";
  document.getElementById("stTableWrap").style.display = "none";
  renderAll();
});
document.getElementById("tabStTable").addEventListener("click", () => {
  state.stMode = "table";
  document.getElementById("tabStTable").classList.add("active");
  document.getElementById("tabStView").classList.remove("active");
  document.getElementById("stCameras").style.display = "none";
  document.getElementById("stTableWrap").style.display = "block";
  renderAll();
});

const evFilters = [["fltAll","all"], ["fltTc","tc"], ["fltBurn","burn"], ["fltGap","gap"], ["fltRf","rf"]];
for (const [id, flt] of evFilters) {
  document.getElementById(id).addEventListener("click", () => {
    state.evFilter = flt;
    for (const [fid] of evFilters) document.getElementById(fid).classList.toggle("active", fid === id);
    renderEventList();
    if (state.lastEval) drawClcwTimeline(state.lastEval);
  });
}

document.getElementById("btnExportEvents").addEventListener("click", () => {
  const lines = ["t_s,elapsed,obc_s,frame,category,kind,event,tag"];
  for (const ev of state.mergedEvents) {
    const safeText = '"' + String(ev.text).replace(/"/g, '""') + '"';
    const safeTag = '"' + String(ev.tag).replace(/"/g, '""') + '"';
    lines.push([ev.t, fmtClock(ev.t), ev.obc, ev.fr, ev.cat, ev.kind, safeText, safeTag].join(","));
  }
  const blob = new Blob([lines.join("\n")], { type: "text/csv" });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `scid${DATA.scid}_proven_events_${DATA.obc0}.csv`;
  a.click();
  URL.revokeObjectURL(a.href);
});

document.getElementById("btnExportStars").addEventListener("click", () => {
  const st = state.lastEval;
  if (!st || !st.stars) return;
  const lines = ["slot,head,brightness_u16,sx,sy,ra_j2000_deg,dec_j2000_deg,ra_hms,dec_dms,obc_s,frame"];
  for (const s of st.stars) {
    lines.push([
      s.slot, s.head === 0 ? "A" : "B", s.u16, s.sx.toFixed(6), s.sy.toFixed(6),
      s.ra.toFixed(5), s.dec.toFixed(5), fmtHMS(s.ra), fmtDMS(s.dec), st.obc, st.inGap ? "GAP" : st.frApprox
    ].join(","));
  }
  const blob = new Blob([lines.join("\n")], { type: "text/csv" });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `scid${DATA.scid}_stars_obc${st.obc}.csv`;
  a.click();
  URL.revokeObjectURL(a.href);
});

const chartTabs = [
  ["tabChartQ","quat"], ["tabChartAtt","att"], ["tabChartBurn","burn"],
  ["tabChartOrb","orb"], ["tabChartRate","rate"], ["tabChartM104","m104"],
  ["tabChartSun","sun"], ["tabChartF92","f92"], ["tabChartInc","inc"], ["tabChartRf","rf"]
];
for (const [id, mode] of chartTabs) {
  document.getElementById(id).addEventListener("click", () => {
    state.chartMode = mode;
    for (const [tid] of chartTabs)
      document.getElementById(tid).classList.toggle("active", tid === id);
    renderAll();
  });
}

function attachSeek(cvId, padL, padR) {
  document.getElementById(cvId).addEventListener("click", e => {
    const r = e.target.getBoundingClientRect();
    const frac = clamp((e.clientX - r.left - padL) / Math.max(1, r.width - padL - padR), 0, 1);
    if (state.liveEnabled) setFollowLive(false);
    state.tCur = frac * DATA.duration_s;
    renderAll();
  });
}
attachSeek("cvChart", 52, 52);
attachSeek("cvClcw", 8, 8);

// Panel 4 cursor hover readout tooltip (gap-aware)
const chartTip = document.getElementById("chartTip");
const cvChartEl = document.getElementById("cvChart");
cvChartEl.addEventListener("mousemove", e => {
  const m = state.lastChartMeta;
  if (!m || !DATA) { chartTip.style.display = "none"; return; }
  const r = cvChartEl.getBoundingClientRect();
  const lx = e.clientX - r.left, ly = e.clientY - r.top;
  if (lx < m.padL || lx > r.width - m.padR || ly < m.padT || ly > r.height - 24) {
    chartTip.style.display = "none";
    return;
  }
  const tH = clamp((lx - m.padL) / Math.max(1, r.width - m.padL - m.padR), 0, 1) * m.dur;
  const obcH = DATA.obc0 + Math.floor(tH);
  const gapH = findGapAt(tH);
  let body = "";
  if (gapH && m.mode !== "rf") {
    body = `<span style="color:#fbbf24">${gapH.kind === "stitch" ? "STITCH GAP" : "CRC FADE GAP"}: ${gapH.missing_s}s missing (${fmtClock(gapH.g0)} \u2192 ${fmtClock(gapH.g1)})</span>`;
  } else if (m.mode === "att") {
    const p = bsearchSeries(DATA.att_err, tH);
    if (p) body = `Roll@80: ${p[1]>=0?'+':''}${p[1].toFixed(2)}" | Pitch@84: ${p[2]>=0?'+':''}${p[2].toFixed(2)}" | Yaw@88: ${p[3]>=0?'+':''}${p[3].toFixed(2)}"`;
  } else if (m.mode === "burn") {
    const p = bsearchSeries(DATA.burn460, tH);
    if (p) body = `@470=${hex4(p[5])} | @462=${p[1]} @464=${p[2]} @466=${p[3]} @472=${p[4]}`;
  } else if (m.mode === "orb") {
    const o = bsearchSeries(DATA.orb_series, tH);
    if (o) body = `a=${o[1].toFixed(4)} km | |i|=${(Math.hypot(o[4],o[5])*DEG).toFixed(4)}\u00b0 | Lon=${(o[6]*DEG).toFixed(4)}\u00b0`;
  } else if (m.mode === "rate") {
    const p = bsearchSeries(DATA.m15_series, tH), om = bsearchSeries(DATA.om13_series, tH);
    if (p) body = `@346=${p[4].toExponential(3)} | @398=${p[5].toExponential(3)}` + (om ? ` | @332=${om[1].toExponential(3)}` : "");
  } else if (m.mode === "m104") {
    const p = bsearchSeries(DATA.m104, tH);
    if (p) body = `@104=${p[1].toFixed(4)} | @108=${p[2].toFixed(4)} | @112=${p[3].toFixed(4)}`;
  } else if (m.mode === "f92") {
    const p = bsearchSeries(DATA.f92, tH);
    if (p) body = `@92=${p[1].toFixed(5)} | @96=${p[2].toFixed(5)}`;
  } else if (m.mode === "sun") {
    const p = bsearchSeries(DATA.m15_series, tH);
    if (p) body = `@406=${mod360(p[3]*DEG).toFixed(2)}\u00b0 | @382=${mod360(p[1]*DEG).toFixed(2)}\u00b0 | @390=${mod360(p[2]*DEG).toFixed(2)}\u00b0`;
  } else if (m.mode === "rf") {
    const rf = evalRfAt(tH);
    if (rf) body = `C/N0=${rf.cn0.toFixed(2)} dB-Hz | Off=${rf.offset_hz.toFixed(1)} Hz` + (rf.locked ? "" : " [UNLOCKED]");
  } else if (m.mode === "quat") {
    const k = DATA.keyframes[findKfIndex(tH)];
    if (k) body = `Q1=[${k.q1.map(v=>v.toFixed(4)).join(", ")}]`;
  } else if (m.mode === "inc") {
    const k = DATA.keyframes[findKfIndex(tH)];
    if (k) body = `+Z Dec=${(Math.asin(clamp(qToR(k.q1)[2][2],-1,1))*DEG).toFixed(4)}\u00b0`;
  }
  if (!body) { chartTip.style.display = "none"; return; }
  chartTip.style.display = "block";
  chartTip.style.left = Math.min(window.innerWidth - 330, e.clientX + 12) + "px";
  chartTip.style.top = (e.clientY - 42) + "px";
  chartTip.innerHTML = `<strong>${fmtClock(tH)}</strong> (OBC ${obcH.toLocaleString()})<br>${body}`;
});
cvChartEl.addEventListener("mouseleave", () => { chartTip.style.display = "none"; });

const tip = document.getElementById("starTip");
window.addEventListener("mousemove", e => {
  let hit = null, best = 12;
  for (const p of state.starScreenPts) {
    const d = Math.hypot(e.clientX - p.gx, e.clientY - p.gy);
    if (d < best) { best = d; hit = p; }
  }
  if (hit) {
    tip.style.display = "block";
    tip.style.left = (e.clientX + 12) + "px";
    tip.style.top = (e.clientY - 10) + "px";
    tip.innerHTML = `<strong>${hit.head} &bull; Slot ${hit.slot}</strong> (u16=${hit.u16})<br>` +
                    `RA: ${fmtHMS(hit.ra)} (${hit.ra.toFixed(3)}&deg;)<br>` +
                    `Dec: ${fmtDMS(hit.dec)} (${hit.dec.toFixed(3)}&deg;)<br>` +
                    `FOV: (${hit.dx>=0?'+':''}${hit.dx.toFixed(2)}&deg;, ${hit.dy>=0?'+':''}${hit.dy.toFixed(2)}&deg;)`;
  } else {
    tip.style.display = "none";
  }
});

function handleBinFiles(fileList) {
  const files = Array.from(fileList || []).filter(Boolean);
  if (!files.length) return;
  Promise.all(files.map(f => f.arrayBuffer().then(buf => ({ name: f.name, buf }))))
    .then(entries => {
      state.liveEnabled = false;
      state.followLive = false;
      disconnectLiveStream();
      updateLiveBadge("offline", null, "Switched to local offline file");
      const parsed = parseBinBuffers(entries);
      initDataset(parsed, false);
    })
    .catch(err => alert("Failed to parse .bin file(s): " + err.message));
}
function handleLevelFile(file) {
  if (!file) return;
  const reader = new FileReader();
  reader.onload = () => {
    try {
      const txt = reader.result;
      const firstLine = (txt.split(/\r?\n/, 1)[0] || "");
      if (firstLine.includes("offset_hz") && firstLine.includes("cn0_dbhz")) {
        DATA.rf = parseLevelCsvText(txt, file.name, DATA ? DATA.duration_s : null, DATA ? DATA.bin_unix0 : null);
        renderAll();
      } else if (firstLine.includes("unix_s") && firstLine.includes("hex")) {
        const lines = txt.split(/\r?\n/);
        const hdr = lines[0].split(",").map(s => s.trim());
        const iU = hdr.indexOf("unix_s");
        if (iU >= 0 && lines.length > 1) {
          const u0 = Number(lines[1].split(",")[iU]);
          if (isFinite(u0) && u0 > 1e9) {
            DATA.bin_unix0 = +u0.toFixed(3);
            renderAll();
          }
        }
      } else {
        throw new Error("Unrecognized CSV columns (expected decsat .level.csv or .csv).");
      }
    } catch (err) {
      alert("Failed to parse CSV: " + err.message);
    }
  };
  reader.readAsText(file);
}
document.getElementById("fileInput").addEventListener("change", e => handleBinFiles(e.target.files));
document.getElementById("levelInput").addEventListener("change", e => handleLevelFile(e.target.files[0]));

const dropEl = document.getElementById("dropOverlay");
window.addEventListener("dragover", e => { e.preventDefault(); dropEl.style.display = "flex"; });
window.addEventListener("dragleave", e => { if (e.target === dropEl) dropEl.style.display = "none"; });
window.addEventListener("drop", e => {
  e.preventDefault(); dropEl.style.display = "none";
  if (e.dataTransfer.files && e.dataTransfer.files.length > 0) {
    const bins = [], csvs = [];
    for (const f of e.dataTransfer.files) {
      if (f.name.toLowerCase().endsWith(".csv")) csvs.push(f);
      else bins.push(f);
    }
    if (bins.length > 0) handleBinFiles(bins);
    for (const c of csvs) handleLevelFile(c);
  }
});

setupDragRotate(document.getElementById("cvOrbit"), state.camOrb);
setupDragRotate(document.getElementById("cvBody"), state.camBody);
window.addEventListener("resize", renderAll);

initDataset(DATA, state.liveEnabled);
connectLiveStream();
requestAnimationFrame(tick);
</script>
</body>
</html>
"""


def main():
    parser = argparse.ArgumentParser(
        description="Linux CCSDS 596-byte TM Replay Builder & Real-Time Live Telemetry Server (v6)."
    )
    parser.add_argument("bin_files", nargs="*", help="One or more 596-byte CCSDS .bin captures (auto-sorted chronologically by OBC)")
    parser.add_argument("--level", type=str, default=None, help="Optional companion .level.csv path (auto-detected for single .bin)")
    parser.add_argument("--csv", type=str, default=None, help="Optional companion .csv path for exact frame-0 UTC anchor (auto-detected if omitted)")
    parser.add_argument("--out", type=str, default=None, help="Output .html file path (offline mode)")
    parser.add_argument("--open", action="store_true", help="Open replay/live URL in default browser (safe on headless Linux)")
    parser.add_argument("--live", action="store_true", help="Run real-time HTTP/SSE server tailing a growing .bin file")
    parser.add_argument("--port", type=int, default=8765, help="HTTP server port for --live mode (default: 8765)")
    parser.add_argument("--host", type=str, default="127.0.0.1", help="HTTP server bind host for --live mode (default: 127.0.0.1)")
    parser.add_argument("--poll", type=float, default=0.5, help="File polling interval in seconds for --live mode (default: 0.5)")
    parser.add_argument("--follow-latest", action="store_true", help="In --live mode, switch automatically to newer .bin files in the same directory")
    args = parser.parse_args()

    level_path = Path(args.level) if args.level else None
    csv_path = Path(args.csv) if args.csv else None

    if args.live:
        if args.bin_files:
            live_bin = Path(args.bin_files[0])
        else:
            bins = sorted(Path(".").glob("*.bin"), key=lambda p: p.stat().st_mtime, reverse=True)
            if not bins:
                print("ERROR: No .bin file specified and none found in current directory.")
                sys.exit(1)
            live_bin = bins[0]
            print(f"[INFO] Auto-selected newest .bin: {live_bin.name}")
        if len(args.bin_files) > 1:
            print(f"[INFO] --live tails a single active file; using {live_bin.name}")
        run_live_server(
            bin_path=live_bin,
            host=args.host,
            port=args.port,
            poll_s=args.poll,
            level_path=level_path,
            csv_path=csv_path,
            follow_latest=args.follow_latest,
            open_browser=args.open,
        )
        return

    if not args.bin_files:
        bins = sorted(Path(".").glob("*.bin"))
        if not bins:
            print("ERROR: No .bin file specified and none found in current directory.")
            sys.exit(1)
        bin_paths = [bins[0]]
        print(f"[INFO] Auto-selected: {bin_paths[0].name}")
    else:
        bin_paths = []
        for bf in args.bin_files:
            p = Path(bf)
            if not p.is_file():
                print(f"ERROR: File not found: {p}")
                sys.exit(1)
            bin_paths.append(p)

    data = extract_proven_telemetry(bin_paths, level_path=level_path, csv_path=csv_path)

    if args.out:
        out_path = Path(args.out)
    elif len(bin_paths) == 1:
        out_path = bin_paths[0].with_name(f"{bin_paths[0].stem}_live_replay_v6.html")
    else:
        first_src = Path(data["sources"][0]["file"]).stem
        out_path = bin_paths[0].with_name(f"{first_src}_stitched_{len(bin_paths)}files_v6.html")

    json_str = json.dumps(data, separators=(",", ":"), allow_nan=False)
    live_cfg = json.dumps({"enabled": False, "status": "offline"}, separators=(",", ":"))
    html_out = (
        HTML_TEMPLATE
        .replace("__EMBEDDED_JSON__", json_str, 1)
        .replace("__LIVE_CONFIG__", live_cfg, 1)
    )
    out_path.write_text(html_out, encoding="utf-8", newline="\n")

    print("=" * 84)
    ev0 = data.get("first_ev124")
    ev0_str = f"OBC@132={ev0['obc_132']}, u16@130={ev0['u16_130']}, code={ev0['code']} (+{len(data['ev124_events'])} updates)" if ev0 else "None"
    orbs = data.get("orb_series") or []
    if len(orbs) >= 2:
        i0 = math.degrees(math.hypot(orbs[0][4], orbs[0][5]))
        i1 = math.degrees(math.hypot(orbs[-1][4], orbs[-1][5]))
        orb_str = f"a={orbs[0][1]:.4f}->{orbs[-1][1]:.4f} km (da={(orbs[-1][1]-orbs[0][1])*1000:+.1f} m), |i|={i0:.4f}->{i1:.4f} deg"
    else:
        orb_str = "N/A"
    pevs = data.get("plan_events") or []
    plan_str = f"[{pevs[-1]['dv_e']:+.5f}, {pevs[-1]['dv_n']:+.5f}, {pevs[-1]['dv_r']:+.5f}] m/s, {pevs[-1]['dur_s']} s ({len(pevs)} state(s))" if pevs else "N/A"
    gs = data.get("gaps") or []
    max_gap = max((g[2] for g in gs), default=0)
    n_fade = sum(1 for g in gs if len(g) < 4 or g[3] != "stitch")
    n_stitch = sum(1 for g in gs if len(g) >= 4 and g[3] == "stitch")
    rf = data.get("rf")
    rf_str = (
        f"{rf['file']} ({rf['rows']} rows, skipped={rf['skipped_bad']}, "
        f"csv_sync={rf['anchored_csv']}, clipped_tail={rf['clipped_tail_s']}s, unlocks={len(rf['unlock_spans'])})"
        if rf else "None"
    )
    utc_str = f"unix0={data['bin_unix0']} (from companion .csv)" if data.get("bin_unix0") is not None else "None"

    print(f"[OK] Built offline HTML5 live replay v6: {out_path.resolve()}")
    print(f"     File size   : {out_path.stat().st_size:,} bytes | Sources: {len(data['sources'])} .bin file(s)")
    print(f"     Spacecraft  : SCID {data['scid']} (0x{data['scid']:03X}) | VCID {data['vcid']}")
    print(f"     CRC-16      : {data['crc_valid']}/{data['n_frames']} valid (bad={data['crc_bad']}, resyncs={data['byte_resyncs']}, rem={data['rem_bytes']} B, tail={data['trailing_bytes']:,} B)")
    print(f"     Gaps / Sync : {len(gs)} total (fade={n_fade}, stitch={n_stitch}, max={max_gap} s) | obc_repeats={data['obc_repeats']}, mcfc_jumps={data['mcfc_jumps']}")
    print(f"     Duration    : {data['duration_s']} s ({data['duration_s']/3600:.2f} hr) | OBC {data['obc0']} -> {data['obc_end']} | Keyframes: {len(data['keyframes'])}")
    print(f"     Orbit (MF 2): {orb_str}")
    print(f"     RTN Plan    : {plan_str}")
    bwins = data.get("burn_windows") or []
    if bwins:
        print(f"     0x0077 Burns: {len(bwins)} active window(s) ({len(data['burn460'])} compacted @460 pts):")
        for idx_b, w in enumerate(bwins, 1):
            g = w.get("gauss")
            g_str = (
                f"da obs/pred={g['da_obs_m']:+.1f}/{g['da_pred_m']:+.1f}m, "
                f"|di|={g['di_obs_deg']:.5f}/{g['di_pred_deg']:.5f} deg (err={g['di_err_deg']} deg)"
                if g else "Gauss N/A"
            )
            print(f"       #{idx_b}: {w['t0']}..{w['t1']}s ({w['dur_s']}s vs plan {w['plan_dur_s']}s) | @462 ramps={w['ramps_462']}, MF0@386=+{w['u386_delta']} | {g_str}")
    else:
        print(f"     0x0077 Burns: None (0x0000 throughout) ({len(data['burn460'])} compacted @460 pts)")
    print(f"     Curves      : AttErr {len(data['att_err'])}/{data['att_err_raw_n']} pts | Q1750 {len(data['q1750'])} | @92 {len(data['f92'])} | MF15 {len(data['m15_series'])}")
    print(f"     TC Counters : @18={data['first_tc']['rx']}, @20={data['first_tc']['ex']} ({len(data['tc_events'])} step events)")
    print(f"     Reg @124..35: {ev0_str}")
    print(f"     UTC Anchor  : {utc_str}")
    print(f"     RF Level CSV: {rf_str}")
    print("=" * 84)

    if args.open:
        safe_open_browser(out_path.resolve().as_uri())


if __name__ == "__main__":
    main()