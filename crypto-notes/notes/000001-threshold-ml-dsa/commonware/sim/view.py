#!/usr/bin/env python3
"""Prints one line for each cell of the rows on standard input."""
import json
import sys

KEYS = ["n", "block", "regions", "mbit", "cores", "relay", "fault", "clock", "library", "spread", "liars", "window", "idle-from-ms", "loss-ppm", "slow-ms"]
SHOWN = [
    ("rate", "block-rate", 1), ("final", "finality", 1), ("p99", "finality-p99", 1), ("gap", "longest-gap", 1),
    ("empty", "empty-views", 1), ("cpu", "chain-cpu-block", 1), ("kB", "chain-bytes-block", 1e3),
    ("votes", "chain-bytes-block-votes", 1e3), ("certs", "chain-bytes-block-certificates", 1e3),
    ("fetch", "chain-bytes-block-resolver", 1e3), ("fill", "chain-bytes-block-backfill", 1e3),
    ("side", "chain-bytes-block-service", 1e3), ("lag", "service-lag", 1), ("late", "link-lateness", 1),
    ("join", "join-time", 1), ("height", "join-blocks", 1), ("read", "join-bytes", 1e6), ("past", "join-bytes-backfill", 1e6),
    ("x-rate", "chain-rate", 1), ("x-final", "chain-latency", 1), ("x-kB", "chain-bytes", 1), ("x-cpu", "chain-cpu", 1),
]

cells = {}
for line in sys.stdin:
    if not line.startswith('{"design"'):
        print(line.rstrip()[:300])
        continue
    row = json.loads(line)
    key = " ".join([row["design"]] + [str(row["setting"][k]) for k in KEYS if k in row["setting"]])
    cells.setdefault(key, {})[row["what"]] = row["value"]
for key, cell in cells.items():
    print(key, "|", " ".join(f"{name} {cell[what] / unit:.4g}" for name, what, unit in SHOWN if what in cell))
