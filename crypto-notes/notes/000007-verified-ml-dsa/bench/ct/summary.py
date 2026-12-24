#!/usr/bin/env python3
"""summary.py: per processor and kind of operation in results/cells.csv, how many passed and the median and largest detection limit in cycles."""
import csv, os, statistics

rows = [r for r in csv.DictReader(open(os.path.dirname(os.path.abspath(__file__)) + "/results/cells.csv")) if r["switch"] == "none" and r["lib"] != "plain"]
KINDS = ("procedures under 15,000 cycles", "longer procedures", "one attempt", "entries and shell")
kind = lambda r: KINDS[3 if r["op"].removeprefix("shell_") in ("keygen", "sign", "quick") else 2 if r["op"].startswith("qui") else float(r["cycles"]) >= 15000]
short = lambda v: f"{v:.2g}" if v < 10 else f"{v:.0f}"
for title, libs in ("binaries", ("binary",)), ("C by gcc and clang", ("gcc", "clang")):
    print(f"| {title} | passed | " + " | ".join(KINDS) + " |\n|---|--:|--:|--:|--:|--:|")
    for p in dict.fromkeys(r["processor"] for r in rows if r["lib"] in libs):
        mine = [r for r in rows if r["processor"] == p and r["lib"] in libs]
        passed = [r for r in mine if r["verdict"].startswith("pass")]
        limits = [[float(r["limit_shift"]) for r in passed if kind(r) == k] for k in KINDS]
        print(f"| {p} | {len(passed)} of {len(mine)} | " + " | ".join(f"{short(statistics.median(x))}, {short(max(x))}" if x else "" for x in limits) + " |")
    print()
