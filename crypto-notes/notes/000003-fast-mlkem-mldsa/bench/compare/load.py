#!/usr/bin/env python3
"""load.py "CPU NAME=DIR[,DIR..]" .. writes results/load.tsv: warm ratios, split by the load on the core during the run.

A run counts as idle if our time is within 10% of warm.tsv, and as busy if it is 40% or more above it. A build needs five runs of a kind."""
import collections, csv, glob, statistics as st, sys

import report

if len(sys.argv) < 2:
    sys.exit(__doc__)

least = {tuple(r[:3]): float(r[3]) for r in list(csv.reader(open(report.DOCS + "/warm.tsv"), delimiter="\t"))[1:]}
w = report.table("load.tsv", ["cpu", "algorithm", "operation", "core", "runs", "fastest other", "its ratio"])
for cpu, dirs in (a.split("=") for a in sys.argv[1:]):
    seen = collections.defaultdict(lambda: collections.defaultdict(list))
    for f in (f for d in dirs.split(",") for f in glob.glob(d + "/*.txt")):
        for run in open(f, errors="replace").read().split("RUN ")[1:]:
            t = {tuple(p[2:5]): float(p[5]) for p in map(str.split, run.split("\n")) if p[:2] == ["T", "warm"] and len(p) == 7}
            for a, l in {(k[0], k[2]) for k in t if k[2] != "ours"}:
                for cell, ops in report.CELLS[a[0]]:
                    x, y = ([t[a, o, n] for o in ops if (a, o, n) in t] for n in ("ours", l))
                    if x and y and (k := (cpu, report.ALGS[a], cell)) in least:
                        load = min(x) / least[k]
                        seen[k, "idle" if load <= 1.1 else "busy" if load >= 1.4 else ""][l].append(min(y) / min(x))
    for k, core in ((k, c) for k in least for c in ("idle", "busy")):
        med = {l: st.median(v) for l, v in seen[k, core].items() if len(v) >= 5 and "@" not in l}
        if med and k[2] != "keygen and decaps":
            b = min(med, key=med.get)
            w.writerow([*k, core, len(seen[k, core][b]), next(l[2] for l in report.LIBS if b.startswith(l[0])), f"{med[b]:.3f}"])
