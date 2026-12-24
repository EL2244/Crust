#!/usr/bin/env python3
"""turns.py FILE..: the lines that processes have printed through turns.h as rows of results/MACHINE/*.csv: medians over
the processes, and under spread the range of the ratio (of the time, in a base's own row) relative to its median."""
import csv, sys
from statistics import median
rows = {}
for path in sys.argv[1:]:
    for *key, cycles, ns, ratio, how in csv.reader(l for l in open(path) if l[0] != "#"):
        rows.setdefault((*key, how), []).append((float(cycles), float(ns), float(ratio)))
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how".split())
for (*key, how), v in rows.items():
    cycles, ns, ratio = zip(*v)
    scatter = ns if key[4] == key[5] else ratio
    out.writerow([*key, f"{median(cycles):.{2 if median(cycles) < 20 else median(cycles) < 1000:d}f}", f"{median(ns):.{1 + (median(ns) < 20)}f}", f"{median(ratio):.3f}",
                  f"{(max(scatter) - min(scatter)) / (median(scatter) or 1):.3f}", len(v), how])
