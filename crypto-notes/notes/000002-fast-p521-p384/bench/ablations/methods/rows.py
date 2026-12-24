#!/usr/bin/env python3
"""rows.py rows.txt > methods.csv: medians over the processes in which the baseline took at most 3% longer than in the quickest; ratios over times"""
import collections, csv, sys
from statistics import median
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how".split())
T = collections.defaultdict(list)
for cc, comparison, curve, backend, op, form, base, cycles, ns in (line.rstrip("\n").split("|") for line in open(sys.argv[1])):
    T[comparison, curve, f"{backend}; {cc}", op, form, base].append((float(cycles), float(ns)))
for key, v in T.items():
    base = [ns for _, ns in T[key[:4] + (key[5], key[5])]]
    cycles, ns, ratios = zip(*((c, x, x / b) for (c, x), b in zip(v, base) if b <= 1.03 * min(base)))
    out.writerow([*key, "loop", f"{median(cycles):.1f}", f"{median(ns):.2f}", f"{median(ratios):.3f}", f"{(max(ns) - min(ns)) / median(ns):.3f}", len(ns), "compiled C; forms by turns"])
