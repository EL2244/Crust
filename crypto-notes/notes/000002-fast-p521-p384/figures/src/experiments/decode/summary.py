#!/usr/bin/env python3
"""summary.py NAME FILES..: per width and loop size, the median with the core alone, and the 2% quantile and the median with the SMT sibling thread awake.
Prints the header and the rows of ../../data/11-decode.csv; a cell without samples is empty."""
import sys, collections
rows = [l.split() for f in sys.argv[2:] for l in open(f)]
rows = [r for r in rows if len(r) == 5 and 300 < float(r[3]) < 20000 and 300 < float(r[4]) < 20000]
w = sorted(float(r[3]) for r in rows); best = w[len(w) // 50]      # the window probe with the core alone
T = collections.defaultdict(lambda: ([], []))
for b, s, c, w0, w1 in rows:
    w0, w1 = float(w0) / best, float(w1) / best
    if max(w0, w1) < 1.12 and min(w0, w1) > .9: T[int(b), int(s)][0].append(float(c))
    elif min(w0, w1) > 1.4: T[int(b), int(s)][1].append(float(c))
q = lambda v, p: round(sorted(v)[int(p * (len(v) - 1))], 3) if v else ""
print("processor,bits,loop_bytes,n_alone,cycles_alone_median,n_shared,cycles_shared_q02,cycles_shared_median")
for k in sorted(T):
    a, b = T[k]; print(sys.argv[1], *k, len(a), q(a, .5), len(b), q(b, .02), q(b, .5), sep=",")
