#!/usr/bin/env python3
"""summary.py raw.txt PROCESSOR FUNCTION > ../../data/12-null.json : histogram of single calls, and races of a build against its own copy."""
import json, sys
from statistics import median, mean
procs = [[list(map(int, l.split())) for l in p.split("\n")[1:] if l] for p in open(sys.argv[1]).read().split("#")[1:]]
alone = sorted(r[2] for p in procs for r in p)[len(procs[0]) // 100]
tick = sorted(r[4] for p in procs for r in p); tick = 8000 / tick[len(tick) // 10]       # cycles a tick
state = lambda r: "alone" if max(r[2:4]) < 1.08 * alone else "shared" if min(r[2:4]) >= 1.25 * alone else "mixed"
hist = {"alone": {}, "shared": {}, "mixed": {}}
for p in procs:
    for r in p:
        for t in r[:2]:
            b = min(int(t * tick / 1000), 120); h = hist[state(r)]; h[b] = h.get(b, 0) + 1
def races(n, paired, quiet, within):   # within: the median of the pairs' ratios; else the ratio of two medians
    out = []
    for p in procs:
        q = [r for r in p if state(r) == "alone"] if quiet else p; step = n if paired else 2 * n
        for i in range(0, len(q) - step + 1, step):
            b = q[i:i + n] if paired else q[i + n:i + 2 * n]
            out.append(median(r[1] / r[0] for r in b) if within else median(r[1] for r in b) / median(r[0] for r in q[i:i + n]))
    return sorted(out)
def best(v, N):   # median of the least of N independent races
    return v[min(len(v) - 1, int(len(v) * (1 - .5 ** (1 / N))))]
J = {"apart": races(20, False, False, False), "turns, two medians": races(20, True, False, False), "turns": races(20, True, False, True),
     "turns200": races(200, True, False, True), "quiet": races(20, True, True, True), "quiet200": races(200, True, True, True)}
Ns = [1, 2, 3, 5, 10, 20, 30, 50, 100, 200, 300, 500, 1000]
per = [median(r[1] / r[0] for r in q) for q in ([r for r in p if state(r) == "alone"] for p in procs) if len(q) >= 500]
calls = lambda s: [t * tick for p in procs for r in p if s in (None, state(r)) for t in r[:2]]
json.dump({"processor": sys.argv[2], "function": sys.argv[3], "processes": len(procs), "pairs": sum(map(len, procs)), "probe_alone_cycles": round(alone * tick),
           "median": {s: round(median(calls(s))) for s in hist}, "median_all": round(median(calls(None))), "mean_all": round(mean(calls(None))),
           "share": {s: round(len(calls(s)) / len(calls(None)), 4) for s in hist}, "hist": {s: sorted(h.items()) for s, h in hist.items()},
           "N": Ns, "races": {k: len(v) for k, v in J.items()},
           "best": {k: [round(best(v, N), 5) if N <= len(v) / 3 else None for N in Ns] for k, v in J.items()},
           "off_by_3_percent": {k: round(sum(abs(x - 1) > .03 for x in v) / len(v), 4) for k, v in J.items()},
           "per_process": [round(x, 5) for x in sorted(per)]}, sys.stdout)
