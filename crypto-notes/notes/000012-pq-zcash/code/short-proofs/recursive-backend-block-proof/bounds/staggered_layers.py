#!/usr/bin/env python3
"""Lists the distinct staggered layers of all shapes, as input lines for the certificate of the staggered test.

A line is: index, n, k, L, a, t, kappa * D, D, and the bits asked of each error before grinding, which are
the shape's target plus 0.1 (132.1, or 128.1) less the layer's grinding on the sample, the first projection and the second projection.
With the argument "names", prints which shapes use each line.
"""
import glob
import math
import os
import sys

seen = {}
for path in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../shapes/*.txt"))):
    layers = [dict(x.split("=") for x in l.split() if "=" in x) for l in open(path) if l.startswith("layer")]
    target = int(next(l for l in open(path) if l.startswith("lam=")).split()[0][4:]) + 0.1
    for i, d in enumerate(layers):
        if d.get("sp") != "1":
            continue
        depth, trees = map(int, (d["dep"] + "x1").split("x")[:2])
        n = trees * (2 if i == len(layers) - 1 else 5) ** depth
        need = lambda t: round(target - (64 - math.log2(int(d[t]))), 2)
        row = (n, int(d["k"]), int(d["L"]), int(d["a"]), int(d["t"]), int(d["k2"]) * int(d["D"]), int(d["D"]),
               need("thrpin"), need("thrpin"), need("thrgam"))
        seen.setdefault(row, []).append(os.path.basename(path)[:-4] + (":last" if i == len(layers) - 1 else ":hidden"))
for i, (row, names) in enumerate(seen.items()):
    print(i, *(names if len(sys.argv) > 1 else row))
