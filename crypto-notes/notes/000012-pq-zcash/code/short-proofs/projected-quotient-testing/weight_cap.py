#!/usr/bin/env python3
"""weight_cap.py: layers with one long uniform sample, without the cap on weights: extra symbols of v needed."""
import json
from bounds import *
from multiprocessing import Pool
bits = lambda a: -(log2(a[0]) + a[1])
def f(x):
    l1 = bits(x['t1']); sh = Sh(x['n'], x['k'], x['L'], x['s'], x['A']); o = prep(sh, bits(x['tg']), x['r0'], x['cp'], 1); law = Law('long', x['L'], x['c'], uniform=True)
    b = max(-(pairs(sh, law, rho, sh.e) - 2 * bb) for rho, bb in o)
    return b - l1, ceil((l1 - b) / x['L'])
R = [x for x in json.load(open('layers.json')) if not x['wp']]
with Pool() as P: V = P.map(f, R, 4)
print(len(V), 'layers; pass without cap', sum(v[0] >= 0 for v in V), '; extra symbols needed', min(v[1] for v in V), 'to', max(v[1] for v in V), 'median', sorted(v[1] for v in V)[len(V) // 2])
