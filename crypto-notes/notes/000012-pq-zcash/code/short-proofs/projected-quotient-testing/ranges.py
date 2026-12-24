#!/usr/bin/env python3
"""ranges.py: forced against proved sample counts, the interpolation margin, the ratio to the Johnson radius and the ranges of each group, with the bits asked of each round before grinding."""
import json
from bounds import *
from math import comb
n, k, A = 2**24, 256, 360; x = log2(comb(n, A)) + 32 * (k - A) + (n - A) * log2(1 - 2.0**-32); print('cited list: bits %.0f, samples forced' % x, ceil(x / 128))
sh = Sh(n, k, 32, 2, A); print('samples proved', least(sh, lambda l: Law('strata', 32, 4, l, 128 - log2(l) - 1e-6, 141, True), prep(sh, 132, 4, 8), 132, False, 20, 200))
L = json.load(open('layers.json')); bits = lambda t: -(log2(t[0]) + t[1]); rg = lambda v: '%.2f-%.2f' % (min(v), max(v))
print('interpolation over the proved query bound', rg([x['q'] * log2((x['A'] - 1) / (x['k'] - 1)) for x in L]))
print('bits a query over Johnson', rg([2 * log2(x['n'] / (x['A'] - 1)) / log2(x['n'] / x['k']) for x in L]))
w = [x for x in L if x['qk'] == 'iid' and x['st'][0] > x['n']]
print('sets that reject points outside the domain', len(w), 'bits of search', rg([x['q'] * log2(x['st'][0] / x['n']) for x in w]))
for g in range(1, 5):
    v = [x for x in L if x['grp'] == g]
    print('group', g, 'layers', len(v), *('%s %s' % (t, rg([f(x) for x in v])) for t, f in (('k', lambda x: x['k']), ('lg n/k', lambda x: log2(x['n'] / x['k'])), ('lg Q', lambda x: x['L']), ('e/k', lambda x: x['c'] * x['l'] / x['k']), ('A/k', lambda x: x['A'] / x['k']),
          ('bits asked: sample', lambda x: bits(x['t1'])), ('projection', lambda x: bits(x['tg'])), ('points', lambda x: bits(x['tq'])))))
