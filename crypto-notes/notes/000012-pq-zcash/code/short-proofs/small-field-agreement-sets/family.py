#!/usr/bin/env python3
"""family.py: what Theorem 1 gains, with the protocol unchanged, on every parameter set of family 2 (the last level of a folding proof)
in ../reed-solomon-polynomial-multipliers/parameter_sets.jsonl. With and without the theorem, it takes the least Theta at which
the other rounds keep at least the bits of the last round. Dual form, c = 3, (d0, s0) = (2, 27). Floating point."""
import json, os
from math import lgamma, log, log2
from statistics import median
lb = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)
num = lambda s: eval(str(s).replace('^', '**'), {'__builtins__': {}})
def gain(s):
    n, k, w, r, k2 = (s[x] for x in ('n', 'k', 'w', 'r', 'k2')); H = s['second'][0]; mu = k // H
    assert k2 == k + 3 * mu - 1 and s['eta'] == '%d/2^64' % w and s['points'][0] == 'strata'
    strata = [x for x, m in s['points'][1:] for _ in range(m)]; t = len(strata)
    top = sum(log2(t * x) for x in strata) - log2(num(s.get('mq', 1)))
    points = lambda Th: top - t * log2(Th)
    seed = lambda A: (r + 1) * (64 - log2(w)) - lb(n, k + 2 * r + 1) + lb(A - r - 1, k + r)
    A = k + 3 * r
    while seed(A) < points(max(A, k2 + r) - 1): A += 1
    old = new = max(A, k2 + r) - 1
    for Th in range(old - 1, max(k2 + r, k2 + 5 * mu - 1) - 2, -1):
        while seed(A) < points(Th): A += 1
        n1 = A - 1; r1 = n1 - Th - 1
        io = max(0, n1 + k2 + 2 * mu - 2 * (Th + 1))
        if 2 * (Th + 1) < n1 + k + 4 * mu or r1 < io: break
        m = (Th + 1) * (r1 - io)
        zeta = max(log2(H + r), lb(3 * (Th + 1) * r1 + H + 39, 3))
        col = log2(n1 + (m + 4) * 2**(lb(m + 2, 2) + lb(n1, io) - lb(r1, io)))
        if 192 - max(zeta, col) >= points(Th): new = Th
    return mu, points(new) - points(old)
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reed-solomon-polynomial-multipliers', 'parameter_sets.jsonl')
sets = [s for s in map(json.loads, open(path)) if s['family'] == 2]
res = [gain(s) for s in sets]
for name, g in [('all', [x for _, x in res])] + [('mu = %d' % m, [x for mu, x in res if mu == m]) for m in sorted({mu for mu, _ in res})]:
    print('%s: %d sets, no gain on %d, median gain %.2f bits, largest %.2f' % (name, len(g), g.count(0), median(g), max(g)))
for s, (_, x) in zip(sets, res):
    if (s['n'], s['k'], s['w'], s['r']) in ((34816, 200, 24, 37), (131072, 448, 48, 92)): print('n = %d, k = %d: gain %.2f bits' % (s['n'], s['k'], x))
