#!/usr/bin/env python3
"""saving.py: e of each staggered layer against the least e of the general bound with s = 2 at the same n, k, A and targets;
the query round, the margins of two cheats, and the first term of eps_gamma with s = 1; ranges over the layers."""
import sys, json; sys.path.insert(0, '../projected-quotient-testing')
from math import comb
from bounds import *
from multiprocessing import Pool
def f(line):
    p = line.split(); n, k, L, A, e, ep, cp = map(int, p[1:8]); q, t, lam = map(int, p[14:17])
    sh = Sh(n, k, L, 2, A); o = prep(sh, float(p[13]), cp - 1, cp)
    m = least(sh, lambda c: Law('long', L, c, uniform=True, refuse=False), o, float(p[11]), False, 2, 4 * k)
    assert comb(A - 1, q) * t << lam <= comb(n, q) << 64          # the query round meets its target
    one = min(log2(comb(n, k - 1 + rho)) - log2(comb(A - rho, k - 1)) - rho * L for rho in range(1, A - k + 2))   # lg Q^-rho b(rho), over all cutoffs
    return dict(one=one, n=n, k=k, L=L, A=A, e=e, ep=ep, cp=cp, q=q, lam=lam, m=m, b1=float(p[11]), b2=float(p[13]), gq=64 - log2(t))
with Pool() as P: V = P.map(f, list(open('layers.txt')), 1)
for v in V: print('n %(n)d k %(k)d lg Q %(L)d A %(A)d e %(e)d general %(m)d' % v, 'bytes saved %.0f' % ((v['m'] - v['e']) * v['L'] / 8))
print('layers', len(V), '; the query round meets its target in all')
for t, g in (('e / general', lambda v: v['e'] / v['m']), ('bytes saved', lambda v: (v['m'] - v['e']) * v['L'] / 8), ('k', lambda v: v['k']), ('lg n/k', lambda v: log2(v['n'] / v['k'])),
             ('lg Q', lambda v: v['L']), ('e/k', lambda v: v['e'] / v['k']), ('A/k', lambda v: v['A'] / v['k']), ('target', lambda v: v['lam']),
             ('bits asked: sample', lambda v: v['b1']), ('bits asked: second projection', lambda v: v['b2']), ('bits asked: points', lambda v: v['lam'] - v['gq']),
             ('grinding: sample', lambda v: v['lam'] - v['b1']), ('grinding: second projection', lambda v: v['lam'] - v['b2']), ('grinding: points', lambda v: v['gq']),
             ('bits a query over Johnson', lambda v: 2 * log2(v['n'] / (v['A'] - 1)) / log2(v['n'] / v['k'])),
             ('interpolation over the proved query bound', lambda v: v['q'] * log2((v['A'] - 1) / (v['k'] - 1))),
             ('false claim over target', lambda v: v['cp'] * v['L'] - v['b2']),
             ('one projection: least lg of the first term of eps_gamma', lambda v: v['one'])):
    x = [g(v) for v in V]; print(t, '%.3f-%.3f' % (min(x), max(x)))
U = [x for x in json.load(open('../projected-quotient-testing/layers.json')) if x['grp'] == 1]
M = [(v, x) for v in V for x in U if (x['n'], x['k'], x['L'], x['q']) == (v['n'], v['k'], v['L'], v['q'])]
print('unstaggered sets with the same n, k, Q, q: %d pairs, of %d staggered sets' % (len(M), len({id(v) for v, x in M})))
lo = sorted((1 - x['A'] / v['A'], v['q'] * log2((v['A'] - 1) / (x['A'] - 1))) for v, x in M)
print('their A is lower by', ' '.join('%.1f%%' % (100 * a) for a, b in lo)); print('worth, in bits at the queries', ' '.join('%.2f' % b for a, b in lo))
for n, k, L, A, size in ((1 << 23, 450, 23, 708, 17731), (1 << 23, 390, 24, 609, 18375), (1 << 24, 240, 24, 395, 15591)):
    v = next(v for v in V if (v['n'], v['k'], v['L'], v['A']) == (n, k, L, A)); b = log2(comb(n, k)) - log2(comb(A, k))
    print('k %d: the sketch of S1 gives %.0f and %.0f symbols; saved %.1f%% of %d bytes' % (k, 2 * b / L, 2 * b / L - k / 2, 100 * (v['m'] - v['e']) * L / 8 / size, size))
