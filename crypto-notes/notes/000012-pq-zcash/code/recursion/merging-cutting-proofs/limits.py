# The figures of Section 5: the extractor's time by setting, and the terms that stop the bound short of 128 bits.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import *

A = six()
print('log2 of T and of the bound on T_L, at 62 bytes, with the best parameters of Read and T rounded down')
for lab, nd, kw, goal in (
    ('setting 1', A[1:2], dict(own=1), 0.5),
    ('setting 2', A, {}, 0.5),
    ('setting 3', A, dict(use=64, seal=1), 0.5),
    ('setting 4', A, dict(use=62, seal=1), 0.5),
    ('setting 6', A, dict(use=62, seal=1), 2.0**-20),
):
    b = best(nd, 62, goal=goal, **kw)
    T = int(10 * b[0]) / 10
    p = {}
    err(2.0**T, nd, 62, *b[1:], 8190, 64, parts=p, **kw)
    print('  ', lab, T, '%.1f' % (2 * T + max(p[n['nm']]['XL'] for n in nd)))
print('log2 of W, and of the birthday cost at 62 bytes: %.1f %d' % (lg(wf(64)), 4 * 62))
print('1.5 T^2 / 2^256 reaches 1/2 at %.1f' % ((256 - lg(3)) / 2))
kap = lambda t: 2.0 ** (t - 120) + 2.0 ** (2 * t - 249) + 2.0 ** (2 * t - 255)
print('kappa reaches 1/2 at %.2f' % max(x / 100 for x in range(10000, 12800) if kap(x / 100) <= 0.5))
print('last rounds, error bits with grinding:', [(n['nm'], round(n['e'][-1] + n['b'][-1], 2)) for n in A + PAY])
