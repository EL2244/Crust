#!/usr/bin/env python3
"""The largest g at f0 = f, by search over four sets of inequalities (proofs/adaptive-mobile.md, Table 2).

Run: python3 adaptive-resharing-counts.py
"""
from math import log2
def best(ok): return max(g for g in range(200) if ok(g))
def row(T, N, f, repair=False):
    need = f + 1 if repair else T          # sound holders that must remain
    return (best(lambda g: N - g >= T), best(lambda g: N - 2*g >= need and N - g >= T),
            best(lambda g: N - g >= T and N >= f + 2*g + 1),
            best(lambda g: N - 2*g >= need and N - g >= T and N >= f + 3*g + 1))
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]: print(T, N, T - 1, row(T, N, T - 1))
print(17, 25, 8, row(17, 25, 8), 'with repair', row(17, 25, 8, True))
print('log2 of the keys drawn by 25 parties in a century of daily refreshes: %.1f' % log2(25 * 36525))
assert row(17, 25, 16) != row(17, 26, 16) and row(17, 25, 16) == (8, 4, 4, 2)   # the control moves N by one
