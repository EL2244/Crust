#!/usr/bin/env python3
"""Figures of Sections E to I that depend on both query budgets, or on fifty years of honest work. All are log2 unless marked."""

import os
from math import ceil, log2, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
PROFILES = ('P1', 2.0**-128, 2.0**-256, (0, 32, 60)), ('P2', 2.0**-256, 2.0**-384, (0, 60, 100))
BLOCKS = 50 * 365.25 * 86400 / 75  # blocks in fifty years
UNIT = 30e-9  # seconds in one step of work


def root(f):
    """The log2 of the x at which the increasing function f reaches 1/2."""
    lo, hi = 0, 250
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2**mid) > 0.5 else (mid, hi)
    return lo


def first(T, C, e, p):
    """The bound of Theorem 2 for T > 0, with p' = p."""
    t = T + C
    inner = T * sqrt(2 * e + 4 * e * e + 3 * t * p) + sqrt(C * e) + C * sqrt(2 * t * p)
    return 8 / 9 * (1 + t * p) ** 2 * t**3 * p + inner**2


def second(T, C, e, p):
    """The second bound of Section E."""
    t = T + C
    a, b = T * sqrt(3 * (e + t * p)), sqrt(C * e)
    return (a + 2 * sqrt(a * b) + 4.24 * b + sqrt(C * t * p + 2 * sqrt(C * T * t * p))) ** 2


def total(T, h):
    """The quantum total of Section F in P1, with h steps of honest work and extraction."""
    return (10 * (T + h) ** 2 + 2 * T * T) * 2.0**-128


print('classical queries C at which a bound reaches 1/2, beside T quantum ones')
print(f'  terms in p for T far below C: {8 / 9 + 2:.1f} C^3 p')
for name, e, p, ts in PROFILES:
    for t in ts:
        one, two = (root(lambda C: f(2**t, C, e, p)) for f in (first, second))
        print(f'  {name}  log T {t:3}  first bound {one:.1f}  second bound {two:.1f}')

print(f'blocks in fifty years {log2(BLOCKS):.1f}; wallet proofs at 7,500 a block {log2(7500 * BLOCKS):.1f}')
rows = [f for f in map(str.split, open(os.path.join(HERE, 'least_blocks.out'))) if f[0] == 'base' and f[3:4] == ['K']]
val = lambda f, k: float(f[f.index(k) + 1])
hashed = [val(f, 'TB') / val(f, 'K') * BLOCKS * 1e12 for f in rows if f[2] == '35']
print(
    f'bytes of columns hashed in fifty years, main case: {log2(min(hashed)):.1f} to {log2(max(hashed)):.1f},'
    f' or {min(hashed) / 1e18:.1f} to {max(hashed) / 1e18:.1f} million TB'
)
state = max(val(f, 'state') for f in rows) * 1e9
print(f'positions of level 0, at 32 bytes of hash state each: at most {log2(state / 32):.1f}')
print(f'bits to name a vertex of its tree: {ceil(log2(2 * state / 32))}')

work = 2**59.3  # the sealers' work in fifty years at the middle budget
print('total of Section F: steps h, value at T = 0, log T at 1/2')
wallets = 7500 * BLOCKS * 0.18 / UNIT
for name, h in (
    ('u = sealers', 2 * work),
    ('u = 2 x sealers', 3 * work),
    (f'u = sealers, with wallets ({log2(wallets):.1f})', 2 * work + wallets),
):
    print(f'  {name}: {log2(h):.1f}  {total(0, h):.2f}  {root(lambda T: total(T, h)):.1f}')
print(f'  vacuous from u = {sqrt(0.5 / total(0, work)) - 1:.1f} x sealers')
