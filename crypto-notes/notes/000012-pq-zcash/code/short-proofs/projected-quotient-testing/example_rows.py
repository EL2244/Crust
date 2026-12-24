#!/usr/bin/env python3
"""example_rows.py: the three rows of the running example (closed form in rationals; one long sample with powers; short samples)."""

from bounds import *
from math import comb
from fractions import Fraction as Fr

n, k, w, L, A, c, mu = 230685, 414, 211, 32, 729, 4, 18
Q = 2**L
d = k - 1
q = 13 * (4 * w + 32 * (ceil(log2(n / 13)) + 1))
by = lambda e, s: q + 4 * (e + c * (k // mu) + c * (mu - 1) + s * d)
b = lambda v: Fr(comb(n, d + v), comb(A - v, d))
lg = lambda x: log2(x.numerator) - log2(x.denominator)
for g in (0, 3):
    for r in (69, 70, 71):
        ep = Fr(1, 2 ** (128 - g + 1)) * Fr(99, 100)
        eg = b(r + 1) / Q ** (2 * r + 2) + 2 * ep + Fr(13, 10) / Q ** (2 * c)
        for e in (240, 241, 242):
            Ko = Q**e - 2 * Q ** (e // 2)
            e1 = Fr(k + 2 * r, Ko) * (7 * (r + 1) / ep * Fr(comb(n, k), comb(A, k))) ** 2 + 2 * (r + 1) * b(r + 2) / (
                ep * Q**e
            )
            print(
                'closed form, grinding',
                g,
                'r',
                r,
                'e',
                e,
                'eps1 %.1f eps_gamma %.2f' % (lg(e1), lg(eg)),
                'bytes',
                by(e, 2),
            )
sh = Sh(n, k, L, 1, A)
o = prep(sh, 125, 3, 4)
for nm, mk in (
    ('uniform', lambda e: Law('long', L, e, uniform=True, refuse=False)),
    ('powers', lambda e: Law('long', L, e, wp=w, refuse=False)),
):
    for e in (352, 353, 354, 355):
        print('long sample s=1', nm, e, ['%.1f' % x for x in eps1(sh, mk(e), o, False)], by(e, 1))
for nm, t2, mk in (
    ('classes unpacked general', False, lambda l: Law('strata', L, c, l, L * c - log2(l + 1), w)),
    ('classes unpacked stepwise', True, lambda l: Law('strata', L, c, l, L * c - log2(l + 1), w)),
    ('one set packed stepwise', True, lambda l: Law('iid', L, c, l, None, 53, True)),
    ('classes packed stepwise', True, lambda l: Law('strata', L, c, l, L * c - log2(l + 1), 53, True)),
):
    l = least(sh, mk, o, 128, t2, 2, 600)
    print(nm, l, ['%.1f' % x for x in eps1(sh, mk(l), o, t2)], by(c * l, 1))
print(
    'list ratio, bits %.0f; Johnson A %.0f, bits a query %.2f; at A=729 %.2f; columns %d bytes'
    % (lg(Fr(comb(n, k), comb(A, k))), (n * k) ** 0.5, log2(n / k) / 2, log2(n / (A - 1)), q)
)
print(
    'quotient over K at e=354: %d bytes; one projection %d bytes; data %d bytes, table %d bytes'
    % (4 * 354 * d, 4 * d, 4 * w * k, 4 * w * n)
)
print(
    'randomness in the sample, bytes: uniform',
    4 * 242 * (w + 1),
    'powers',
    4 * 354 * 2,
    '73 short',
    16 * 73 * 2,
    '; products in the 128-bit field for 73 samples at 13 points',
    73 * 13 * w,
)
