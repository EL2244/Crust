#!/usr/bin/env python3
"""options.py: options 1 and 4 to 7 of Section 8. From the chosen e, r and A it checks the hypotheses and computes
the threshold Theta, the bits of each round and the change in bytes. Exact fractions."""

from math import comb, log2
from fractions import Fraction as Fr


def bits(x):
    x = Fr(x)
    return log2(x.denominator) - log2(x.numerator)


# n, k, w, t, mu, c, bits of B, grinding
SHAPES = {
    1: (230685, 414, 211, 13, 18, 4, 32, 20),
    2: (34816, 200, 24, 17, 8, 3, 64, 18),
    3: (131072, 448, 48, 16, 16, 3, 64, 14),
}
# option: seeds, form, bits of K, and (e, r, A) for each shape
OPTS = {
    1: ('powers', 'dual', 64, ((106, 105, 729), (38, 37, 325), (93, 92, 765))),
    4: ('powers', 'dual', 64, ((71, 107, 592), (29, 40, 269), (68, 98, 614))),
    5: ('quadratic', 'dual', 64, ((63, 95, 580), (27, 37, 264), (63, 90, 601))),
    6: ('quadratic', 'product', 64, ((63, 96, 573), (27, 36, 273), (62, 88, 625))),
    7: ('cubic', 'product', 32, ((118, 234, 768), (49, 83, 367), (113, 203, 855))),
}
for i, (n, k, w0, t, mu, c, lB, grind) in SHAPES.items():
    for opt, (seeds, form, lK, choice) in OPTS.items():
        e, r, A = choice[i - 1]
        Q = 2**lK
        H = k // mu
        # shape 1 has an offset, or two mask rows in its place
        masks = 0 if i > 1 else 1 if opt == 1 else 2
        # rows over B are split into rows over a smaller K
        w = w0 * max(1, lB // lK) + (2 if masks == 2 else 0)
        assert e <= r + 1 < 2 * e and A >= k + e + r and (opt > 1 or A >= k + 3 * r) and e - 1 <= k - t
        p = {
            'powers': lambda v: Fr(w, Q) ** v,
            'quadratic': lambda v: Fr(Q + w, Q) ** e * Fr(w ** (v - e), Q**v),
            'cubic': lambda v: Fr(Q + w, Q) ** e / Q**v,
        }[seeds]
        b = lambda d, v: Fr(comb(n, d + v), comb(A - v, d))
        seed = b(k + e - 1, r + 1) * p(r + 1) + sum(b(k + o, 2 * o + 1) * p(e + o) for o in range(r - e + 1))
        k2 = k + c * mu - 1 if form == 'dual' else k + (c - 1) * mu
        F0 = 2**128 - 2**64 if i == 1 else 2**192 - 2**128
        if c == 3 and form == 'product':  # Theorem 1, with (d0, s0) = (2, 27)
            Th = max(k2 + r, k2 + 4 * mu, (A + k + 4 * mu) // 2) - 1
            L = lambda s: comb(3 * (Th + 1) * (A - 2 - Th) + s + 3, 3)
            rest = 'zeta %.2f columns %.2f' % (bits(Fr(max(H + r, L(H + 9 + 27)), F0)), bits(Fr(L(0), 2**192)))
        else:  # short sets are conceded
            Th = max(A, k2 + r) - 1
            rest = 'zeta %.2f' % bits(Fr(H + r - 1, F0))
        size = ((k + e - 1) * lK + k2 * lB + masks * t * lK) // 8
        if opt == 1:
            base = size
        print(
            'shape %d option %d: e %d r %d A %d Theta %d bytes %+d; bits: points %.2f seed %.2f %s'
            % (i, opt, e, r, A, Th, size - base, grind + t * log2(n / Th), bits(seed), rest)
        )
