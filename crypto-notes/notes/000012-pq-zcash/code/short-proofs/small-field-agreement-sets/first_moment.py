#!/usr/bin/env python3
"""first_moment.py: points a cheater passes by linear algebra (k2-c) and by the first-moment estimate
(largest count whose mean is above the error of the round of zeta or the target)."""

from math import comb, log2


def top(a, base, b, allow):
    x = 0
    while base + x < a and log2(comb(a, base + x + 1)) + allow >= b * (x + 1):
        x += 1
    return base + x


# n, k, t, mu, c, bits of B, bits of K, grinding, rho, e of the short multipliers, allowed error in bits
for i, (n, k, t, mu, c, B, Q, g, rho, e, al) in enumerate(
    (
        (230685, 414, 13, 18, 4, 32, 64, 20, 106, 63, 121),
        (34816, 200, 17, 8, 3, 64, 64, 18, 38, 27, 132),
        (131072, 448, 16, 16, 3, 64, 64, 14, 93, 62, 132),
    ),
    1,
):
    for tag, N, k2 in (
        ('dual form', k + rho - 1, k + c * mu - 1),
        ('product form, short multipliers', k + e - 1, k + (c - 1) * mu),
    ):
        print(
            'shape',
            i,
            tag,
            'k2-c',
            k2 - c,
            'bits %.2f' % (g + t * log2(n / (k2 - c))),
            'first moment',
            top(top(n, N, Q, 0), k2 - c, B, al),
        )
