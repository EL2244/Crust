#!/usr/bin/env python3
# scaled_formats.py : the round errors of the format for 1,024 payments when k and n are multiplied by c at every level
# R, t, m and the grinding at points are kept. A payment's part of the table has 72,411 places at K = 256, with 21 blocks of rows, and 1,550 more for each further block.
from fractions import Fraction as Fr
from math import ceil, isqrt, log2
from formats import F, LAM, Q, jl, levels, lg, qerr

PLACES = lambda K: 72411 + 1550 * (ceil(2 * K / 64) - 8)
grow = PLACES(1022) / PLACES(256)
sizes = sorted(F)
print('places of a payment: %d at K = 256, %d at K = 1022, ratio %.2f' % (PLACES(256), PLACES(1022), grow))
print(
    'least ratio of k at level 0 between neighboring formats: %.2f'
    % min(F[b][0] / F[a][0] for a, b in zip(sizes, sizes[1:]))
)
top = ceil(8 * grow)
print('8192 payments at K = 1022 need c = %d' % top)
lv = levels(1024)[1]
for c in range(1, top + 1):
    d = [(R, k * c, n * c, *jl(n * c, k * c, m), t, g, m) for R, k, n, A, L, t, g, m in lv]
    X = max(4, LAM - 128 + (3 * d[0][4] - 1).bit_length())
    points, bad, other, lookups = [], [], [], 0
    for i, (R, k, n, A, L, t, g, m) in enumerate(d):
        up = Fr(d[i + 1][4] if i + 1 < len(d) else 1, Q * Q)
        points.append(g - lg(qerr(A, n, t) + up))
        bad.append(log2(isqrt((2 * m + 1) ** 14 * n**7 // (9 * 2**14 * k**3)) + 1 + 2 * L))
        variables = R + (k - 1).bit_length()
        other.append(-lg(Fr(max(1, L * (L - 1) // 2 * variables), Q * Q) if i else Fr(3 * L, Q << X)))
        lookups += n * (ceil((4 << R) * (8 if i else 1) / 88) + 1)
    assert min(*points, *other, 256 - max(bad)) >= LAM
    print(
        'c %2d: bits at points %.2f, log E %.1f, front (L %d, X %d) %.2f, zeta %.1f, log n %.2f, log lookups %.2f'
        % (c, min(points), max(bad), d[0][4], X, other[0], min(other[1:]), log2(max(x[2] for x in d)), log2(lookups))
    )
