# Product counts at capacity 256, 2^c=1024, 171 seeded groups (estimates; KxB = 8, KxK = 27 products in B), for set 1
# against the baseline (multipliers)
from math import log2

n, G, M, u = 1024, 171, 1365, 16384
f = n // 2 * 10
for s, t in ((854, 60),):
    print('s', s, 't', t)
    kb = 2 * f + (2 * f + n) + f + f + t * s
    kk = s + 2 * n + 2 * n
    print(
        'Check a group',
        kb,
        kk,
        'all, in B %.3g' % (G * (8 * kb + 27 * kk)),
        'multipliers %.3g' % (62 * 1366 * 1680 * 2),
        'plain K %.3g' % (t * s * G),
        '+beta_j %.3g' % (t * (2 * (2 * f + n) + 2 * n)),
    )
    tr = 2 * f + 2 * f + (2 * f + n) + f + 2 * f + (2 * f + n) + f + f
    print(
        'validator: transforms',
        tr,
        'folds M, rem, gam',
        3 * t * s,
        'KxK',
        28 * s + 6 * n,
        34 * s + 6 * n,
        'sum',
        tr + 3 * t * s + 28 * s + 6 * n,
        tr + 3 * t * s + 34 * s + 6 * n,
        'multipliers',
        62 * 1680 + 25 * 1680,
    )
    w = 1366 * (8 * 11 * 1024 * 2 + 2 * u)
    N = G * (16 * f * 8 + 27 * u) + G * (27 * 2 * n + 8 * (2 * f + n) + 64 * s) + (M + 8) * (16 * f + u)
    print('wallet multipliers %.3g modulus %.3g ratio %.2f; schoolbook mod adds %.3g' % (w, N, N / w, 27 * 13312 * s))
    print(
        'closer column products',
        62 * 1368,
        t * (1366 + 172),
        'plain tests',
        64 * f + s * s,
        'bytes of challenges',
        48 * s,
        'multipliers',
        16 * 1680,
    )

# the decoder of Theorem 2 at set 1: all columns tested point by point; for each row, schoolbook interpolation on A
# columns, Euclid's algorithm with cofactors for e' steps, and a division
rows, A, k, s = M + 8, 18190, 13312, 854
e = (A - k - 1) // 2
parts = (65536 * (G * 2 * s * 8 + rows * n), rows * A * A, rows * e * 2 * (A + e), rows * (k + e) * e)
print(
    'decoder, lg products in B: tests %.1f interpolation %.1f Euclid %.1f division %.1f all %.1f'
    % (*map(log2, parts), log2(sum(parts)))
)
