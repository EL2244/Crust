#!/usr/bin/env python3
"""published_bounds.py: what published proximity gaps guarantee for the two last levels of Section 8, with the protocol unchanged.

The figure is the weaker of two rounds, seeds and points, in bits. One pair of 64-bit seeds is used, so the seeds err with
probability (E_1 + E_(w-1))/Q, where E_d counts the bad values of a combination of degree d (Lemma 6 of folded-tower-openings).
Unique decoding has E_d = nd. Up to the Johnson bound, E_d is the count of johnson-correlated-agreement, part 1, for the best
certificate (m, B, H) with m <= 3 and B <= 12."""
from math import log2
Q = 2**64

def bad_values(n, D, A, d):
    best = float('inf')
    for m in (1, 2, 3):
        for B in range(1, 13):
            ok = lambda H: (sum(max(m * A - D * j, 0) * max(H + 1 - d * j, 0) for j in range(B + 1))
                            > n * sum((m - j) * max(H + 1 - d * j, 0) for j in range(m)))
            lo, H = 0, 2**24
            if not ok(H): continue
            while lo < H:
                mid = (lo + H) // 2
                if ok(mid): H = mid
                else: lo = mid + 1
            best = min(best, (2 * B - 1) * H + (n - D) / (A - D) * (d * B + H * (1 + 4 * D * B)) + d * (n - D - 1) * B)
    return best

for name, n, k, w, r, t, g in (('set 1', 34816, 200, 24, 37, 17, 18), ('set 2', 131072, 448, 48, 92, 16, 14)):
    N = k + r
    points = lambda A: g - log2(((A - 1) / n)**t + t / Q**3)
    seeds = lambda A: log2(Q) - log2(bad_values(n, N - 1, A, 1) + bad_values(n, N - 1, A, w - 1))
    A = (n + N) // 2 + 1
    print('%s unique decoding: A %d, seeds %.1f, points %.1f' % (name, A, log2(Q / (n * w)), points(A)))
    A = max(range(n // 5, n // 2, n // 2000), key=lambda A: min(seeds(A), points(A)))
    print('%s Johnson:         A %d, seeds %.1f, points %.1f' % (name, A, seeds(A), points(A)))
