#!/usr/bin/env python3
"""hashed_example.py: the running example in the non-interactive form (section 4) and against quantum queries (section 1)."""

from math import ceil, log2

n, k, A, t, mu, r0, c, L, grinding = 230685, 414, 729, 13, 18, 3, 4, 32, 20
column = log2(n / (A - 1))


def half(bound):
    """log2 of the number of queries at which the bound reaches 1/2."""
    lo, hi = 0.0, 200.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(mid) < 0.5 else (lo, mid)
    return lo


for target in (128, 132):
    x = half(lambda x: 2 ** (x - target) + 3 * 2 ** (2 * x - 257))
    first, second = 2 ** (x - target), 3 * 2 ** (2 * x - 257)
    print('%d bits per round, 256-bit labels: 1/2 at 2^%.2f queries, terms %.2f and %.2f' % (target, x, first, second))
print('%d independent points: %.4f bits, needed %d' % (t, t * column, 128 - grinding))
print('32-bit numbers modulo n cost %.5f bits' % (t * log2(n * -(-(2**32) // n) / 2**32)))
print('18-bit values, failing at n or more, supply %.3f bits of grinding' % (t * log2(2**18 / n)))
print('quantum queries: 6 T^2 2^-128 reaches 1/2 at T = 2^%.2f' % half(lambda x: 6 * 2 ** (2 * x - 128)))
print('columns for 256 bits at the same A and grinding:', ceil((256 - grinding) / column))
print('bits of the fold before grinding: %.2f' % (c * L - log2(k // mu - 1 + r0)))
print('bits of the last term of the projection at s = 1, apart from pr_0:', L * min(r0 + 1, c))
