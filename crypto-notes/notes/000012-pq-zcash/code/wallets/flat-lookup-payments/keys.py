#!/usr/bin/env python3
"""How addresses of a seed of kind 1 share KEM keys (Section 4)."""

import math, random

q = 4096  # keys of a seed
AVOID = 16  # draws that avoid the keys in the cache; the next draw is taken as it comes

shared = lambda m: 1 - math.prod(1 - i / q for i in range(m))
print('no memory: some two of 75 addresses share a key with probability %.2f' % shared(75))
print('no memory: one of 365 addresses shares its key with probability %.3f' % (1 - (1 - 1 / q) ** 364))
print('no memory: %d requests collect %.3f of the keys' % (q, 1 - (1 - 1 / q) ** q))


def collected(requests):
    """The distribution of the number of distinct keys issued, when a key repeats only if all AVOID + 1 draws are in the cache."""
    p = [1.0] + [0.0] * q
    for n in range(requests):
        for c in range(min(n, q), -1, -1):
            if p[c] and c < q:
                new = p[c] * (1 - (c / q) ** (AVOID + 1))
                p[c + 1] += new
                p[c] -= new
    return p


for m in (q, q + q // 16, q + q // 4):
    p = collected(m)
    print(
        'with a cache: %d requests collect %.3f of the keys, and the next address has a collected key with probability %.2f'
        % (m, sum(c * x for c, x in enumerate(p)) / q, sum((c / q) ** (AVOID + 1) * x for c, x in enumerate(p)))
    )

random.seed(1)  # the rule itself, as a check
total, runs = 0, 20
for _ in range(runs):
    cache = set()
    for _ in range(q):
        for draw in range(AVOID + 1):
            k = random.randrange(q)
            if k not in cache:
                break
        cache.add(k)
    total += len(cache)
print('with a cache, %d runs of the rule: %d requests collect %.3f of the keys' % (runs, q, total / runs / q))
