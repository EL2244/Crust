#!/usr/bin/env python3
"""Hosts that spend from one balance: how often all spends pass under caps, under rule (b), and under rule (b) with rounded values.
Also checks the key sets of Theorem 5(e)."""

import bisect
import math
import random

rng = random.Random(7)
ROUNDS, SIGMA = 20000, 1.5


def rule_b(values, balance):
    top, second = sorted(values, reverse=True)[:2]
    return top + (len(values) - 1) * second <= balance


def levels(k, balance, n):
    """n positive levels: half of them evenly up to balance / k, the others the largest values allowed beside those."""
    low = [balance / k * (j + 1) / ((n + 1) // 2) for j in range((n + 1) // 2)]
    high = [balance - (k - 1) * x for x in low[:-1]] + [balance]
    return sorted(low + high[len(high) - n // 2 :])


for k in (4, 16):
    balance = 2 * k * math.exp(SIGMA**2 / 2)  # twice the mean total
    rounds = []
    while len(rounds) < ROUNDS:
        v = [rng.lognormvariate(0, SIGMA) for _ in range(k)]
        if sum(v) <= balance:
            rounds.append(v)
    share = lambda test: sum(map(test, rounds)) / ROUNDS
    print(
        k,
        'hosts: caps %.3f, rule (b) %.3f'
        % (share(lambda v: max(v) <= balance / k), share(lambda v: rule_b(v, balance))),
    )
    for m in (2, 3, 4):
        L = levels(k, balance, math.comb(2 * m, m) - 1)
        fits = lambda v: max(v) <= L[-1] and rule_b([L[bisect.bisect_left(L, x)] for x in v], balance * (1 + 1e-12))
        print('   %d levels, %d keys: %.3f' % (len(L) + 1, 1 + (k - 1) * m, share(fits)))

for m in (2, 3, 4):
    W = sorted(w for w in range(1 << 2 * m) if bin(w).count('1') == m)
    ones = lambda w: {(i, w >> i) for i in range(2 * m) if w >> i & 1}
    flipped = lambda w: {(i, w >> i | 1) for i in range(2 * m) if not w >> i & 1}
    for k in (2, 3, 4, 16):
        ok = lambda x, y: max(x, y) + (k - 1) * min(x, y) <= len(W) - 1
        theta = lambda y: max(x for x in range(len(W)) if ok(x, y))
        print(
            'm',
            m,
            'k',
            k,
            'keys meet exactly on rejected pairs:',
            all(bool(ones(W[x]) & flipped(W[theta(y)])) != ok(x, y) for x in range(len(W)) for y in range(len(W))),
        )
