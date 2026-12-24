#!/usr/bin/env python3
"""Least density of non-zero columns when two scalars are recoded jointly with digits (i, j) from a set.
The cheapest recoding is a dynamic program over the carries; its vector of costs, less the minimum, is a state that is
remembered with its moves. The density is the growth of the minimum over ten million random bit positions."""
import random
def box(m): return {(i, j) for i in range(-m, m + 1) for j in range(-m, m + 1) if i % 2 or j % 2}
def without(s, *kinds): return {d for d in s if tuple(sorted(map(abs, d))) not in kinds}
SETS = [("digits to 1", box(1)), ("digits to 2", box(2)), ("to 3, without (2, 3)", without(box(3), (2, 3))),
        ("digits to 3", box(3)), ("digits to 4", box(4)), ("digits to 5", box(5))]
def density(digits):
    by = {}
    for i, j in digits | {(0, 0)}: by.setdefault((i & 1, j & 1), []).append((i, j))
    def step(state, x, y):
        new = {}
        for (a, b), c in state:
            a += x; b += y
            for i, j in by[a & 1, b & 1]:
                k = ((a - i) >> 1, (b - j) >> 1); w = c + ((i, j) != (0, 0))
                if new.get(k, w + 1) > w: new[k] = w
        m = min(new.values())
        return tuple(sorted((k, w - m) for k, w in new.items())), m
    rnd = random.Random(1); state = (((0, 0), 0),); seen = {}; total = 0
    for _ in range(BITS):
        key = (state, rnd.getrandbits(2))
        if key not in seen: seen[key] = step(state, key[1] & 1, key[1] >> 1)
        state, m = seen[key]; total += m
    return total / BITS
BITS = 10**7
for name, s in SETS:
    d = density(s)
    print("%-30s %2d points: density %.4f, a column in %.2f positions, %.1f columns for 193 bits" % (name, len(s) // 2, d, 1 / d, 193 * d), flush=True)
