#!/usr/bin/env python3
"""The number N of factors on each side of the product test, the bits to grind, and the order of g = x."""
import os
from math import ceil, log2
# tuples emitted and consumed by BLK NODE LNODE LRUN STAMP MINT HEAD GROUP FILE ENTRY RUN60 RUN32 CHUNK CUT
EMIT = (7, 2, 2, 8, 1, 3, 11, 13, 5, 3, 60, 32, 8, 35)
TAKE = (5, 1, 1, 1, 2, 3, 3, 6, 4, 2, 1, 1, 1, 3)
for line in open(os.path.dirname(os.path.abspath(__file__)) + '/shapes.txt'):
    if line[0] == '#':
        continue
    name, bodies, words, tags, surplus, *pools = [p.split() for p in line.split('|')]
    b, w, t = ([int(x) for x in p] for p in (bodies, words, tags))
    count = lambda per: 3 + sum(sum(int(n) * k for n, k in zip(p[1:], per)) * times << int(p[0])
                                for p, times in zip(pools, (int(surplus[1]), 1)))
    e = count(EMIT)
    c = count(TAKE) + ((b[1] // 2 - b[2]) << b[0]) + (192 << w[0]) + (17 << t[0]) + int(surplus[0])
    n = max(e, c) + 18      # the folds of overlapping rows have degree 18
    print(f'{name[0]}: {e} emitted, {c} consumed, lg N = {log2(n):.2f}, grind {max(0, ceil(log2(n) - 7))} bits')


def mul(a, b):
    r = 0
    while b:
        r ^= a * (b & 1)
        a, b = a << 1, b >> 1
        a ^= (a >> 128) * (1 << 128 | 0x87)
    return r


def power(a, k):
    r = 1
    while k:
        r, a, k = mul(r, a) if k & 1 else r, mul(a, a), k >> 1
    return r


primes, m = (3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721), 1
for p in primes:
    m *= p
    assert all(p % d for d in range(2, int(p ** .5) + 1))
print('g has order 2^128 - 1:', m == 2 ** 128 - 1 and power(2, m) == 1 and all(power(2, m // p) != 1 for p in primes))
