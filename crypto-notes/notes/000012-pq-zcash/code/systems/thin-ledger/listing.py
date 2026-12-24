#!/usr/bin/env python3
"""Searches for a foreign record under 22-bit tags (BLAKE2s), and the charge that a victim reads from one."""

import hashlib
import math
import random
import statistics

TAU = 22
random.seed(1)
H = lambda *x: hashlib.blake2s(repr(x).encode()).digest()
tag = lambda account, nk, beacon, slot: int.from_bytes(H('tag', H('mk', H('k', nk, account), beacon), slot), 'big') >> (
    256 - TAU
)


def chosen_after():
    """Both accounts are chosen after the beacon: a birthday search."""
    beacon, victims, own, q = random.randbytes(8), set(), set(), 0
    while True:
        q += 2
        t, u = tag(H('victim', q), 1, beacon, 0), tag(H('attacker', q), 2, beacon, 0)
        victims.add(t)
        own.add(u)
        if t in own or u in victims:
            return q


def fixed_before(targets, run):
    """The victims are fixed before the beacon."""
    beacon, q = random.randbytes(8), 0
    victims = {tag(H('victim', i, run), 1, beacon, 0) for i in range(targets)}
    while True:
        q += 1
        if tag(H('attacker', q), 2, beacon, 0) in victims:
            return q


print(
    'chosen after the beacon: median log2 q %.2f, tau / 2 = %.1f'
    % (math.log2(statistics.median(chosen_after() for _ in range(60))), TAU / 2)
)
print(
    '256 accounts fixed before it: median log2 q %.2f, tau - 8 + log2 ln 2 = %.2f'
    % (math.log2(statistics.median(fixed_before(256, i) for i in range(60))), TAU - 8 + math.log2(math.log(2)))
)
# The attacker encrypts the amount 0 and varies nu. The victim reads the XOR of the two pads.
pad = lambda key, nu: int.from_bytes(H('pad', key, nu), 'big') >> (256 - 48)
amount = lambda pt: (pt & (2**36 - 1)) << (pt >> 36 & 15)
read = [amount(pad(1, nu) ^ pad(2, nu)) for nu in range(2**16)]
print(
    'amount read over 2^16 values of nu: log2 of least %.1f, median %.1f, greatest %.1f'
    % tuple(math.log2(f(read)) for f in (min, statistics.median, max))
)
