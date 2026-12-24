#!/usr/bin/env python3
"""Estimated times for the two shapes under Theorem 33: counts of operations, times the kernels of kernels_times.out.
The output is in few_challenges_times.out.

The wallet follows Part A of short-proofs/release-absorb-proofs.md. The absorber is the batch proof of the cross-prover batcher: its
measured time per hash call, and a front end like that of its row proof, which needs a weight for every opened
symbol and every coefficient of a message. The validator needs only the fold of those weights at one point."""

import os
import re
from math import ceil, log2

from few_challenges import BLAKE3, C, F, FOUR, GROUPS, PIN_BITS, S, THREE, THREE_WIDE, excesses, search

HERE = os.path.dirname(os.path.abspath(__file__))
text = open(os.path.join(HERE, 'kernels_times.out')).read()
ns = lambda name: float(re.search(re.escape(name) + r'\s+([0-9.]+) ns', text).group(1))
us = lambda name: float(re.search(r' %s ([0-9.]+)' % name, text).group(1))
BUTTERFLY, PRODUCT, SCALE = ns('butterfly over GF(2^16)'), ns('product over GF(2^16)'), ns('constant times GF(2^16)')
WIDE, KECCAK = ns('product over GF(2^128)'), ns('12-round Keccak call')
# The batcher's stages that depend on the calls alone, for state proofs with room for 640 calls.
PER_CALL = 1000 * sum(map(us, ('hash', 'commit', 'layers', 'open'))) / 640
PIN = PIN_BITS // S  # symbols of K in an element of the pin's field


def fft(degree, points):
    """Butterflies to evaluate a polynomial on a subspace, coset by coset."""
    return ceil(log2(degree)) * points / 2


def above(n):
    return 2 ** ceil(log2(n))


def readings(s):
    """The weights in F that the families put on virtual rows: binary types, then type K."""
    binary = 2 * GROUPS * s.lanes + S * s.words
    # pl; lin on gates and quotients; lin on linked rows
    over_k = s.virtual + (s.lanes + s.m1) + 2 * s.lanes
    return binary, over_k


def wallet(s):
    n, h = 2**S, s.tree.calls
    lanes = above(s.m1)
    sides = 2 * GROUPS * S * s.k0  # interpolate a and b across the lanes, then evaluate on twice the points
    quotient = ((sides + GROUPS * s.k0) * 3 * fft(lanes, lanes) + s.k0 * fft(2 * lanes, 2 * lanes)) * BUTTERFLY
    quotient += sides * lanes * (PRODUCT + SCALE)
    data, words = s.lanes / s.e, s.words / s.e
    rows_read = 2 * GROUPS * [data] + [s.tailed, s.tailed - words, words]
    messages = sum(
        rows * (fft(x, above(s.k + x)) * BUTTERFLY + above(s.k + x) * PRODUCT)
        for rows, x in zip(rows_read, excesses(s.e, s.rho))
    )
    messages += sum(readings(s)) * (2 * WIDE + C * C * SCALE)
    points = above(s.k + s.r0)
    pin = s.rows * PIN * (fft(s.r0 + 1, points) * BUTTERFLY + points * PRODUCT) + s.rows * s.r0 * WIDE
    # The values a(r) and b(r) by tables of eight lanes, the products in S, and its degree terms.
    laurent = (sides * s.m1 / 8 + GROUPS * S * s.k0**2 + 2 * s.virtual * s.k0) * WIDE
    tree = sum(s.n / 4**i for i in range(1, s.tree.levels + 1))
    return {
        'encoding': s.rows * fft(s.k, n) * BUTTERFLY,
        'hashing': (s.n * h(s.leaf_bytes()) + tree) * KECCAK,
        'quotients': quotient,
        'pin, S and messages': pin + laurent + messages,
        # a digest and a challenge per try
        'grinding': 2 * sum(2**b for b in s.grinding() if b) * KECCAK,
    }


def absorber(s):
    binary, over_k = readings(s)
    coefficients = s.k + s.r0 + sum(s.k + x for x in s.messages)
    entries = s.t * s.rows + coefficients + 2 * s.k0 + 2 * s.t * sum(s.arities)
    # A binary map from F to K takes 32 blocks of 8 by 8 bits, as do eight products by constants.
    return {
        'calls': s.absorb_calls() * PER_CALL,
        'weights of symbols': (binary + over_k) * (2 * WIDE + C * s.t * SCALE),
        "the pin's multipliers": s.t * s.rows * (s.r0 + 1) * PIN * SCALE,
        'weights of coefficients': s.t * coefficients * WIDE,
        'sumcheck': 5 * entries * WIDE,
    }


def validator(s):
    # The fold over rows of the weights' bits is a product of bit matrices: 256 blocks for every eight weights.
    values = sum(readings(s))
    small = s.r0 * log2(s.rows) + s.t * (s.r0 + len(excesses(s.e, s.rho)) * (F + s.e) + 13 * len(s.messages))
    return {'weights': 2 * values * WIDE, 'their fold': values * (F // S) ** 2 * SCALE, 'points': small * WIDE}


def show(name, parts, unit, scale):
    items = ', '.join('%s %.3g' % (k, v / scale) for k, v in parts.items())
    print('  %s %.3g %s: %s' % (name, sum(parts.values()) / scale, unit, items))


print(text.splitlines()[0])
print('the batcher takes %.2f us per call' % (PER_CALL / 1000))
for name, s in ('three challenges', THREE), ('four challenges', FOUR):
    print(name)
    show('wallet', wallet(s), 'ms', 1e6)
    show('absorber', absorber(s), 'ms', 1e6)
    show('validator', validator(s), 'us', 1e3)
show('absorber, three challenges with 42-byte nodes', absorber(THREE_WIDE), 'ms', 1e6)
for coins in 3, 4:
    show(
        'absorber, 640 BLAKE3 calls, %d challenges' % coins,
        absorber(search(coins, calls=640, circuit=BLAKE3)),
        'ms',
        1e6,
    )
