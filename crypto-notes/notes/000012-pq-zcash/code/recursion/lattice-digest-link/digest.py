#!/usr/bin/env python3
"""Parameters of the two digests in Section 1, and the decoder of Lemma X' on single coefficients."""

import os
import random
import sys
from math import e, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block, sis_block_linf

q = 2**63 + 99
DELTA = -(-q // 2**16)
DELTA2 = (q + 2**14) // 2**15
LOW = (2**16 - 1) * (1 + 2**16 + 3 * 2**30)  # largest low part under the row gadget
ETA = 2**45 - 2**31  # the lemma needs noise below this


def decode(tops, eta):
    """Fifteen cells from sixteen values, each a payload plus an error in [-eta - LOW, eta]."""
    first = []
    for v in tops[:15]:
        start = (v - eta) % q  # the payload lies in [v - eta, v + eta + LOW]
        first.append(-(-start // DELTA) % 2**16)
    y = (((tops[15] + LOW // 2) % q) * 2**15 + q // 2) // q
    choices = (y - sum(a << i for i, a in enumerate(first))) % 2**15
    return [(a + (choices >> i & 1)) % 2**16 for i, a in enumerate(first)]


def failures(eta, trials=20000):
    """Cells, noise and low parts are each drawn at one end of their range or uniformly."""
    rng = random.Random(1)
    pick = lambda lo, hi: rng.choice((lo, hi, rng.randint(lo, hi)))
    bad = 0
    for _ in range(trials):
        m = [pick(0, 2**16 - 1) for _ in range(15)]
        payloads = [DELTA * x for x in m] + [DELTA2 * sum(x << i for i, x in enumerate(m))]
        bad += decode([(p + pick(-eta, eta) - pick(0, LOW)) % q for p in payloads], eta) != m
    return bad


print(
    'decoding failures in 20,000 blocks: %d just below the noise bound, %d at 1.001 times it'
    % (failures(ETA - 1), failures(ETA * 1001 // 1000))
)

f, kappa, l, phi, bl, maps = 256, 8, 60, 3, 100, 1
rows = 16 * l // 15
print('rate %.3f' % (16 / 15 + 4 * kappa * f / (2 * phi * l * f)))
print(
    'Lemma Hide: %d >= %d, and with 15 map rows %d >= %d'
    % (16 * bl * f, (63 * kappa + 17 * rows) * f + 512, 32 * phi * kappa, 63 * kappa + 17 * 15 + 3)
)

# The LWE instance modulo 2^64, with the equations scaled so that the error has the deviation of a ternary secret
ternary = sqrt(2 / 3)
block = lwe_block(kappa * f, 2 * kappa * f, 2**64 * ternary / 2**12.4, ternary)
print(
    'LWE block size %d: %.1f bits by core-SVP, %.1f at the quantum rate'
    % (block, core_svp(block), core_svp(block, quantum=True))
)

secrets = (1 + phi) * rows + maps
sigma = 2**12.4 * q / 2**64  # after scaling from 2^64 to q
weight = 0.85 * kappa * f  # cap on the 1-norm of a ternary secret
heavy = log2(secrets) - kappa * f * (0.85 * log2(0.85 * 3 / 2) + 0.15 * log2(0.15 * 3))  # Chernoff
print('some secret is over 85%% nonzero with probability at most 2^%.0f' % heavy)
for K in 6, 16:
    n = (K * l + bl + 2 * phi * kappa + maps) * f
    eta = 2**15 * (0.85 * sigma + 1 + weight / 2) * n + (2**30 + 2**14) * 2 * weight
    tail = log2(phi * rows) - n * (0.85 - sqrt(2 / pi)) ** 2 / 2 * log2(e)  # Gaussian concentration
    print(
        'K = %d: 2^%.1f samples per secret; noise 2^%.2f with the worst rounding; '
        'some row averages over 0.85 sigma with probability at most 2^%.0f'
        % (K, log2((K * l + bl) * f), log2(eta), tail)
    )

# Lemma 2' and Theorem U(iii) of the ledger, at arities (2, 4, 4, ...). Rank r lists 4^r claims, f to a map row.
# Bits are counted to where a bound reaches 1.
for d in 3, 4, 5:
    W = [2 * 4 ** (d - 1)] + [4 ** (d - r) for r in range(1, d + 1)]  # W_1, ..., W_(d+1)
    # also the count of merge proofs; wallet proofs count 2 W_1
    keys = 2 * sum(W[:d])
    # the ledger's, then those of Theorem X^h
    collisions = 1 + keys + 2 * W[0] + 2.5 * keys + 1.5 * 2 * W[0]
    lwe = keys * (1 + phi) * rows + 2 * sum(W[r] * -(-(4**r) // f) for r in range(1, d + 1))
    # the time T at which the two bounds, a T^2 and b T, sum to 1
    a, b = collisions / 2**256, (keys + 2 * W[0]) / 2**132
    both = 2 / (b + sqrt(b * b + 4 * a))
    print(
        'depth %d, W_1 = %d: %d collision terms leave %.1f bits, round errors %.1f, and their sum %.1f; '
        '%d keys of %d secrets, and the map rows, cost %.1f bits on LWE'
        % (
            d,
            W[0],
            collisions,
            (256 - log2(collisions)) / 2,
            132 - log2(keys + 2 * W[0]),
            log2(both),
            keys,
            (1 + phi) * rows,
            log2(lwe),
        )
    )

for rank in 6, 7:
    print(
        'short digest, rank %d: %d bytes, SIS block size %d'
        % (rank, rank * 64 * 6, sis_block_linf(64 * rank, 3200, q, 2**16))
    )
