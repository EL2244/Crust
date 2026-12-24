#!/usr/bin/env python3
"""Ranks, block sizes, bytes and hash calls of the two keyed digest levels, and an estimate of the aggregator's work."""

import os, sys
from math import pi, log, log2, sqrt, ceil

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, sis_block_l2
from wallet_shape import p, d, WORD, EXT, NONCE, SHAPES, shape

BITS, ROUNDS = 26000, 4  # input bits of the second level; digests in a proof
# assumed costs in ms of a committed value and of a proved hash call
VALUE, CALL = (23e-6, 34e-6), (0.030, 0.048)


def least_rank(samples, radius, target):
    """Least rank whose Module-LWE instance, at noise p sqrt(ln 2) / (2 pi radius), reaches the target block size."""
    sigma = p * sqrt(log(2)) / (2 * pi * radius)
    for k in range(1, 64):
        # The best number of samples is below eight times the dimension, so the search stops there.
        b = lwe_block(k * d, min(samples, 8 * k * d), p, sigma)
        if b is None or b >= target:
            return k, log2(p / sigma), b


# The first level reads six-bit digits (radius 31.5 each), the second bits (radius 1/2 each).
# The last input is the verifier's time in ms on public coefficients, from proof/wallet_proof_times.out.
for name, target, sis_target, rate, public in (('Smaller set', 624, 638, 136, 6.4), ('Larger set', 863, 909, 104, 7.5)):
    inputs = SHAPES[name + ', collapsing']
    s, digest = shape(*inputs), inputs[-1]
    m1, m2, m3, m4 = s['messages']
    digits = ceil(m1 / 6), ceil(m4 / 6)
    r1, g1, c1 = least_rank(max(digits), 31.5 * sqrt(max(digits)), target)
    cols = ceil(BITS / d)
    r2, g2, c2 = least_rank(cols * d, sqrt(BITS / 4), target)
    assert max(r1 * d * WORD, m2, m3) <= BITS
    out = r2 * d * WORD // 8
    calls = ROUNDS * ceil((1 + out + NONCE + 1) / rate)
    print('%s, target block size %d' % (name, target))
    print(
        '  first level: %d and %d digits, log(p/sigma) %.1f, rank %d, block size %s, output %d bits'
        % (*digits, g1, r1, c1, r1 * d * WORD)
    )
    short = ceil(shape(*SHAPES[name + ', binding only'])['messages'][0] / 6)
    r0, c0 = next(
        (r, b)
        for r in range(1, 64)
        for b in [sis_block_l2(r * d, short, p, 63 * sqrt(short))]
        if b is None or b >= sis_target
    )
    print('  first level, binding only: %d digits, rank %d, Module-SIS block size %s' % (short, r0, c0))
    print(
        '  second level: log(p/sigma) %.2f, rank %d, block size %s, %d columns, key %.2f MB, output %d bytes'
        % (g2, r2, c2, cols, r2 * cols * d * WORD / 8e6, out)
    )
    print('  four digests: %d bytes on chain, %d hash calls' % (ROUNDS * digest, calls))

    # What the aggregator commits for one proof. A coefficient of z takes three seven-bit digits, and the
    # last check of the sumcheck takes the second to eighth powers of one field element for each of k d lanes.
    values = {
        'digits of the first and last messages': sum(digits),
        'bits read by the second level': 2 * r1 * d * WORD + m2 + m3,
        'bits read by the hash': ROUNDS * 8 * (out + NONCE),
        'digits of the response': 3 * (s['m'] + s['rows']) * d,
        'powers': 7 * EXT * s['k'] * d,
    }
    total = sum(values.values())
    print('  values committed: ' + ', '.join('%s %d' % v for v in values.items()) + '; in all %d' % total)
    lo, hi = (total * v + calls * c for v, c in zip(VALUE, CALL))
    print('  aggregator %.1f-%.1f ms; with the public coefficients %.1f-%.1f ms' % (lo, hi, lo + public, hi + public))
