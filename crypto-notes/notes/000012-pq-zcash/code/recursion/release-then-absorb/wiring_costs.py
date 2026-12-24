#!/usr/bin/env python3
"""Counts of products under Lemma 36, and the lifetime of the rank counter after Theorem 40, in Appendix B.
The output is in wiring_costs.out."""

from math import log2

S, d, A, FIELD = 2**18, 4, 24, 128
print('Lemma 36: S = n = 2^18, d = 4, A = 24, 16-byte elements')
for a in 256, 1024:
    b = S // a
    work = b * d * (A + d + 2) + (d + 4) * a
    print(
        '  a = %d: advice %d KiB, work %d, advice times work %.0f S, error at r 2^%.0f'
        % (a, d * a * FIELD // 8 // 1024, work, d * a * work / S, log2(d * a) - FIELD)
    )
    print(
        '    with the check of inputs at a secret point %d; the check at r adds %d; the wallet spends %.1f million'
        % (work + b * d * (A + 1) + d * a, d * a + b * d, S * d * d * (1 + log2(a) / 2) / 1e6)
    )
print('  first term %d S, and %d S with twice the factors' % (d * d * (A + d + 2), 4 * d * d * (A + 2 * d + 2)))
print('The rank counter: 2^22 anchors, one per block')
for seconds in 75, 25:
    print('  %d s per block: %.1f years' % (seconds, 2**22 * seconds / (365.25 * 86400)))
