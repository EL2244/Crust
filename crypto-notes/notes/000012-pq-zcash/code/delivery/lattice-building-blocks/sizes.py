#!/usr/bin/env python3
"""Block sizes of the lattice instances, and the byte counts of addresses, records and clues."""
import os
import sys
from math import log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

q, d = 15 * 2 ** 27 + 1, 2048
word = log2(q) / 8              # bytes in one element of Z_q, bit-packed
rounded = (log2(q) - 13) / 8    # the same without its low 13 bits

print('Core-SVP block size of the primal attack (ML-DSA-44, -65, -87: 423, 624, 863)')
for degree in 1024, 2048:
    print('  Ring-LWE, degree %d, three ring samples:' % degree, lwe_block(degree, 3 * degree, q, sqrt(1 / 2)))
for name, sigma in ('2e5', 2e5), ('2e5/sqrt(12)', 2e5 / sqrt(12)):
    print('  Module-LWE, rank 12, degree 32, deviation %s:' % name, lwe_block(384, 4096, q, sigma))

print('Packed delivery, 64 slots to an element, in bytes')
print('  one ring element %.0f; address or ticket %.0f' % (d * word, 3 * d * word))
parts = {'share of U': 32 * rounded, 'finish': 32 * 10 / 8, 'forms': 20 * word, 'pointer': 4, 'diversifier': 16}
print('  finish-then-sign:', ', '.join('%s %.1f' % p for p in parts.items()), '= %.0f' % sum(parts.values()))
print('  the 64 elements u that a sign-then-finish host repacks: %.0f' % (64 * d * word))

print('The clue, 1,024 slots to an element')
for colors, headers in (1, 0), (2, 2), (4, 6):
    address = d * (28 / 8 + (3 + 4 * headers) * word)
    print('  colors %d: scan %.2f bytes per cell, address %.0f kB' % (colors, 2 * rounded / colors + 20 / 8, address / 1000))
false_rate, day = (5 / 1024) ** 2, 100 * 86400
print('  false rate 2^%.2f: %.0f false hits per day at 100 payments per second' % (log2(false_rate), false_rate * day))
