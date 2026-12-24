"""retries.py: the figures of the section "Trying again", for the seal's parameters."""

from fractions import Fraction
from math import log2

LEAVES = (36 + 14) << 14  # the two Merkle trees
GRINDING = (21, 20)  # the search before zeta, and the one after it
WORDS = 208 * 1984  # committed words of 64 bits
R = 1 << 19  # attempts in the argument

search = 2 * LEAVES + 2 ** GRINDING[0]
print('queries of an attempt up to zeta: 2^%.1f; times 2^64 attempts: 2^%.1f' % (log2(search), 64 + log2(search)))

most = 2 * LEAVES + sum(2 ** (g + 8) for g in GRINDING)
assert R * LEAVES < 2**39 and most < 2**30
print(
    'leaves of 2^19 attempts: 2^%.2f; trees and nonces of one attempt, at most: 2^%.2f' % (log2(R * LEAVES), log2(most))
)

old_leaves = Fraction(2**39, 2**64) ** 4
old_path = Fraction(R * 2**30, 2 ** (256 - max(GRINDING)))
dry = Fraction(2, 2**369)  # e^-256 is below 2^-369
assert 256 * log2(2.718281828) > 369
unlucky = Fraction(1, 2**64) + Fraction(1, 2**185) + dry + old_leaves + old_path
assert unlucky**10 < Fraction(1, 2**639)
print(
    'four old leaves: 2^%d; an old query on the path: 2^%d; unlucky: below 2^-63.9' % (log2(old_leaves), log2(old_path))
)

tables, fraction = 64 * WORDS, Fraction(629, 10) * R
print('log2 of the tables: %d; 62.9 r: %d; log2 of the bound on eps_b: %d' % (tables, fraction, tables - fraction))
