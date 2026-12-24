#!/usr/bin/env python3
"""The sizes in Part 2: the count of hypothesis (4) under the caps on a block, the work at which hypothesis (5) is taken, the
term for a query that holds an unrevealed seed, and the number of openings at which (Sc) passes its bound."""

from math import log2

# The caps of S1: 2^13 groups, 256 more merge proofs than groups, with four slots each, and 128 slow items.
groups = 2**13
slots = 4 * (groups + 256)
approvals = groups
items = groups + 128
block = slots + groups + approvals + items
print(f'per block: {slots} slots, {groups} groups, {approvals} approval proofs, {items} items, in all {block}')
print(f'per chain of 2^25 blocks: 2^{log2(block) + 25:.2f}; 2^46 is reached at height 2^{46 - log2(block):.2f}')

# Extracting witnesses takes 2^15.6 Q T (logged-ledger-theorems-stages/bits/reruns.out), with Q <= T. A group has 2^16
# columns and 18 grinding bits (S10).
print(f'capped reading: W = 2^{log2(0.7071) + 240:.1f}')
print(f'extracting witnesses at T = 2^111.1: 2^{15.6 + 2 * 111.1:.1f}')
print(f'filling columns at T = 2^120.2: 2^{16 - 18 + 2 * 120.2:.1f}')

for t in (114.2, 118.9):
    print(f'T^2 2^-255 at T = 2^{t}: 2^{2 * t - 255:.1f}')

# (Sc) lists 2^10 names for each opening. For a random function, n names collide on 255 bits with probability n^2 2^-256.
for t in (101.4, 103.2, 104.9, 106.8, 111.1, 112.7, 116.3, 118.9, 120.2, 123.9):
    openings = (t - 127 + 256) / 2 - 10
    print(f'(Sc) at T = 2^{t}: bound 2^{t - 127:.1f}, T calls give 2^{2 * t - 256:.1f}, '
          f'uncharged openings reach the bound at 2^{openings:.2f}' + (', below T' if openings < t else ''))
    assert 2 * t - 256 <= t - 127
