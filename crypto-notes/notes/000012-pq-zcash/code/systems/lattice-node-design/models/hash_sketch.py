#!/usr/bin/env python3
"""Hash calls of the sketch on hash-based recursion (Appendix I, Section 3). The output is in hash_sketch.out.

A call is one BLAKE3 compression in the keyed-data mode: it takes three words, or two more words of a longer
input. The hashes are those of Appendix A, Section 2, and every argument counts as one word."""
from math import ceil, log

E, BLOCK, VALUES = 4096, 75, 4  # blocks in an epoch, seconds per block, values that a payment records
EPOCHS_PER_YEAR = 365.25 * 86400 / (E * BLOCK)
SIGNATURE = 271        # one check in the cell design's keyed-data mode (its Appendix E)
CHILD, SPARE = 1750, 35  # verifying a hidden child, and what is left beside two children


def calls(*arities):
    """Calls for hashes of the given numbers of words."""
    return sum(ceil((w - 1) / 2) for w in arities)


# A spend opens ow, pk, cm, mk, two nullifiers, the blinder, the descriptor and the root d_i. An output needs a
# subset of these shapes: cm, its pad in place of the blinder, the descriptor and the root.
POSITION = calls(2, 2, 4, 4, 2, 2, 2, 4, 4)
FEE = calls(4, 4, 4, 4)      # fo, a_F, cm_F and f
ANCHOR = calls(4)            # the previous anchor, the history word and the roots of two epochs
STATEMENT = calls(6)         # the anchor and five roots
TRAPDOOR = 1
BUNDLE = calls(4) + 3 + calls(4, 4, 4)  # the policy, a path among 16 keys, msg, D and b
REOPEN = calls(4, 4, 4, 4)   # the four descriptors, if b is proved apart from the other roots

for tps in 100, 50000:
    depth = ceil(log(VALUES * tps * BLOCK * E, 3))
    facts = 3 * (POSITION + depth) + FEE + ANCHOR + STATEMENT + TRAPDOOR
    plain = facts + BUNDLE + SIGNATURE
    absent = depth + calls(2, 2, 3)  # the nullifier, the leaf of two neighbors, and the epoch's link in the history
    room = 2 * CHILD + SPARE - plain
    print(f'{tps} transactions per second: ternary trees of depth {depth}')
    print(f'  three positions, fee, anchor, statement and trapdoor: {facts}')
    print(f'  the root b: {BUNDLE} + {SIGNATURE}, or {BUNDLE + REOPEN} + {SIGNATURE} in a proof of its own')
    print(f'  a plain payment: {plain}')
    print(f'  one absent nullifier: {absent}; a year of them: {absent * EPOCHS_PER_YEAR:.0f}')
    print(f'  room beside a plain payment: {room // SIGNATURE} signatures or {room // absent} absent nullifiers')
print('co-payers in a join:', max(k for k in range(2, SPARE) if k * (k - 1) <= SPARE))
