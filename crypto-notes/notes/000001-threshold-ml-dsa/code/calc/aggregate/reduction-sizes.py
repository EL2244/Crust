#!/usr/bin/env python3
"""Sizes of reductions in proofs/aggregate.md (sections 8 and 10) and proofs/aggregate-flat-forms.md (section 1).

Run: python3 reduction-sizes.py
Logarithms are base 2.
"""
from math import ceil, log2

GATES, DEPTH, WIDTH = 19.2, 8, 2496  # a quantum hash call, and the bits of a stored call, as in overview.py
EVAL, TERMS, KEYS = 18, 4, 1024      # gates of a PRF evaluation; terms against testers that hold the record

print("A reduction that holds the database by a bitonic network, and the PRF keys that a Grover search by it makes void")
for category, cost in ((1, 157), (3, 221)):  # NIST: gates times depth of key search on AES-128 and AES-192
    for cap in (40, 64):
        calls = cost - cap - GATES
        rate = log2(3 * WIDTH * calls * (calls + 1) / 2)
        size = rate + cap - DEPTH + calls
        void = 2 * (size - EVAL) + 2  # t evaluations in sequence find a key of k bits with chance at most 4 t^2 / 2^k
        print("  category %d, depth 2^%d: 2^%.1f gates a stored call and layer, 2^%.1f in all; void under %.1f bits, %.1f with %d terms on %d keys"
              % (category, cap, rate, size, void, void + log2(TERMS * KEYS), TERMS, KEYS))
for level in (169.0, 171.0):  # the large forms of Table 3 at depth 2^64, where a call costs 2^21 gates at depth 2^10
    calls = level - 21
    size = log2(3 * WIDTH * calls * (calls + 1) / 2) + 64 - 10 + calls
    print("  an attacker of 2^%.1f gates at depth 2^64 (Table 3): 2^%.1f in all; void under %.1f bits with these terms"
          % (level, size, 2 * (size - EVAL) + 2 + log2(TERMS * KEYS)))
print("  control: a search in sequence on AES-128 takes 2^%d evaluations by the same rule" % ((128 - 2) / 2))

print("A counted forger pays 72 steps for each bit of a call, and an attacker that keeps the state 2^18 gates")
loss = lambda words: log2(72 * 64 * words / 2 ** 18)
first = lambda s, bits: 1 + ceil(1024 / 64) + 1 + 8 + 8 * s + 4096 * bits // 64 + 4 + 6  # message 0 of specs/moraine-flat.md
FRAME = 16 + 1 + 8  # label and key, head, chaining value
for name, words in (("first message of a check, 1,014 signers, rounded digest", first(1014, 22 + 8)),
                    ("the same, 1,024 signers, unrounded digest", first(1024, 41 + 41)),
                    ("1,024 keys of 1,952 bytes", 1024 * 1952 // 8),
                    ("16,128 key hashes, for a hashed salt", 16128 * 8)):
    print("  %s: %d words, 2^%.1f" % (name, words, loss(words + FRAME)))
print("  control: a node of two blocks loses nothing: 2^%.1f" % loss(32))
