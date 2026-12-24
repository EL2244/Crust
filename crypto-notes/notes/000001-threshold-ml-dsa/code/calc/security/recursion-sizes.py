#!/usr/bin/env python3
"""The counts behind Table G1 of security/recursion-inner-game.md, and the constant part of the two-layer bound.

Use: python3 recursion-sizes.py

Logarithms are base 2. Sizes come from specs/moraine-two-layer.md and specs/aggregate-inner-proof.md, for the largest
class. Table G1 prints allowances, and each count here must stay under its allowance.
"""
from math import ceil, comb, log2

G1 = dict(run=5, deep=12, filing=20.3, honest=85, fixed=109.3, ext=102)
CAP, LISTS = 64, 54                              # signatures and checks; registrations
CALL_IN, CALL = log2(12 * 6400), log2(24 * 6400)  # gates of 12 and 24 rounds (recursion-trial.py)
CYCLE, CLOCK = 15, log2(4e9)                     # gates of a cycle: a 64-bit product (6 * 64^2) and five word operations
good = True


def add(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


def under(text, x, bound, must=True):
    global good
    good &= (x <= bound) == must
    print("%s: %.1f, allowed %.1f: %s" % (text, x, bound, "holds" if x <= bound else "fails" + (", as it must" if not must else "")))


print("a call: 2^%.1f gates for the inner hash, 2^%.1f for Keccak-f" % (CALL_IN, CALL))

# Answers. The attacker pays one pass for the last block of a call, 128 bytes less 17 of SHA-512's padding. A keyed sponge
# of rate 136 bytes, with its key absorbed ahead, also takes a byte for the label, the 64-byte key of the framing and a
# byte of padding, and each pass is computed and uncomputed.
passes = 2 * ceil((1 + 64 + 128 - 17 + 1) / 136)
under("the attacker and %d passes for each call, in gates" % passes, 1 + passes, G1["run"])
under("the same in depth", 1 + passes, G1["deep"])

# Filing, in a memory at a gate per bit of address and answer: a balanced tree over 2^k entries has at most 2 k levels, and
# a level reads an address, two pointers and a digest of 384 bits, and compares at 4 gates a bit.
ENTRY = 2496
tree = lambda k: log2(2 * k * (3 * k + 5 * 384) + k + ENTRY)
network = lambda k: log2(3 * ENTRY * k * (k + 1) / 2)  # a bitonic sorting network, as in aggregate/overview.py
for g in (109.4, 143, 221):
    k = g - CALL
    under("filing one of 2^%.0f calls in a search tree, log2 gates" % k, tree(k), G1["filing"])
    print("  by a sorting network: %.1f" % network(k))
under("control: a sorting network at the top of the classical line", network(143 - CALL), G1["filing"], False)
print("gates of the player over the attacker's: %d + %.1f = %.1f" % (G1["run"], 2 ** (G1["filing"] - 17.2), G1["run"] + 2 ** (G1["filing"] - 17.2)))

# Honest calls
nu, shards, keys = 12, 4, 16128
row = 218 + 14 + 2 * (2 ** (nu // 2) - 1)
register = log2(shards * 2 ** 22 * (ceil(row / 16) + 1))
digests = log2(4 * ceil((1 + 27 * 4080) / 16))
inner_check = log2(ceil(1001377 / 8 / 7))        # each call absorbs a digest of 7 words or more
streams = log2(keys * ceil(57936 / 64))
outer = log2(2048)                               # allowed for one check of an outer proof
print("calls of the inner hash: 2^%.1f a registration (rows of %d words), 2^%.1f a check, 2^%.1f a check of an inner proof" % (register, row, digests, inner_check))
calls_in = add(LISTS + register, CAP + digests, CAP + inner_check)
calls_out = CAP + outer
under("honest calls of the inner hash, log2", calls_in, G1["honest"])
under("of the outer hash", calls_out, G1["honest"])
under("of the matrix hash", LISTS + streams, G1["honest"])
under("control: 2^60 registrations", 60 + register, G1["honest"], False)

# Honest gates. Provers hold no secret, so their work is the attacker's (Definition 1 of proofs/aggregate.md). The 64 ms
# are from ideas/aggregate/moraine-two-layer.md, 1 ms is an allowance, and 2^31.7 gates a matrix is as in
# recursion-advice.py. The power columns are monomials and need no fold.
product = log2(3 * 6 * 23 ** 2)                  # a product modulo a prime of 23 bits, as three schoolbook products
encode = log2(shards * (292 + 144) * 512 * (64 * 2 ** nu + 13 * 2 ** 12)) + product  # 512 cosets: fold, then a transform of 2^13
parts = {"registrations, codes": LISTS + encode,
         "hash calls": add(calls_in + CALL_IN, calls_out + 4 + CALL, LISTS + streams + CALL),
         "checks, at the 64 ms of the portable build": CAP + log2(0.064) + CLOCK + CYCLE,
         "signatures, at 1 ms": CAP + log2(1e-3) + CLOCK + CYCLE,
         "the table of 2^64 matrices": 64 + add(31.7, log2(ceil(57936 / 64)) + CALL)}
for name, x in parts.items():
    print("  %s: 2^%.1f gates" % (name, x))
under("honest work and the table, log2 gates", add(*parts.values()), G1["fixed"])
under("the outer extractor (proofs/aggregate-rounds.md, near category 3)", 98, G1["ext"])
fixed = add(G1["fixed"], G1["honest"] + G1["filing"], G1["ext"])
print("fixed work with the filing of honest calls and the extractor: 2^%.1f" % fixed)

# The constant part: each term of Theorem 3 at the fixed work, by the linear rule of security/margins.md
FORGE, DIGEST = 189.9, 289.4                     # gates for ML-DSA-65 at depth 2^64, and for the digest's problem (recursion-advice.py)
for name, n in (("the allowed", G1["honest"]), ("the counted", calls_out)):
    print("extraction at %s calls of the outer hash: 2^%.1f" % (name, add(n - 142, 2 * n - 257)))
per_key = add(fixed - FORGE, 1 + fixed - DIGEST, fixed - 218, log2(161) + 2 * fixed - 449)
b = 2 ** -6                                      # Lemma 9 at a = 1: twice its last term, for classical calls alone
once = 1 + add(log2((2 + b) * (1 + b)) + G1["honest"] - 142, log2((2 + b) ** 2 / b * 4.5) + 2 * G1["honest"] - 256)
print("the same beside quantum calls, at the allowed calls: 2^%.1f" % once)
print("for each key: forgery 2^%.1f, two hops 2^%.1f, the inner game at a call for each gate 2^%.1f" % (fixed - FORGE, 1 + fixed - DIGEST, fixed - 218))
for u in (1, 10, 17, 28):
    under("constant part at 2^%d keys, log2" % u, add(once, u + per_key), max(-50, u - 67))
print("forgery at the classical price of 2^203.8 gates: 2^%.1f" % (fixed - 203.8))
search = 2 + 2 * (fixed - 21) - log2(comb(256, 49)) - 49   # 4 Q^2 over the challenges, as in aggregate/reduction-costs.py
under("control: fixed work as one quantum search on the challenges, at 2^21 gates a call and with no cap on depth", search, -67, False)
under("control: rounds of 2^-128", G1["honest"] - 128, -50, False)
raise SystemExit(0 if good else 1)
