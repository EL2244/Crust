"""Evaluates the terms of the bounds in notes/delivery/cell-labeled-kem.md.

Every figure but a block size is printed as a base-2 logarithm.
"""

import os
import sys
from math import e, factorial, log2, sqrt

sys.dont_write_bytecode = True
SHARED = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "shared")
sys.path.insert(0, SHARED)
from lattice_size import core_svp, lwe_block

p = 2.0**-256
g = 8  # ML-KEM keys per wallet
n_W = n_C = n_1 = 2.0**64  # wallets, payments, payments to one key
n_K = g * n_W
m = 2.0**10  # payments under one label
q_D = 2.0**128  # trials
sigma = 128 * p
gamma = 2.0**-248
g_prime = 2 * gamma + 2.0**-244


def show(name, *values):
    print(f"{name:50}" + "".join(f"{v:9.1f}" for v in values))


print("Constants")
show("  one K has 128 preimages; cases", -log2(factorial(128)), 256 + log2(n_K))
show("  Chernoff bound for g'; cases", -4096 / 3 * log2(e), 3 * 256 + 64)
show("  Chernoff bound for the seeds of Out; cases", -4096 / 3 * log2(e), 4 * 256 + 64 + 128)

print("Queries at which a hash term of Theorem A reaches 1/2")
show("  guessing a seed", log2(0.5 / (4 * m * p)))
show("  guessing a tag", log2(0.5 / (n_W * p)))
show("  pairs", log2(sqrt(0.5 / sigma) - g * n_C))
show("  pairs, with the cheaper test (Theorem K)", log2(sqrt(0.25 / sigma) - g * n_C))
print("Probability per query")
show("  guessing a seed; a tag", log2(4 * m * p), log2(n_W * p))
show("  ML-KEM's hashes (Lemma M')", log2(13 * (n_K + n_C) * p))

rates = [2.0**-174.8, 2.0**-164.8, 2.0**-138.8]  # FIPS 203
print("Failure terms for ML-KEM-1024, ML-KEM-768, ML-KEM-512")
show("  queries to reach 1/2, one wallet", *(log2(0.5 / (g * d) - n_C) for d in rates))
show("  queries to reach 1/2, 2^64 wallets", *(log2(0.5 / (n_K * d) - n_C) for d in rates))
show("  queries to reach 1/2, chosen detection key", *(log2(sqrt(1 / (g * d))) for d in rates))
show("  the payments' part, 2^64 wallets", *(log2(n_C * n_K * d) for d in rates))

print("Loss factors")
show("  24 n_K n_1 (Lemma M'): 2^64 wallets; one wallet", log2(24 * n_K * n_1), log2(24 * g * n_1))
show("  2 n_K n_1 (Theorem B); times 4 * 2^-128", log2(2 * n_K * n_1), log2(2 * n_K * n_1 * 4) - 128)

sets = [(4, 2), (3, 2), (2, 3)]  # rank, and the noise width of the key
blocks = [lwe_block(256 * k, 256 * (k + 1), 3329, sqrt(eta / 2)) for k, eta in sets]
print("The lattice term, with MLWE = T / 2^(0.292 b), for the same three sets")
show("  block size b, rank + 1 rows", *blocks)
show("  block size b, rank rows", *(lwe_block(256 * k, 256 * k, 3329, sqrt(eta / 2)) for k, eta in sets))
for name, keys in ("2^64 wallets", n_K), ("one wallet", g):
    loss = log2(24 * keys * n_1)
    show(f"  work T to reach 1/2, {name}", *(core_svp(b) - 1 - loss for b in blocks))
    show(f"  the term at T = 2^64, {name}", *(64 + loss - core_svp(b) for b in blocks))
with open(os.path.join(SHARED, "lattice_prices.out")) as f:
    rough = next(float(line.split()[3]) for line in f if line.startswith("ML-KEM-1024"))
show("  ML-KEM-1024, all attacks: price; T, 2^64 wallets", rough, rough - 1 - log2(24 * n_K * n_1))

print("Terms that do not depend on the attacker's queries")
show("  a repeated label among 2^64 cells", log2(n_C**2 / 2.0**193))
show("  2^64 altered memos, in each copy of S", 64 - 128)
show("  2^128 trials in Theorem P", log2(q_D * (g * sigma + 4 * g_prime + 2.0**-244)))
show("  a repeated diversifier among 2^64 addresses", 64 + 64 - 129)
