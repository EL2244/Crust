#!/usr/bin/env python3
"""Sizes and bounds of the page on masked proofs and of its supplement, masked-proof-hiding-completeness.md.

Every logarithm is to base 2. "Reaches 1 at x" means that the bound equals 1 at 2^x queries.
"""

import re
from math import comb, e, log2, sqrt
from pathlib import Path

LG_E = log2(e)
WORD = 16  # bytes in an element of K = GF(2^128)
SALT = 5 * WORD  # bytes in a salt
LABEL = 7  # words in a label of a salt tree

ROUNDS = Path(__file__).resolve().parent / "../../systems/proof-tower-machine-checks/rounds.out"

# name: (y0, k, k')
WALLET = {"V": (312, 1296, 1472), "S": (288, 1392, 1578)}
WALLET_N, WALLET_T = 51200, 25
# g: (k, lg n, t)
BLOCK = [
    (23040, 20, 42),
    (44800, 21, 41),
    (88320, 22, 41),
    (176384, 22, 50),
    (354304, 23, 49),
    (708608, 23, 63),
    (1413120, 24, 63),
]


def show(label, value, digits=2):
    print(f"  {label:<66} {value:.{digits}f}")


def lg_sum(*exponents):
    top = max(exponents)
    return top + log2(sum(2.0 ** (x - top) for x in exponents))


def tree_seed_bytes(arity, opened, height):
    """Seed of the tree generator: a pool for each height, a Hankel matrix and a shift for each inner height."""
    pools = (height + 1) * arity * opened * LABEL
    keys = height * (2 * LABEL * (arity - 1) + LABEL - 1)
    return (pools + keys) * WORD


def wallet_mask_bytes(y0, k, k1):
    data, ring, pi_mu, f0 = 2 * y0 * 32 * 2, 4 * k * 2, 2 * k * WORD, k1 * 8
    return data + ring + pi_mu + f0


def column_words(y0):
    return ((2 * y0 + 20) * 2 + 8) // WORD  # the symbols of the rows over F, and one of f0


def col_inverse_reaches_one(lg_c):
    """The lg T at which Q 2^-129.5 + 4 T sqrt(Q p) + 4.3 sqrt((T + 1) c Q p) equals 1, for Q = T + c."""
    low, high = 0.0, 128.0
    for _ in range(60):
        lg_t = (low + high) / 2
        lg_q = lg_sum(lg_t, lg_c)
        half = (lg_q - 256) / 2
        root = lg_sum(lg_q - 129.5, 2 + lg_t + half, log2(4.3) + (lg_sum(lg_t, 0) + lg_c) / 2 + half)
        low, high = (lg_t, high) if root < 0 else (low, lg_t)
    return low


def block_mask_bytes(k):
    low_pad_ring = 5 * 256 * 128 * 4
    return k * WORD + low_pad_ring + (852 + 2 * 28 + 2) * WORD


def block_caps(g):
    """Nonces that fit the fields of format g, of ceil(b / 8) + 1 bytes for b grinding bits, summed over its rounds."""
    rounds = re.search(rf"^top{g}: (\d+) rounds.*\n((?:  .*\n)+)", ROUNDS.read_text(), re.M)
    rows = [(int(b), int(times)) for b, times in re.findall(r"grinding +(\d+) .* x (\d+)$", rounds[2], re.M)]
    assert sum(times for _, times in rows) == int(rounds[1])
    return sum(times << 8 * ((b + 15) // 8) for b, times in rows)


print("Lemma 3")
doubling = lg_sum(*[2 * 2**i - 128 for i in range(5)])
show("(c) five challenges fail to double the dimension", doubling)
show("(c) and five of the last eight fail a stage", lg_sum(doubling, log2(comb(8, 5)) - 5 * 48))
show("(d) 29 (1 + 2^-31)^2", 29 * (1 + 2.0**-31) ** 2, 6)

print("Wallet proof (Section 3)")
show("pads", 2 + 4 * (48 + 54 + 1) + 26 + 28, 0)
sample = log2(3 / (2**33 - 1))
show("share of x whose image has dimension below 96", sample)
thin = -64 - log2(1 - 2.0**-17 - 2**sample)
show("share of r6 with theta > 1 - 2^-17", thin)
show("six samples pass for such an r6", -6 * 17, 0)
show("one search runs out of nonces", -256 * (1 - 2.0**-15) * LG_E)
show("an attempt stops", lg_sum(thin - 102 - log2(1 - 2.0**-15), log2(80) - 256 * (1 - 2.0**-15) * LG_E))

print("Block proof (Section 4)")
# coordinates of nu, two values of z, the last and the later coordinates of 14 points
simple = 20 + 2 + 14 + 14 * 11
ratios = 3 + 7 * 32  # the three factors of kappa, and seven factors for each of 32 ratios
show("single values that fail (T1) or (T4), times 1/q", simple, 0)
show("factors of the ratios in (T2), times 1/q", ratios, 0)
total = 14 * 29.01 + 3 * 2**0.1 + (simple + ratios) * 2.0**-32 + comb(7, 5) * 2.0 ** (96 - 320) + 2.0 ** (96 - 256)
show("all tests, times 2^-96", total)
show("all tests", log2(total) - 96)
show("caps on nonces, 516 exp(-256)", log2(516) - 256 * LG_E)

print("True randomness (Section 5)")
show("wallet proofs: lg sqrt(2 n delta)", (1 + log2(WALLET_N) - 384) / 2)
show("  at N = 2^40", (41 + log2(WALLET_N) - 384) / 2)
for g, (k, lg_n, t) in enumerate(BLOCK):
    show(f"block proofs, g = {g}: lg sqrt(2 n delta)", (1 + lg_n - 384) / 2)
tree = tree_seed_bytes(4, WALLET_T, 5)
for name, (y0, k, k1) in WALLET.items():
    m0 = column_words(y0)
    masks = wallet_mask_bytes(y0, k, k1) + (m0 + 4 + 1) * WORD
    print(
        f"  {name}: rows {2 * y0 + 20}, words in a column {m0}, masks and key {masks} bytes, salts {SALT * WALLET_N},"
        f" in all {(masks + SALT * WALLET_N) / 1e6:.2f} MB; with a salt tree {tree} + {masks} = {(tree + masks) / 1e6:.2f} MB"
    )
for g, (k, lg_n, t) in enumerate(BLOCK):
    masks, salts, tree = block_mask_bytes(k) + 37 * WORD, SALT << lg_n, tree_seed_bytes(2, t, lg_n - 6)
    print(
        f"  g = {g}: masks and key {masks / 1e6:.2f} MB, salts {salts / 1e6:.1f} MB, in all {(masks + salts) / 1e6:.1f} MB;"
        f" salt tree {tree / 1e3:.0f} kB, in all {(masks + tree) / 1e6:.2f} MB"
    )
for name, (y0, k, k1) in WALLET.items():
    show(f"{name}: bytes of the key and the opened salts", (column_words(y0) + 4) * WORD + SALT * WALLET_T, 0)
for g, (k, lg_n, t) in enumerate(BLOCK):
    show(f"g = {g}: bytes of the key and the opened salts", 37 * WORD + SALT * t, 0)
show("the salt tree of nlT: lg 8 sqrt((n + 1) 2^-385)", 3 + (log2(WALLET_N + 1) - 385) / 2)

print("Zero knowledge (Section 7), N = u = 2^40 wallet proofs")
N = 40
show("2 sqrt(d T' u p) at d = T' reaches 1 at", (256 - N) / 2 - 1)
show("C' u p reaches 1 at", 256 - N)
show("programming, 2 sqrt(2 N T delta) at T = 2^128", 1 + (1 + N + 128 - 384) / 2)
show("2^31 block proofs: 2 sqrt(2 N T p) at T = 2^64", 1 + (1 + 31 + 64 - 256) / 2)
show("  the salt stream: 2 sqrt(d T' N p) at d = T' = 2^64", 1 + 64 + (31 - 256) / 2)
show("  it reaches 1 at", (256 - 31) / 2 - 1)
show("  C' N p reaches 1 at", 256 - 31)
show("  N^2 p / 2", 2 * 31 - 256 - 1)
for name, (y0, k, k1) in WALLET.items():
    draws = (wallet_mask_bytes(y0, k, k1) + (column_words(y0) + 5) * WORD + SALT * WALLET_N) / 128
    witness = 2 * (k - 32) * y0 * 2
    print(
        f"  {name}: values of the mask function in an attempt 2^{log2(draws):.2f};"
        f" blocks of 128 bytes in the witness {witness // 128} = 2^{log2(witness / 128):.2f}"
    )
show("col, classical: C^2 p / 2 reaches 1 at", (256 + 1) / 2)
show("col, quantum: 40 e^2 Q^3 p reaches 1 at", (256 - log2(40 * e * e)) / 3)
show("late queries: 2 T' sqrt(m p) at m = 1 reaches 1 at", 256 / 2 - 1)
show("late queries: the early term 4 sqrt(d T u p) at d = T reaches 1 at", (256 - N) / 2 - 2)
show("late queries: 40 e^2 Q^3 p at Q = 2^64", log2(40 * e * e) + 3 * 64 - 256)

print("Inverse queries (Part 3 of the supplement)")
show("points that hold a triple: states, two step numbers, nonces", 256 + 1 + 32, 0)
show("a state is the value of one of them", 289 - 1600, 0)
show("used values of M, 2^16 of 576 unread bits", 16 - 576, 0)
show("unused values of M, for each hidden word", 256 + 256 + 16 - 1600, 0)
passing = 6 - 1600 - log2(1 - 8 * 2.0**-64)
show("mass of a passing answer at the programmed step", passing)
show("2 sqrt of it, rounded up to 2^(7-1600)", 1 + (7 - 1600) / 2)
show("8 sqrt(d T N delta) at d = T reaches 1 at", (384 - N) / 2 - 3)
show("ideal permutation: 4 T' 2^-132 reaches 1 at", 132 - 2)
for lg_c in (14 + N, 73):
    show(f"col with inverse queries, c = 2^{lg_c}, reaches 1 at", col_inverse_reaches_one(lg_c), 3)
show("late queries, m = 1: 2 T' sqrt(p) + 4 T' 2^-132 reaches 1 at", -lg_sum(1 - 128, 2 - 132))

print("Extraction (Section 8), c = 2^128 x classical queries, round error 2^-132")
show("c eps + c^2 p / 2 reaches 1 at", 128 + log2(-1 / 16 + sqrt(1 / 256 + 2)))
show("col' at 2^80 queries, 40 e^2 Q^3 p", log2(40 * e * e) + 3 * 80 - 256)
show("Sim's searches in a wallet proof: 2^32 + 79 * 2^(15 + 8) queries", log2(2**32 + 79 * 2**23))
for g in range(len(BLOCK)):
    show(f"Sim's searches in a block proof, g = {g}", log2(block_caps(g)))
show("with c^2 p / 2 more", 128 + log2((-1 / 16 + sqrt(1 / 256 + 4)) / 2))
