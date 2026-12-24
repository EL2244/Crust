"""The round errors of Appendix E, in bits, rounded down and before grinding (12-round Keccak, then SHAKE256)."""
from math import comb, floor, log2

f = 128


def first(w0, r, columns, k, a_star):
    return ((r + 1) * (64 - log2(w0)) - log2(comb(columns, k + 2 * r + 1))
            + log2(comb(a_star - r - 1, k + r)))


def third(r, m):
    return f - log2(4 * 16 * r + 2 * m + 2 * r + 2)


def last(strata, a_star):
    t = len(strata)
    return sum(map(log2, strata)) - t * log2((a_star - 1) / t)


def cell(t):
    m, k, m1, mQ, w0, r, packs, glue_degree = 256, 512, 252, 269, 576, 93, 2, 534
    a_star = max(k + 3 * r, k + 2 * f + r)
    second = f - log2(max(16 * r + m1 + 33, m1 + mQ + m + 2 * r + packs, glue_degree))
    strata = [2 ** (17 - node.bit_length()) for node in range(t, 2 * t)]
    return a_star, k + 2 * r, (first(w0, r, 2 ** 16, k, a_star), second, third(r, m), last(strata, a_star))


def key(t, r):
    m, m1, mQ, w0 = 160, 24, 26, 92
    a_star = max(m + 3 * r, m + f + r)
    second = f - log2(max(16 * r + m1 + 11, m1 + mQ + m + 2 * r + 1, 87))
    return a_star, m + 2 * r, (first(w0, r, 256 * t, m, a_star), second, third(r, m), last([256] * t, a_star))


for name, t_cell, t_key, r in ((100, 14, 23, 18), (112, 16, 25, 19), (120, 17, 26, 19), (124, 18, 27, 19)):
    for proof, t, (a_star, lead, errors) in (("cell", t_cell, cell(t_cell)), ("key", t_key, key(t_key, r))):
        print(f"{name}-bit set, {proof} proof: t = {t}, a* = {a_star}, d = {lead}, bits",
              *(floor(10 * e) / 10 for e in errors))

# SHAKE256 doubles the lanes. The cell's rows are more than 1,040: 504 lanes and two packs of at least 505
# quotient coefficients of 16 bits, at 30 bits to a row's coefficient. The key proof has 156 rows.
for w0, r in ((1040, 93), (1100, 95)):
    bits = first(w0, r, 2 ** 16, 512, max(512 + 3 * r, 512 + 2 * f + r))
    print(f"SHAKE256, cell proof: w0 = {w0}, r = {r}, first round", floor(10 * bits) / 10)
for name, t, r in ((100, 23, 18), (112, 25, 19), (120, 26, 19), (124, 27, 19), (124, 27, 20)):
    bits = first(156, r, 256 * t, 160, max(160 + 3 * r, 160 + f + r))
    print(f"SHAKE256, {name}-bit set, key proof: w0 = 156, r = {r}, first round", floor(10 * bits) / 10)

# The first stages of the long block proof at 2^12 slots: (error times q, grinding bits).
FRONT = ((14, 4), (3, 2), (2, 2), (2, 2), (14, 5), (2, 2), (2 ** 14, 14))
print("long block proof, stages (A) to (C), after grinding:",
      floor(10 * min(f - log2(e) + b for e, b in FRONT)) / 10)
