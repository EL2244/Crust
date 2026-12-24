"""The terms of the theorem's bound, with constants dropped, and the sizes, at Q = 2^64."""

from math import comb, log2

LQ, b, n, lam = 64, 1000, 190, 205
print(f"b = {b}, n = {n}, lambda = {lam}; terms as base-2 logarithms")
for L in 200, 250, 500, 1000:
    kappa = next(k for k in range(2, L) if log2(comb(L, k - 1)) >= n)
    terms = (
        LQ - b / 8,
        2 * LQ - 0.188 * b,
        2 * LQ - n,
        2 * LQ - log2(comb(L, kappa - 1)),
        2 * LQ + log2(b * kappa) - lam,
    )
    assert max(terms) <= -60 and kappa <= b / 2
    key = 2 * b * (L * lam + 1) + 2 * kappa * b + lam  # two lists with offsets; d, c and K_d
    print(
        f"L = {L}, kappa = {kappa}: terms",
        *(f"{x:.1f}" for x in terms),
        f"prefix {kappa * b / 1000:.0f} kbit, key {key / 8e6:.1f} MB",
    )
ball = sum(comb(b, i) for i in range(b // 4))
print(f"A uniform string is within b/4 of a given one with probability 2^{log2(ball) - b:.1f}")
