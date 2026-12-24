#!/usr/bin/env python3
"""Parameters of the lattice merge with a height test (Sections A and F to I of its page).

Evaluates the page's formulas in floating point. It does not run the merge.
Needs only the standard library; the output is stored in parameters.out."""
from math import ceil, comb, exp, lgamma, log, log1p, log2, pi, sqrt

D = 256


def log_B(log_P):
    return log_P + D / 8 / log(2)


def log_gamma(block):
    """Slide reduction, with Blichfeldt's bound on Hermite's constant."""
    hermite = 2 / pi * exp(2 / block * lgamma(2 + block / 2))
    return log2((1 + 2 ** -10) * hermite) * (D - 1) / (2 * (block - 1))


def log_radius(scale, lB=log_B(130), w=27, block=256):
    """log2 of gamma * k_4 * 2 sqrt(2w) * B^(4/d) * scale."""
    return log_gamma(block) + log2(sqrt(27 / 16) * 2 * sqrt(2 * w) * scale) + 4 * lB / D


def rank(log_rho):
    """Least module rank at a 40-bit modulus that reaches BKZ block size 638."""
    return ceil(60.8 * log_rho ** 2 / (D * 40))


def show(log_rho):
    return f"{log_rho:.1f} ({rank(log_rho)})"


def slide_reduction():
    print("Section A: log2 gamma by block size")
    print("  " + ", ".join(f"{block}: {log_gamma(block):.3f}" for block in (256, 128, 64, 32)))


def prime_field_challenges():
    print("Section F: fold challenges in Z[Y] of norm at most 27")
    count = [1] + [0] * 729  # count[n]: vectors of squared norm n
    for _ in range(32):
        count = [sum(count[n - x * x] for x in range(-27, 28) if x * x <= n) for n in range(730)]
    size = sum(count)
    print(f"  log2 |C| = {log2(size):.2f}")
    eps1 = (1 + 2 ** -22) ** 4096 * 2 ** -130
    for r in (55, 680):
        print(f"  r = {r}: log2 kappa = {log2(eps1 + 2 / size + r / (size - 1)):.2f}")


STEP = 0.1
Z = [exp(STEP * i) for i in range(-300, 301)]  # the grid for the supremum over z


def kernel(mu):
    """F_mu on the grid: the mean of 1/(1 + zx), for x a product of mu - 1 exponentials."""
    one = {i: STEP * exp(STEP * i - exp(STEP * i)) for i in range(-500, 46)}
    product = one
    for _ in range(mu - 2):
        longer = {}
        for i, a in product.items():
            for j, b in one.items():
                longer[i + j] = longer.get(i + j, 0) + a * b
        product = longer
    points = [(exp(STEP * i), a) for i, a in product.items()]
    return [sum(a / (1 + z * x) for x, a in points) for z in Z]


def suprema(mu, F, varkappa, m):
    """The last two terms of ln B_mu in Lemma 14."""
    def phi(e):  # fewer than mu failures in e + mu - 1 fair trials
        return sum(comb(e + mu - 1, j) for j in range(mu)) / 2 ** (e + mu - 1)
    at_two = max(e * log(2) + m * log(phi(e)) for e in range(200))
    at_places = max([0] + [log1p(varkappa * z) + m * log(f) for z, f in zip(Z, F)])
    return at_two + D / 2 * at_places


def tensor_tests():
    print("Section G: b/beta, log2 B_mu, log2(rho/beta)")
    rows = [("2 layers", 2, 3.60, 0.545, 1.26, 131),
            ("3 layers", 3, 3.76, 0.297, 1.46, 131),
            ("4 layers", 4, 3.93, 0.149, 1.60, 131),
            # In separate rounds, each with error 1/P, P_1 becomes 2P^2.
            ("2 layers in separate rounds", 2, 3.40, 0.32, 1.15, 261)]
    for name, mu, b0, varkappa, m, log_P1 in rows:
        assert mu ** m <= 7681 ** (m - 1)
        ln_B1 = log_P1 * log(2) + D * 2.5 / (2 * b0 ** 2)
        lB = (m * ln_B1 + suprema(mu, kernel(mu), varkappa, m)) / log(2)
        b = b0 / sqrt(varkappa)
        s = 8 * exp((ln_B1 + log(mu)) / D)
        print(f"  {name}: {b:.3f}, {lB:.1f}, {log_radius(b, lB):.2f} (needs s >= {s:.2f})")
    b = 3.60 / sqrt(0.545) * sqrt(46 / 2.5)
    print(f"  Corollary 15: b/beta = {b:.2f}, log2(rho/beta) = {log_radius(21, 211):.2f}")


def local_exactness():
    print("Section H: log2 of the d-th root of the threshold in Lemma 16, N = 2^16")
    for name, b2 in (("narrow", 10), ("under a wide parent", 44.4)):
        print(f"  {name}: {log_B(130) / D + log2(sqrt(b2) * 68 * 256):.2f}")


def radii():
    print("Section I: log2(rho/beta), then log2 rho (rank) at N = 2^16, 2^18, 2^20")
    rows = [("narrow", log_radius(sqrt(10)), 68),
            ("block size 128", log_radius(sqrt(10), block=128), 68),
            ("block size 64", log_radius(sqrt(10), block=64), 68),
            ("block size 32", log_radius(sqrt(10), block=32), 68),
            ("narrow under a wide parent", log_radius(sqrt(44.4)), 68),
            ("profile P2", log_radius(sqrt(10), log_B(260), w=60), 151)]
    for name, ratio, cap in rows:
        print(f"  {name}: {ratio:.2f};", ", ".join(show(ratio + log2(cap) + n / 2) for n in (16, 18, 20)))
    for f in (64, 1024):
        scale = sqrt(10 * 1.25 * 27 * f) * 68 * 256
        print(f"  output of a wide merge, f = {f}, N = 2^16: {show(log_radius(scale))}")
    # Two inputs, three digits in base 9, w = 729: the least cap that closes as in Lemma 7(i).
    cap = next(c for c in range(1, 999) if 1.25 * 729 * 2 * (32 + ((c + 40) / 81) ** 2) <= c * c)
    print(f"  quadratic claims, cap {cap} sqrt(N), N = 2^16: {show(log_radius(sqrt(10) * cap * 256, w=729))}")


def depth():
    print("Section I: bits at L = 1 for all leaves, at L = 12 for one path and all leaves; levels at which they reach 0")
    for work in (186, 128):
        room = work - log2(3)
        bits = [(room - L * log2(a)) / 2 for L, a in ((1, 6), (12, 3), (12, 6))]
        print(f"  work 2^{work}:", ", ".join(f"{x:.1f}" for x in bits) + f"; {room / log2(3):.0f}, {room / log2(6):.0f}")
    # The bound by levels: a wide level has f = 1024 and k = 1, a narrow one f = k = 2.
    runs, positions = 2 * (1 + 1024 * 2) * (1 + 2 * 3) ** 12, (1 + 1024) * (1 + 2) ** 12
    print("  one wide level above twelve narrow ones, work 2^186:", end=" ")
    print(f"{(186 - log2(runs)) / 2:.1f}, with 2^{log2(positions):.1f} positions", end=" ")
    print(f"(2^{log2(sum(1024 ** l for l in range(1, 14))):.3f} in Theorem 1(a))")


slide_reduction()
prime_field_challenges()
tensor_tests()
local_exactness()
radii()
depth()
