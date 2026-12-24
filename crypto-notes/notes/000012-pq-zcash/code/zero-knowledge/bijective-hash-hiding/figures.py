"""Evaluate the bounds on the page on hiding commitments from a bijection."""

from math import log2, sqrt

p = 2**31 - 2**24 + 1
M = p**8


def bell(t):
    row = [1]
    for _ in range(t - 1):
        nxt = [row[-1]]
        for x in row:
            nxt.append(nxt[-1] + x)
        row = nxt
    return row[-1]


def double_factorial(k):
    return k * double_factorial(k - 2) if k > 1 else 1


def log_eps(t, M):
    """log2 of the bound in Lemma 1(b)."""
    return (log2(double_factorial(t - 1) + bell(t) / M) + (1 - t / 2) * log2(M)) / t


def bits(f, target):
    """log2 of the q at which the increasing f reaches the target."""
    lo, hi = 0.0, 300.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < target else (lo, mid)
    return lo


def line(name, value, digits=2):
    print(f"{name:58}{value:10.{digits}f}")


print("All figures are base-2 logarithms, unless marked.")
line("p", log2(p))
line("M = p^8", log2(M))
print("\nLemma 1")
for t in (4, 8, 14, 20, 32):
    line(f"  epsilon at t = {t}", log_eps(t, M))
line("  hash form, M = 2^256, t = 14", log_eps(14, 2**256))
line("  elements of K in the key h, t = 14 (a count)", 16 * 14, 0)
print("\nLemma 2")
line("  q at which 2 q^2 / M reaches 1", bits(lambda q: 2 * q * q / M, 1))
print("\nLemma 3, four trees of 2^23 leaves, beta = 2^23 / p^5")
root, linear = 2 * 4 * sqrt(2**23 / M), 2 * 2**23 / p**5
line("  factor of sqrt(n T)", log2(root))
line("  factor of n T", log2(linear))
print("\nLemma 5")
line("  1 / (2 sqrt M)", log2(1 / (2 * sqrt(M))))
salt = -(-(p**16).bit_length() // 8)
line("  bytes in a salt of 16 elements (a count)", salt, 0)
line("  GB of salts in three trees of 2^23 leaves (a count)", 3 * 2**23 * salt / 1e9)
print("\nTheorem 6, at n = 2^40, T = 4, q = 2^100")
n, T, q = 2.0**40, 4, 2.0**100
chi_L = 2.0 ** ((24 * log2(p) - 1024) / 2)
line("  sqrt(p^24 / 2^1024)", log2(chi_L))
terms = [
    ("epsilon_3", sqrt(n * T) * root + n * T * linear),
    ("the string", 1 / (2 * sqrt(M))),
    ("commitments and nullifiers", sqrt(n / 2) * (2.0 ** log_eps(14, M) + 2.0**-140)),
    ("stops", 2 * (q + n) * n / M),
]
for name, v in terms:
    line("  " + name, log2(v))
line("  their sum", log2(sum(v for _, v in terms)))
# Key search succeeds with about 2^128 / (size of the key space): 2^128 classical calls, or 2^64 quantum ones squared.
for name, keys in (("256 bits", 2**256), ("8 elements", M)):
    line(f"  key search, k_F = 2^40, profile P1, keys of {name}", 40 + 128 - log2(keys))
print("\nLemma 7, 128-bit seeds, d = q: queries at which the advantage reaches 1/2")
for R in (0, 2**20):
    for k, choose in ((1, lambda q: q), (2, lambda q: q * (q - 1) / 2)):
        line(
            f"  k = {k}, R = {R}",
            bits(lambda q: 2 * (2 * sqrt(q) + sqrt(R + 1)) * sqrt(choose(q) * 2.0 ** (-128 * k)), 0.5),
        )
