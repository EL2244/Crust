"""Evaluates the constants and bounds of notes/delivery/trial-decapsulation.md, and a day's scan from timing.out."""
import re
from math import log2, sqrt

q, p, beta = 3329, 2.0**-256, 124


def show(name, value):
    print(f"{name:66}{value:10.2f}")


print("Spreadness (base-2 logarithms)")
one = 1024 * log2(3 / 8 + 1 / 4)
show("  ML-KEM-1024: one compressed u", one)
show("  ML-KEM-1024: a triple, over all seeds", 256 + 768 - log2(6) + 2 * one)
for name, k, eta, top in (("ML-KEM-512", 2, 3, 5 / 16), ("ML-KEM-768", 3, 2, 3 / 8)):
    j = int(128 * log2(32 * eta) / log2(q))
    bad = 128 + k * (256 - 2 * j) * log2(15 * (4 * eta + 1) / q)
    show(f"  {name}: fields in which a short element can vanish", j)
    show(f"  {name}: share of bad matrices", bad)
    show(f"  {name}: one value of y", 256 * k * log2(top))
    show(f"  {name}: a pair with one y", 511 + 256 * k * log2(top))

print("Theorem 1 in our format (base-2 logarithms)")
show("  a miss, 2^64 classical queries", log2(2.0 ** (64 - beta) + 2.0 ** (128 - 253)))
show("  quantum queries at which the search term reaches 1", (beta - log2(6)) / 2)
show("  quantum queries at which the collision term reaches 1", (255 - log2(11)) / 3)
Q = 2.0**50
show("  a miss, 2^50 quantum queries", log2((Q * sqrt(6 * 2.0**-beta) + sqrt(11 * Q**3 * 2 * p)) ** 2 + 10 * p))
a, b = 2.0**-253, 2.0**-beta  # the positive root of a x^2 + b x = 1/2
show("  classical queries at which the bound reaches 1/2", log2((sqrt(b * b + 2 * a) - b) / (2 * a)))
Q = 2.0**64
tag = next(b for b in range(beta, 137) if (Q * sqrt(6 * 2.0**-b) + sqrt(11 * Q**3 * 2 * p)) ** 2 + 10 * p < 1)
show("  least tag, in bits, with a bound below 1 at 2^64 quantum queries", tag)
show("  longest list for that tag, in actions", 2 ** (128 + 8 - tag))
# Theorem 1(b) with ideal hashes. Three Chernoff bounds, each with mean 2^132 and relative deviation 2^-51.
show("  (b): excess of the share over 2^-124, relative", log2(3 * 2.0**-51 + 3 * 2.0**-102 + 2.0**-153))
show("  (b): bits in the exponent of one Chernoff bound", log2(2.0 ** (132 - 102) / 3 * log2(2.718281828)))
L, M, N = 365 * 2e6 / 1800 * 86400 / 75, 64, 8
ideal = L * M * (1 + 2.0**-49) * 2.0**-beta + N * N * p / 2
show("  (b): a year of full blocks, eight accounts, 2^64 classical", log2(ideal + Q * N * p))
show("  (b): the same, 2^64 quantum queries", log2((sqrt(ideal) + 2 * Q * sqrt(N * p)) ** 2))

print("More keys")
for M in (8, 256):
    show(f"  requests to collect all {M} keys, on average", M * sum(1 / i for i in range(1, M + 1)))

times, part, last = {}, "", ""
for line in open("timing.out"):
    if line.startswith("##"):
        part = line
    elif m := re.match(r"(.*?) +([0-9.]+)  \(", line):
        name = last + ", precomputed" if "precomputed" in m[1] else m[1]
        times[part.split(",")[0].strip("# \n"), name], last = float(m[2]), name
sr, long, std = "the scanner (SR)", "list of 4", "standard decapsulation"
avx2, best = "note 000003, AVX2, precomputed", "note 000003, AVX-512 on 256-bit registers, precomputed"
full = 2e6 / 1800 * 86400 / 75
print("A day's scan on one server core, in seconds")
show("  records in a day of full blocks, in millions", full / 1e6)
for name, n in (("ten payments per second", 864000), ("full blocks", full)):
    for label, key in (("8 keys", (sr, "8 keys")), ("8 keys, list of 4,095", (long, "8 keys")),
                       ("256 keys", (sr, "256 keys")), ("eight accounts", (sr, "eight accounts, 64 keys")),
                       ("256 keys, AWS-LC", (std, "256 keys, AWS-LC")),
                       ("256 keys, note 000003 at best", (std, "256 keys, " + best))):
        show(f"  {name}, {label}", n * times[key] / 1e6)
print("Ratios, eight keys")
t = times[sr, "8 keys"]
er = times["eight keys", "re-encrypting under every key (ER, the same batches)"]
show("  AWS-LC / SR", times[std, "8 keys, AWS-LC"] / t)
show("  note 000003 at best / SR", times[std, "8 keys, " + best] / t)
show("  note 000003, AVX2, precomputed / SR", times[std, "8 keys, " + avx2] / t)
show("  note 000003, AVX2, precomputed / batched ER", times[std, "8 keys, " + avx2] / er)
show("  batched ER / SR", er / t)
show("  microseconds for each further key, 8 to 32 keys", (times[sr, "32 keys"] - t) / 24)
