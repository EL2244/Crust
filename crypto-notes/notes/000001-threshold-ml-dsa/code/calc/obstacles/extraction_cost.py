"""Figures of proofs/extraction-cost.md: the lower bound on extractors, at the digests of Moraine and of a ramp.

Run: python3 extraction_cost.py

Inputs are the formulas of Theorems 1 and 2, the count in section 1 of proofs/aggregate-flat-forms.md (3.2 calls of
2^19.2 gates, 2^32 layers) and Table 1 of security/margins.md (a quantum call has 2^21 gates and depth 2^10).
Logarithms are base 2. It needs the standard library alone.
"""
from math import log, log2, sqrt

PI, M = 2.0**-8, 2.0**14  # chance of each test of a state, mean number of openings


def h2(x):
    return 0.0 if x <= 0 else -x * log2(x) - (1 - x) * log2(1 - x)


def delta(e, n):
    return e * n + (1 + e) * h2(e / (1 + e))


def phi(n, kappa, v, f, fj, g):
    return (1 - g) * n - kappa - 1 - v - delta(sqrt(f) + 2 * sqrt(fj), n)


print("Theorem 1, errors 2^-16: free bits, digest bits; phi; log2 gates a stored call and layer")
q, e = 8380417, 2.0**-16
for n, kappa in ((512, 256), (768, 384), (896, 448)):
    p, p1 = phi(n, kappa, 0, e, 0, e), phi(n, kappa, 1, e, e, e)
    lost = lambda c: log2(c) + 32 - 19.2 - log2(3.2)
    print(f"  {n}, {kappa}: {p:.1f}; {log2(p / 4):.2f}; bits lost to a list at 2^19.2 gates, 2^32 layers, 3.2 calls: {lost(p / 4):.1f} (v = 1: {lost(p1 / 8):.1f})")
bits = 8 * ((64 + 64 + 2 + 3520 + 4416 + 32) % 136 + 136 - 32)  # the last two blocks of a bare commitment, less the fresh bytes
n = bits // 23 * log2(q) + log2((q - 1) // 2 ** (23 - bits % 23) + 1)  # whole entries under q, and the top bits of one more
p = phi(n, 512, 0, e, 0, e)
print(f"  ramp, {bits} bits, log2 of the strings with entries under q {n:.1f}, digest 512: {p:.1f}; at two new blocks, 2^21 gates a block, 3.2 calls:"
      f" {log2(p / 16) + 30 - 21 - log2(3.2):.1f} and {log2(p / 16) + 54 - 21 - log2(3.2):.1f} bits")
print("Theorem 2 at s = 2^26 and 2^54: n - kappa - v - phi at n = 2^20, over n:",
      ", ".join(f"{(2**20 - 513 - phi(2**20, 512, 1, log(s) / (PI * s), log(s) / (PI * s), log(s) / M)) / 2**20:.4f}" for s in (2.0**26, 2.0**54)))
print("a seed of 384 bits under a digest of 512 leaves no bound:", phi(384, 512, 0, 0, 0, 0) <= 0)
