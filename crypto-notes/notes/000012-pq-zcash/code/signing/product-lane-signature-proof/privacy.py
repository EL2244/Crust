"""The two figures that follow Corollary 3: the wallet proof's share of key privacy, and the digests' in ideal hashes."""

from math import log2

N, Q = 2**40, 2**128
n0, ns = 48 * 2**12, 8
print(f"twice the bound of Fact 3, 2^40 attempts: {1 + (log2(2 * N * n0) + 256 - 64 * ns) / 2:.2f}")
print(f"(N Q + N^2) / 2^256, N = 2^40, Q = 2^128: {log2(N * Q + N * N) - 256:.1f}")
