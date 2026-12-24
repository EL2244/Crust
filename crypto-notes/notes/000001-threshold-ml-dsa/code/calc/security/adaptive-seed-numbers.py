#!/usr/bin/env python3
"""Counts and sizes for proofs/adaptive-seed.md. Logarithms of chances are rounded up.

Run: python3 adaptive-seed-numbers.py
"""
from math import comb, log2, ceil
p = 3329; lp = log2(p); up = lambda x: ceil(10 * x) / 10; r = lambda x: round(x, 1)
links = lambda N, L, sets: log2(28 * N * N * sets) - L * lp     # false dealing over private links, a call, field of p^L elements
member = (1952 + 1568 + 2 * 3309 + 5) + (48 + 1952 + 1568)      # a post, signed by the running key and the next, and the entry in the turn
print("N f T | bits lost at degree f, 2f | log2 sum of binomials | test of degree, 36 rows | private links: static, adaptive | kB a term | MB: table of 16,384 rows")
for N in (4, 10, 25, 37, 64, 68, 100, 128):
    f = (N - 1) // 3; L = 26 if N <= 68 else 32
    print(N, f, N - f, "|", r(log2(comb(N, f + 2) / comb(N - f, f + 2))), r(log2(comb(N, 2 * f + 1) / comb(N - f, 2 * f + 1))), "|",
          r(log2(sum(comb(N, j) for j in range(f + 1)))), "|", up(log2(comb(N, f + 2) + comb(N, 2 * f + 1)) - 36 * lp), "|",
          up(links(N, L, comb(2 * f + 1, f + 1))), up(links(N, L, comb(N, f + 1))), "|", round(N * member / 1e3), "|", round((N + f) * 31.5 * 16384 / 1e6))
F = lambda N: (N - 1) // 3
print("a member:", member, "bytes; listed keys in a turn at 25:", round(25 * 1568 / 1e3), "kB; terms of three hours in a year:", r(log2(365 * 8)), "bits")
print("private links, adaptive: p^26 keeps 2^-245.3 up to N =", max(N for N in range(4, 129) if links(N, 26, comb(N, F(N) + 1)) <= -245.3),
      "; p^32 from N = 50 gives at most", up(max(links(N, 32, comb(N, F(N) + 1)) for N in range(50, 129))))
q = d = 64
for name, dealings, seeds in (("seeds alone", 1, 3), ("with f + 1 batches", 1 + 2 * 34, 3 + 34)):   # N = 100, 2^20 epochs; a cap: a batch counts twice, though one ciphertext serves both sharings
    nct = 20 + log2(dealings * 100 * 100 + 100 * 100)   # files: up to N for each listed key, one of them from its holder
    print("quantum terms at Q = D = 2^64,", name, ": log2 N_ct", r(nct), "; shared keys", up(1 + (d + nct + 2 + q - 256) / 2), "; uniform keys", up(log2(9) + (d + q + 20 + log2(seeds) - 256) / 2), "; seed call", up(2 + (d + q - 21 * lp) / 2))
print("bits lost on signatures and on ML-KEM:", [(r(log2(N / (N - F(N)))), r(log2(N * (N - 1) / ((N - F(N)) * (N - F(N) - 1))))) for N in (4, 10, 25, 37, 100)])
print("control: the static count gives", up(max(links(N, 26 if N <= 68 else 32, comb(2 * F(N) + 1, F(N) + 1)) for N in range(4, 129))),
      "(the static proof has -245.3); with 25 in place of 26 it gives", up(links(68, 25, comb(45, 23))))
