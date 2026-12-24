#!/usr/bin/env python3
"""Recomputes the numerical constants of the page. Each line gives the largest value over the range
in which the proof uses it, and the constant that the page states."""

from math import log2, sqrt


def line(what, value, stated):
    print("%-66s %8.4f <= %-6g %s" % (what, value, stated, "ok" if value <= stated else "FAILS"))
    assert value <= stated


# Theorem 4. Every quantity falls as N grows and rises with q, so we scan N and take q up to sqrt(N)/2.
eta = lambda N, q: q * q / ((N - 2 * q) * (N - 3 * q))
grid = [
    (N, q)
    for N in list(range(64, 4097)) + [2**k for k in range(13, 41)]
    for q in {1, int(sqrt(N) / 4) or 1, int(sqrt(N) / 2)}
]
line("Theorem 4: N eta", max(N * eta(N, q) for N, q in grid), 0.352)
line("Theorem 4: (eta/2) over q/sqrt N", max(eta(N, q) / 2 * sqrt(N) / q for N, q in grid), 0.006)
total = lambda N, q: 2 * q * sqrt(1 / (N - 1) + 4 * eta(N, q)) * (1 + eta(N, q)) ** 0.25 + eta(N, q) / 2
line("Theorem 4: distance over q/sqrt N", max(total(N, q) * sqrt(N) / q for N, q in grid), 3.2)

mu = 1 - sqrt(0.5)
line("Lemma 10: norm over sqrt(zeta), at zeta = 1/2", sqrt((4 - mu) / (2 - mu)), 1.5)
line("Proposition 20, Step 1", 2 * sqrt(2), 2.83)
line("Proposition 20, Step 2", sqrt(3), 1.74)
line("Proposition 20, both steps twice", 2 * (2.83 + 1.74), 9.14)
line("Lemma 22(2)", 4 * sqrt(2), 5.7)
line("Summation: factor of theta sqrt(t+1)", 6 * sqrt(2) + 9.14, 17.7)

roots, worst = 0, 0
for s in range(1, 10**5):
    roots += sqrt(s)
    worst = max(worst, roots / (2 / 3 * s**1.5 + sqrt(s) / 2))
line("Summation: sum of sqrt(j) over its bound", worst, 1)
terms = lambda s, linear: (11.8 * s**1.5 + 8.9 * sqrt(s) + linear * s) / s**1.5  # decreasing in s
line("Theorem 1: terms in theta over s^1.5, s = 1", 17.7 + 3, 22)
line("Theorem 1: terms in theta over s^1.5, s >= 2", terms(2, 3), 22)
line("Theorem 1: terms in theta over s^1.5, s >= 2^10", terms(2**10, 3), 12)
line("Theorem 1: terms in N^(-1/2) over s^1.5", 2 + 6, 9)
line("Corollary 23", 31 * 2**1.5, 90)
line("Theorem 25: terms over s^1.5, s >= 2", terms(2, 5), 22)

print("SHAKE256, before constants: log2 queries c/3 = %.1f, c/9 = %.1f" % (512 / 3, 512 / 9))
print("SHAKE256: delta(s) = 1/2 at log2 s = %.1f" % ((256 - 1 - log2(12)) / 1.5))
print(
    "SHAKE128: log2 delta(s) = %.1f at s = 2^64, %.1f at s = 2^80; delta(s) = 1 at log2 s = %.1f"
    % (log2(12) + 96 - 128, log2(12) + 120 - 128, (128 - log2(12)) / 1.5)
)
print("chain with c = 320: the bound of Theorem 25 is 1/2 at log2 s = %.1f" % ((160 - 1 - log2(22)) / 1.5))
