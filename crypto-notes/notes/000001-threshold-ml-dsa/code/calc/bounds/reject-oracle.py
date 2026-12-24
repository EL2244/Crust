"""Numbers for proofs/lower-bounds/reject-oracle.md: the bound on talk beside a random oracle.

Run:  python3 reject-oracle.py              prints the counts and checks them against the text
      python3 reject-oracle.py --controls   gives the observer 2^56 times fewer queries; each check must then fail

The model is that of reject-talk.md at the reference widths 124,000 and 24,500, the hard pair (1.41, 6.3) with the block
weights 11/28 and 17/28, and the error 2^-64. Each of T + 1 parties makes at most ell queries, and the observer makes Q.
The script evaluates Theorem 1 at the best cut-off K and the best threshold eta on grids, and Corollary 6 for a run.
"""
import sys
from math import exp, log, pi, sqrt

CONTROLS = "--controls" in sys.argv
EPS, TAU, LESS = 2.0 ** -64, 49, 2.0 ** (56 if CONTROLS else 0)
W1, W2 = 11 / 28, 17 / 28
B0 = sqrt((1280 * TAU * 6.3 ** 2 / 124000 ** 2 / W1) ** W1 * (1536 * TAU * 1.41 ** 2 / 24500 ** 2 / W2) ** W2)
GAMMA = (1 - 2 * TAU * W1 / 5 / 256) ** W1 * (1 - 2 * TAU * W2 / 6 / 256) ** W2
CUTS = [(k + k / (k * k + 2), sqrt(EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))) for k in (7 + i / 200 for i in range(300))]
seen = []


def check(name, holds, shown):
    seen.append(holds)
    print(("ok   " if holds else "FAIL ") + name + ": " + shown)


def terms(t, ell, q, x):
    """For each threshold on a grid: gamma and the term Delta."""
    for i in range(-1600, 0):
        eta = 2.0 ** (i / 8)
        if t * ell * eta >= 0.25:
            break
        light = eta / (1 - 2 * t * ell * eta)
        gamma = (t + 1) * t / 2 * ell * light
        if gamma >= 0.5:
            break
        b, cap = 2 * gamma / (1 - gamma), q // (t + 1)
        yield gamma, b + (t + 1) * ell / (eta * cap) + t * (2 * b + ell / (eta * cap)) / ((1 - x) * (1 - gamma))


def first(t, level, x, gamma):
    return (exp(-min(2, level * sqrt(GAMMA * t) * B0)) / ((1 - x) * (1 - gamma))) ** t / (1 - gamma)


def attempts(t, ell, q):
    best = 1.0
    for level, x in CUTS:
        gamma, delta = min(terms(t, ell, q, x), key=lambda p: p[1], default=(1, 1))
        if t * x < 1 - gamma:
            best = max(best, (1 - t * x / (1 - gamma)) / (first(t, level, x, gamma) + delta))
    return best


def run(t, ell, q, most):
    """The least mean length of a run, from the chance to pass within k attempts for k up to most."""
    best = 1.0
    for level, x in CUTS:
        found = list(terms(t, ell * most, q, x))
        if not found:
            continue
        gamma, delta = min(found, key=lambda p: p[1])
        room, one = 1 - t * x / (1 - gamma), first(t, level, x, gamma) + delta
        if room > 0 and room / one <= most:
            best = max(best, room * room / (2 * one))
    return best


for t, printed in ((9, 66), (13, 1500), (17, 60000)):
    n = attempts(t, 2.0 ** 20, 2.0 ** 128 / LESS)
    check(f"T = {t}, 2^20 queries of a party, 2^128 of the observer: {printed:,} attempts", printed <= n < 1.03 * printed, f"{n:.6g}")
n = attempts(17, 2.0 ** 10, 2.0 ** 95 / LESS)
check("T = 17, 2^10 and 2^95 queries: 60,000", 60000 <= n < 60200, f"{n:.6g}")
n = attempts(17, 2.0 ** 30, 2.0 ** 128 / LESS)
check("T = 17, 2^30 and 2^128 queries: 58,000", 58000 <= n < 59500, f"{n:.6g}")
delta = min(d for _, d in terms(17, 2.0 ** 20, 2.0 ** 128 / LESS, 0.0094)) * 2.0 ** 44
check("Delta is under 5,400 ell over the root of 2^128 at T = 17", 5000 < delta < 5400, f"{delta:.5g}")
n = run(17, 2.0 ** 14, 2.0 ** 132 / LESS, 2 ** 16)
check("a run, 2^14 queries of a party in each attempt and 2^132 of the observer: 26,000", 26000 <= n < 26500, f"{n:.6g}")
delta = min(d for _, d in terms(17, 2.0 ** 20, 2.0 ** 65 / LESS ** 0.25, 0.0094))
check("Delta is near 1 at 2^25 times the square of ell", 0.7 < delta < 1.2, f"{delta:.3g}")
print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if sum(seen) == (0 if CONTROLS else len(seen)) else 1)
