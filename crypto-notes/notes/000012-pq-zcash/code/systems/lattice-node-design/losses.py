#!/usr/bin/env python3
"""The losses beside the bounds of Appendices F and G: joint sessions, ids, delay, eviction, tries and strict time.

Run: python3 -B losses.py > losses.out
"""

from math import comb, log2, sqrt

p = 2**254 + 45560315531419706090280762371685220353

print("Theorem J2: log2 of 2 eps_H + eps_s + eps_adm for each release")
for name, hide, adm in [("no cap", 130.6, 136), ("with the cap", 129.9, 135.2)]:
    print(f"  {name}: {log2(2 * 2**-hide + 2**-136 + 2**-adm):.2f}")
word, pairs = 2 * (p - 2**254) / p, 91 * 90
print(f"  log2 of 2 (p - 2^254) / p: {log2(word):.2f}; times {pairs} encapsulations: {log2(pairs * word):.2f}")

print("Retries: log2 of the birthday bound on 8-byte ids")
print(f"  a million codes: {log2(10**12 / 2**65):.2f}")


def short(m, k, fail):
    """The probability that m tries hold fewer than k successes."""
    return sum(comb(m, j) * (1 - fail) ** j * fail ** (m - j) for j in range(min(k, m + 1)))


def overrun(steps, fail=0.464, again=0.56):
    """A round of three padded steps and two others, where each further attempt of the masking step takes a step."""
    m = max(steps - 2, 0)
    return sum((1 - again) * again**a * short(m - a, 3, fail) for a in range(m + 1)) + again ** (m + 1)


print("Retries: the delay at 60 ms per step, with each further attempt of the masking step counted as a step")
# 2.27 is the mean number of attempts in tests/release_counts.out
print(f"  an attempt fails with probability 1 - 1/2.27 = {1 - 1 / 2.27:.2f}")
print("  log2 of an overrun at 1, 2, 4, 10 s:", " ".join(f"{log2(overrun(1000 * s // 60)):.1f}" for s in (1, 2, 4, 10)))
steps = next(m for m in range(5, 1000) if overrun(m) <= 2**-136)
print(f"  delay for 2^-136: {steps * 0.06:.1f} s")

print("Relay: a full pool of 16B under 4B entries per block; probability that a stay ends in a block")
for c in (1, 3):
    evicted, mined = 3 / 16, 1 / (16 * c)
    print(f"  {c} cells: {mined / (mined + evicted):.2f}")

print("One step of the fold with 64 tries of round 5: log2 of the first three terms")
for name, mu, degree, first in [
    ("Poseidon variant, with the cap", 1, 64719, 201),
    ("Poseidon variant, no cap", 129, 64719, 201),
    ("standard variant", 129, 64874, 212),
]:
    total = 2**-135 + 64 * 31 * mu / 5**64 + (degree + 63 * first) / p
    print(f"  {name}: {log2(total):.2f}")

print("The solver in strict time")
runs = log2(99) + 135
print(f"  log2 of the runs for d = 2^-135: {runs:.1f}")
for name, block in [("digest", 556), ("commitment key", 779)]:
    cost = 0.292 * block
    term = lambda t: log2(2 * sqrt(99)) + (t - cost) / 2  # log2 of 2 sqrt(99 T / C) at T = 2^t
    half = cost - log2(99) - 4
    print(
        f"  {name}, block size {block}: log2 C {cost:.1f}, less the runs {cost - runs:.1f};"
        f" log2 of the term at T = 1 {term(0):.1f}, at T = 2^40 {term(40):.1f}; it is 1/2 at log2 T = {half:.1f}"
    )
