#!/usr/bin/env python3
"""A release's draws: the rate at which a run finishes, the samplers' tables, and the time with true randomness.

Reads tests/release_counts.out and times/randomness_times.out. Run: python3 -B randomness.py > randomness.out
"""

import re
from math import log2, pi, sqrt
from statistics import median

counts = open("tests/release_counts.out").read().split("without the cap")
times = open("times/randomness_times.out").read()
p = 2**254 + 45560315531419706090280762371685220353
N = 2**17


def number(pattern, text):
    return float(re.search(pattern, text).group(1))


print("The probability that a run gives an output, for a hash with uniform outputs")
squares = {0: 1.0}  # the law of the squared norm of one challenge
for _ in range(64):
    step = {}
    for a, q in squares.items():
        for x, r in ((0, 0.2), (1, 0.4), (4, 0.4)):
            step[a + x] = step.get(a + x, 0) + q * r
    squares = step
capped = sum(q for a, q in squares.items() if a <= 170) ** 31
in_range = (1 + 2**-21) ** -2047
words = 21 * (p % 5**96) / p
print(f"  Y out of range {1 - in_range:.5f}; a word of the blinding step's c out of range 2^{log2(words):.1f}")
for name, cap, text in (("with the cap", capped, counts[0]), ("without", 1, counts[1])):
    attempts = number(r"last run: mean ([\d.]+)", text)
    dropped = (1 - 1 / attempts) ** 64
    print(
        f"  {name}: above the cap {1 - cap:.4f}; 64 attempts dropped 2^{log2(dropped):.0f};"
        f" together {cap * in_range * (1 - dropped) * (1 - words):.4f}, counted {number(r'rate ([\d.]+)', text):.4f}"
    )

print("The samplers' tables (fold-check/bounds.out has the cut tails)")
draws = 24 * N + 3 * N * 64
rounding = log2(draws * 500) - 192
print(f"  at most 2^{log2(draws):.1f} draws in a run, on tables of under 500 entries of 192 bits: 2^{rounding:.0f}")
bits = lambda x: 1 - pi * x / 0.6931471805599453
print(f"  cosets of 16 Z at width 154 weigh the same within 2^{bits((154 / 16) ** 2):.0f}")
s1 = 8750 / sqrt(4161)
print(f"  width 8750 as x1 + 8 x2 + 64 x3 at width {s1:.1f}: within 2^{bits(s1**2 / 65):.0f} a cell")

print("True randomness")
mb = number(r"generator: mean ([\d.]+)", counts[0])
rate = median(float(x) for x in re.findall(r"RDSEED: ([\d.]+)", times))
seeded, pooled = (
    median(float(x) for x in re.findall(label + r" +n \d+ [\d.]+ / ([\d.]+)", times)) for label in ("stream", "pool")
)
print(f"  {mb:.1f} MB = 2^{log2(mb * 1e6 / 64):.1f} blocks of ChaCha20; at {rate} MB per second, {mb / rate:.2f} s")
print(f"  a release takes {seeded:.0f} ms from the key stream, so {seeded / 1000 + mb / rate:.1f} s with RDSEED")
print(f"  XOR with a stored pool: {pooled:.0f} ms, a difference of {pooled - seeded:.0f} ms")
