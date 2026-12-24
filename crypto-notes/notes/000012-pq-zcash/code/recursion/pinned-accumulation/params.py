#!/usr/bin/env python3
"""The low-rate and short parameters, and what partial windows and caps add."""

from math import comb, log2

from bounds import FOLD, report

CAPS, PINS = (416, 625, 625, 416), (4, 12, 8)
report("low-rate", 12, 14, 82944, CAPS, 1000, PINS, 18)
report("short", 21, 11, 106496, CAPS, 1000, PINS, 9)
report("low-rate without caps", 12, 14, 82944, (1000,) * 4, 1000, PINS, 18)

# Full windows alone, as in Guruswami and Rudra, at the low-rate code.
N, k, l = 12 * 3**14, 82944, 1000
for s in (2, 3, 4):
    best = N
    for stretch in (1, 1.05, 1.2, 1.5):
        delta = int((k - 1) * l * stretch)
        mon = sum(comb(b + s - 1, s - 1) * (delta - (k - 1) * b + 1) for b in range(l + 1))
        mu = 1
        while N * (FOLD - s + 1) * comb(mu + 1 + s, s + 1) < mon:
            mu += 1
        best = min(best, delta // (mu * (FOLD - s + 1)) + 1)
    print(f"full windows alone, s = {s}: {log2(N / best):.2f} bits per query")
print(f"spoiled accumulator passes the low-rate sampling decider with probability {(11 / 12) ** 16:.3f}")
