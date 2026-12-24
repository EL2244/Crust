#!/usr/bin/env python3
"""Writes gaussian_table.h, the alias table that samples a coefficient of the test challenge.

A 32-bit word picks one of 128 buckets (7 bits) and is compared with a threshold (25 bits).
Every value x gets an integer mass m(x), with sum 2^32 and m(x) <= (1 + delta) 2^32 chi(x).
The script prints delta and the factor (1 + delta)^(256 n) for a whole challenge."""
from decimal import Decimal, getcontext
from math import log2
from pathlib import Path

getcontext().prec = 60
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494")
S = Decimal("16.2")
TOTAL, BUCKETS = 2 ** 32, 128
ROOM = TOTAL // BUCKETS

weight = {x: (-PI * x * x / (S * S)).exp() for x in range(-200, 201)}
norm = sum(weight.values())


def masses(delta):
    return {x: int((1 + delta) * TOTAL * w / norm) for x, w in weight.items()}


low, high = Decimal(0), Decimal(1) / 2 ** 20  # the least delta whose masses reach 2^32
for _ in range(80):
    mid = (low + high) / 2
    low, high = (low, mid) if sum(masses(mid).values()) >= TOTAL else (mid, high)
mass = {x: m for x, m in masses(high).items() if m}
mass[0] -= sum(mass.values()) - TOTAL
values = sorted(mass)
assert len(values) <= BUCKETS and sum(mass.values()) == TOTAL

# Bucket i holds the value i - 64 below its threshold, and its alias from there on.
left = [mass.get(i - 64, 0) for i in range(BUCKETS)]
entry = [None] * BUCKETS
small = [i for i in range(BUCKETS) if left[i] < ROOM]
large = [i for i in range(BUCKETS) if left[i] >= ROOM]
while small:
    i, j = small.pop(), large.pop()
    entry[i] = (left[i], j)
    left[j] -= ROOM - left[i]
    (small if left[j] < ROOM else large).append(j)
for j in large:
    assert left[j] == ROOM
    entry[j] = (0, j)

check = {}
for i, (threshold, alias) in enumerate(entry):
    check[i - 64] = check.get(i - 64, 0) + threshold
    check[alias - 64] = check.get(alias - 64, 0) + ROOM - threshold
assert {x: m for x, m in check.items() if m} == mass

with open(Path(__file__).with_name("gaussian_table.h"), "w") as out:
    out.write("// Written by gaussian_table.py. Entry: alias bucket << 25 | threshold.\n#pragma once\n")
    out.write(f"constexpr int GAUSS_MAX = {max(values)};  // largest absolute value of a coefficient\n")
    out.write("alignas(64) constexpr unsigned GAUSS_TABLE[128] = {\n")
    for i in range(0, BUCKETS, 8):
        out.write("    " + " ".join(f"0x{a << 25 | t:08x}," for t, a in entry[i:i + 8]) + "\n")
    out.write("};\n")

print(f"support: {values[0]} to {values[-1]}")
print(f"log2 delta = {log2(high):.2f}")
for n in (16, 32, 64):
    print(f"n = {n}: probabilities are at most 1 + 2^{log2((1 + high) ** (256 * n) - 1):.2f} times the Gaussian's")
