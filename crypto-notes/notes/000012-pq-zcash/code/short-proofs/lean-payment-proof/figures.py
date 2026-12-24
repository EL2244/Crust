#!/usr/bin/env python3
"""Round errors and bytes of the measured proofs, estimates on another statement, and the bound on cipher nodes."""

import os
import re
from math import ceil, factorial, log2, sqrt

import shapes

HERE = os.path.dirname(os.path.abspath(__file__))
runs = "".join(open(os.path.join(HERE, f)).read() for f in ("shake.out", "aes.out"))
found = re.findall(
    r"^(\S.*)\n.*array of (\d+), front of (\d+).*\n  n = 2\^(\d+), k1 = (\d+), k2 = (\d+), q = (\d+),"
    r" (\d+) samples, (\d+) rows: .* mean size (\d+)",
    runs,
    re.M,
)
measured = {}
print("The measured proofs: errors before grinding, for eps = 2^-127, and mean bytes")
for name, *numbers in found:
    array, front, lg_n, k1, k2, q, l, rows, size = map(int, numbers)
    shapes.set_columns(2**lg_n)
    assert shapes.full_rank(k1, k2, q)
    parts = shapes.opening_bytes(k1, k2, q, l, rows, False) | {"front": 16 * front}
    best = shapes.best_shape(array, front, False, least_rows=16)
    measured[name] = size
    print(f"{name}\n  {shapes.describe(k1, k2, q, l, rows)}")
    print(
        "  " + ", ".join(f"{a} {b:.0f}" for a, b in parts.items()) + f"; total {sum(parts.values()):.0f},"
        f" measured {size}, best shape {best[0]:.0f}; hidden bits in a column {16 * (rows - 5)}"
    )
shapes.set_columns(2**16)


def keccak(calls, words, glue, bits, salt):
    """Bytes for a relation of Keccak calls, with 'words' witness elements beside the committed states."""
    rounds = [
        ceil(log2(ceil((64 * lanes * calls + g) / 128) + 1)) for lanes, g in [(62, 0)] + [(65, 0)] * 4 + [(65, glue)]
    ]
    front = sum(7 + 2 * m + 2 for m in rounds) + 7
    array = 25 * calls + words + front - 12 + 18
    size, k1, k2, q, l, rows = shapes.best_shape(array, front, False, bits)
    # one byte for each round of the front
    nonces = (1 + sum(7 + m + 1 for m in rounds) + 7) if bits > 127 else 0
    return size + nonces + salt * q


print("\nOn the standalone proof's payment: 55 calls with ten input words each, 27 further words, 494 products of glue")
steps = [
    ("132-bit rounds, leaves salted with 64 bytes", keccak(55, 577, 494, 132, 64)),
    ("132-bit rounds, no salts", keccak(55, 577, 494, 132, 0)),
    ("127-bit rounds, no salts", keccak(55, 577, 494, 127, 0)),
]
steps += [(n + " (measured)", measured[n]) for n in ("SHAKE128, no table", "SHAKE128", "Omega nodes", "Cipher nodes")]
for (name, size), before in zip(steps, [None] + [s for _, s in steps]):
    print(f"  {name:46}{size:7.0f}" + (f"{size - before:+7.0f}" if before else ""))

print("\nWith the device's signature")
for pay in ("SHAKE128", "Omega nodes", "Cipher nodes"):
    for name, size in measured.items():
        if name.startswith("Device") and ("SHAKE" in name) == ("SHAKE" in pay):
            print(f"  {pay} and {name}: {measured[pay] + size}")

print("\nProposition (knowledge), eps = 2^-127")
x = (sqrt(7) - 2) / 3  # Q/2^128, the positive root of 2x + 1.5x^2 = 1/2
print(f"  the bound is 1/2 at Q = 2^{128 + log2(x):.2f}")

print("\nLemma (nodes)")
for lg_queries, kappa in ((122.4, 20), (105.3, 6)):
    Q = 2**lg_queries
    p = 1 / (2**128 - 4 * Q)
    bound = (
        Q**2 / 2**256
        + 16 * Q**2 * p / 2**128
        + kappa * Q * p
        + 2**129 * (4 * Q * p) ** (kappa + 1) / factorial(kappa + 1)
    )
    print(f"  Q = 2^{lg_queries}, kappa = {kappa}: 2^{log2(bound):.2f}")
