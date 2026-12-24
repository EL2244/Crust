#!/usr/bin/env python3
"""Group sizes for sum-checked value commitments (Section C), and the example after Theorem 1.

Bytes are rounded down.
"""
import sys
from math import erfc, log2, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "shared"))
from lattice_size import core_svp, delta

BLOCKS = (638, 438)  # the SIS block size of ML-DSA-65, and the block size that costs 2^128


def levels(k):
    """The largest a with 2^(a-1) <= k."""
    return k.bit_length()


def lower_bound(k, lam):
    """Theorem 2a: log2 |G| exceeds this."""
    a = levels(k)
    return a * (lam - a - 6) + 1


def list_search(k, cost, quantum=False):
    """Bits cleared by merging 2^a lists of 2^(cost - a) entries."""
    a = levels(k)
    return (a + 1 + quantum) * (cost - a)


def rounded_gaussian(mean):
    """Pr[c != 0] and E c^2 for the rounded Gaussian c with E|c| = mean."""
    low, high = 0.0, 2 * mean + 1
    for _ in range(40):
        sigma = (low + high) / 2
        tails = [erfc((j - 0.5) / (sigma * sqrt(2))) for j in range(1, int(10 * sigma) + 2)]  # Pr[|c| >= j]
        low, high = (sigma, high) if sum(tails) < mean else (low, sigma)
    return tails[0], sum((2 * j + 1) * t for j, t in enumerate(tails))


def reduction(block, length):
    """The largest log2 |G| with delta^r (|G| sqrt(d))^(1/r) <= length(d) at rank r = d - 1, and its d."""
    step = log2(delta(block))
    return max(((d - 1) * (log2(length(d)) - (d - 1) * step) - log2(d) / 2, d) for d in range(block + 1, 1500))


print("Theorem 2a, and list search at cost 2^128")
print("     k  bits(128)  bytes(128, 192, 256)  Wagner  quantum")
for k in (2, 4, 8, 16, 64, 256, 2048):
    sizes = "".join(f"{lower_bound(k, lam) // 8:7}" for lam in (128, 192, 256))
    print(f"{k:6}{lower_bound(k, 128):11} {sizes}"
          f"{list_search(k, 128) // 8:8}{list_search(k, 128, True) // 8:9}")

print("\nOther forms of the bound, bytes for k = 4, 16, 2048")
for name, bound in (
    ("lambda = 64", lambda a: a * (64 - a - 6) + 1),
    ("memory for 2^80 list entries", lambda a: a * (80 - a - 3) + 1),
    ("repeats rejected, kappa_0 <= 2^-128", lambda a: a * (128 - 2 * a - 5) + 1),
):
    print(f"  {name}:", *(bound(levels(k)) // 8 for k in (4, 16, 2048)))
memory = next(l for l in range(128) if 3 * (l - 3 - 3) + 1 >= 256)
print(f"  memory at which the bound for k = 4 reaches 256 bits: 2^{memory} entries")

for block, terms in zip(BLOCKS, ((256, 512, 2048, 4095), (256, 270, 280, 512, 2048, 4095))):
    cost = round(core_svp(block))
    print(f"\nWith repeats: block size {block}, cost 2^{cost}, root Hermite factor {delta(block):.5f}")
    print("     k  Wagner  reduction    d  nonzero  reduction with sum of squares <= 2k")
    for k in terms:
        bits, d = reduction(block, lambda d: sqrt(d * rounded_gaussian(2 * k / d)[1]))
        nonzero = rounded_gaussian(2 * k / d)[0]
        squares, _ = reduction(block, lambda d: sqrt(2 * k))
        print(f"{k:6}{list_search(k, cost) // 8:8}{int(bits // 8):11}{d:5}{nonzero:9.2f}{int(squares // 8):11}")

gap = log2((1 / 2 - 1 / 50 - 2 / 6) / (400 * 6**2)) / 2
print(f"\nTheorem 1(c) at delta = 1/6 and beta + gamma/2 <= 1/50: log2 z >= lambda/2 - {-gap:.2f}, "
      f"{64 + gap:.1f} at lambda = 128")
