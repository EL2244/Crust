#!/usr/bin/env python3
"""The quorum lock: sizes, and the length of tags by Lemma 3 of proofs/quorum-lock.md.

Run: python3 code/calc/chain/quorum-lock.py
"""
from math import comb, log2


def level(n, bits, failure=40):
    """log2 of the calls at one pair of parties up to which the tags are sound, but for a chance of 2^-failure."""
    f = (n - 1) // 3
    fit = n - f - (f // 2 + 1) + 1
    ways = 3 * f * comb(n, f + 1) * comb(n - f - 1, fit - f - 1)
    calls = bits + (bits * (fit - f - 1) - log2(ways) - failure) / (f + 1)
    assert calls >= bits + log2(fit), "the lemma needs this many calls"
    return calls


sizes = (4, 7, 10, 25, 100, 200)
print("the salt of 128 bits allows 2^88 calls at a failure of 2^-40")
for bits in (64, 72, 80, 128):
    worst = min(range(4, 201), key=lambda n: level(n, bits))
    print(f"tags of {bits} bits: least level {level(worst, bits):.1f} at N = {worst};",
          " ".join(f"{n}: {level(n, bits):.1f}" for n in sizes))
for n in sizes:
    f = (n - 1) // 3
    print(f"N = {n}: row {26 * (f + 1)}, tags {10 * n}, lock {40 + 26 * (f + 1) + 10 * n}, share {156 * (n + 1) + 32} bytes;",
          f"tests at most {(f + 1) // 2 + 2}")
