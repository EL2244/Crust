"""Circuits in the clear with counts of products and levels, and the price of one party, for stateless_dealing_costs.py."""
import json
import re
import sys
from pathlib import Path

import numpy as np

Q, N, F, L, K = 8380417, 25, 8, 1280, 1536
MASK, PART, PLAIN, CHOSEN = (N - F - 2) / (N - F), (2 * F + 1) / N, (F + 1) / N, (N - F - 1) / N      # elements sent for a mask, a product, a plain value and a value that one dealer chooses
HERE, bad = Path(__file__).resolve().parent, []
_gyre = (HERE / "../gyre/circuit.out").read_text()
GYRE = json.loads(_gyre[_gyre.index("\n{"):])      # products and pass rate of the Gyre circuit
HINTS = float(re.search(r"more than 55 hints, %: (\S+)", (HERE / "../bounds/reductions.out").read_text())[1]) / 100
BITS, TRITS, SLOTS = 23 * (L + K + 14) + 6 * L + K + 4 * K, 2 * (L + K), L + K + 14      # kept values of specs/gyre.md, A.5
LEVEL, CHECK = (N - F - 2 + 1) * 8, 2 * (N - 2 * F - 1 + 1) * 8      # elements for the test of a dealing and for a check, in the field of degree 8: corrections and a point
# The signer on checked seeds: a mask for each value of the tape (under a move or a product), a part for each product and each move, D, psi, psi' and E, ten dealings and six checks.
SEEDED = GYRE["total"] * (MASK + PART) + (BITS + 3 + TRITS + 3 + SLOTS) * PART + (K + K + L) * PLAIN + 308 + 10 * LEVEL + 6 * CHECK
HEAD = f"\n{'':<58}{'MB per signature':>17}{'times the first row':>21}"


def check(name, holds, control):
    print("ok  " if holds and not control else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    bad.extend([] if holds and not control else [name])


def row(name, elements, last, rate, more=0):
    """An attempt sends these elements of 23 bits and more bytes, and the last opening runs once."""
    price = lambda elements, last, rate, more: ((elements * 23 / 8 + more) / rate + last * 23 / 8) / 1e6
    mb = price(elements, last, rate, more)
    print(f"{name:<58}{mb:17.1f}{mb / price(SEEDED, 640, GYRE['accept'], 0):21.1f}")


class V:
    """A hidden value, on many trials at once, with the level of products after which it is held."""

    def __init__(s, v, level=0): s.v, s.level = v % Q, level
    def __add__(s, o): return V(s.v + o.v, max(s.level, o.level)) if isinstance(o, V) else V(s.v + o, s.level)
    def __mul__(s, k): return V(s.v * (k % Q), s.level)      # by a public number
    def __sub__(s, o): return s + o * -1
    def __rsub__(s, o): return s * -1 + o
    __radd__, __rmul__ = __add__, __mul__


class Box:
    def __init__(s): s.products = 0

    def mul(s, a, b):
        s.products += 1
        return V(a.v * b.v, max(a.level, b.level) + 1)

    def pairs(s, bits): return [s.mul(a, b) for a, b in zip(bits[0::2], bits[1::2])]

    def compare(s, bits, pairs, thr, equal=False):
        """[R >= thr] by Algorithm 3 of specs/exact-circuit.md, for an odd number of bits. With equal it gives [R > thr] and [R = thr]."""
        parts = []
        for j, p in enumerate(pairs):
            lo, hi, d = bits[2 * j], bits[2 * j + 1], thr >> 2 * j & 3
            one = [1 - lo - hi + p, lo - p, hi - p, p]
            parts.append((sum(x * (1 * ((v > d) | (v == d) & (j == 0 and not equal))) for v, x in enumerate(one)), sum(x * (1 * (v == d)) for v, x in enumerate(one))))
        top, d = bits[-1], thr >> len(bits) - 1
        parts.append((top * (1 - d), top * d + (1 - top) * (1 - d)))

        def join(i, n):
            if n == 1:
                return parts[i]
            low, high = join(i, (n + 1) // 2), join(i + (n + 1) // 2, n // 2)
            return high[0] + s.mul(high[1], low[0]), s.mul(high[1], low[1]) if i or equal else None
        return join(0, len(parts)) if equal else join(0, len(parts))[0]


def number(bits): return sum(b * 2 ** i for i, b in enumerate(bits))
