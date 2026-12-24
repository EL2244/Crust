"""Local tests with a free coin: three cheaters who see the honest flags first block all attempts, and no judge of flags can name them.

Run: python3 attacks-rime-free-coin-flags.py
Text: ideas/across/obstacles.md#short-arguments-near-the-main-open-problem; Proposition U2 of proofs/rime-forced.md.
Model: T signers, and each honest flag is 1 with chance p, alone. Nothing binds the coin of a flag, so each flag has a proof.
The move: put q = p^3. If the three parties that the cheaters frame all accept, the cheaters draw three honest flags given that
not all are 1. Otherwise they all send 1 with chance q / (1 - q), and else draw as before. All chances are exact fractions.
The judge compares the distribution of all flags in two worlds, with the cheaters at places 1 to 3 and at places 4 to 6.
Controls: p = 0.80, where q passes 1/2; private links, where the cheaters send their flags before they see any other.
"""
from fractions import Fraction
from itertools import product

from _mldsa65 import report

THREE = list(product((0, 1), repeat=3))


def honest(flags, p):
    out = Fraction(1)
    for f in flags:
        out *= p if f else 1 - p
    return out


def cheaters(p, seen):
    """The distribution of the cheaters' flags. seen is the flags of the framed parties, or None on private links."""
    q = p**3
    ones = 0 if seen is None or all(seen) else min(q / (1 - q), 1)
    return {f: ones if all(f) else (1 - ones) * honest(f, p) / (1 - q) for f in THREE}


def world(p, T, first, board):
    out = {}
    for framed in THREE:
        for own, chance in cheaters(p, framed if board else None).items():
            for others in product((0, 1), repeat=T - 6):
                out[(own + framed if first else framed + own) + others] = chance * honest(framed + others, p)
    return out


for kind, p, T, board in (("event", "0.79", 6, True), ("event", "0.79", 9, True), ("event", "0.5", 6, True), ("control", "0.80", 6, True), ("control", "0.79", 6, False)):
    a, b = (world(Fraction(p), T, first, board) for first in (True, False))
    assert sum(a.values()) == sum(b.values()) == 1
    passes, apart = a[(1,) * T], sum(abs(a[f] - b[f]) for f in a) / 2
    report(kind, f"T = {T}, p = {p}, {'a board' if board else 'private links'}: a pass has chance {float(passes):.3f}, the two worlds lie {float(apart):.3f} apart",
           passes == 0 and apart == 0, ("blocked with no name", "told apart"))
print(f"The move fits while p^3 <= 1/2, so up to p = {0.5**(1 / 3):.4f}.")
