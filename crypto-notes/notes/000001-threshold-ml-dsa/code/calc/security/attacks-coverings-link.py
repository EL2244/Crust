"""The engine on coverings: the link shows the numbers of an honest dealer, unless all values that it makes known to this dealer are owned (rule (O3) of proofs/seed-engine-coverings.md).

Run: python3 attacks-coverings-link.py        (a few seconds)
Nine holders, two of them corrupt, hold seeds on the twelve lines of the affine plane of order three. Owned values come from all 84 sets of three, which separate.
A dealer has nine numbers under q, whose bits enter under owned masks. The link has nine sums, so it fixes nine numbers, and on more it gives nine equations. It sends the messages of the link up to its quotients (proofs/seed-engine.md, section 3), and nobody lies.
Ideal: the set-up and the first coin. Each number stands in a tie of its own, and the tree with its masks is left out. A pair reads the public lists and its own seeds. The judge compares with the true numbers.
"""
import hashlib
import sys
from fractions import Fraction
from itertools import combinations

import numpy as np

import _mldsa65 as M

Q, rng, bad = M.Q, np.random.default_rng(1), []
LINES = sorted({frozenset(3 * ((x + t * u) % 3) + (y + t * v) % 3 for t in range(3)) for x in range(3) for y in range(3) for u, v in ((0, 1), (1, 0), (1, 1), (1, 2))}, key=sorted)
ALL = [frozenset(U) for U in combinations(range(9), 3)]
SEEDS = {U: rng.bytes(32) for U in ALL}


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    if not holds: bad.append(text)


def known(family, p, label, who, bits=None):
    """A value known to p sums the pieces of all members without p. Those who ask add the pieces whose seeds they hold."""
    out = 0
    for U in family:
        if p not in U and not who <= U:
            x = int.from_bytes(hashlib.shake_256(SEEDS[U] + repr((p, label)).encode()).digest(16), "little")
            out = out ^ x % (1 << bits) if bits else (out + x) % Q
    return out


def link(p, plain):
    """The public messages of dealer p. The values named in plain come from the lines."""
    on = lambda name: LINES if name in plain else ALL
    V, weights = [int(x) for x in rng.integers(0, Q, 9)], [[int(x) for x in row] for row in rng.integers(0, Q, (9, 9))]
    nu, Z = [known(on("nu"), p, ("nu", t), {p}) for t in range(9)], [sum(a * v for a, v in zip(row, V)) for row in weights]
    notes = [(z - n) % Q for z, n in zip(Z, nu)]
    return V, dict(weights=weights, notes=notes, V=[v ^ known(ALL, p, ("V", l), {p}, 23) for l, v in enumerate(V)], N=[n ^ known(on("N"), p, ("N", t), {p}, 23) for t, n in enumerate(nu)],
                   k=[(z - e - n) // Q + 1 ^ known(on("k"), p, ("k", t), {p}, 43) for t, (z, e, n) in enumerate(zip(Z, notes, nu))])


def over_q(m, nu): return M.solve(np.array(m["weights"]), (np.array(m["notes"]) + np.array(nu)) % Q)[0].tolist()
def over_reals(m, k):
    """Z lies within q/2 of a known number, so the weights fix each number but for its last bits."""
    A = [[Fraction(a) for a in row] + [Q * (x - 1) + e + Q // 2] for row, x, e in zip(m["weights"], k, m["notes"])]
    for c in range(9):
        A[c] = [x / A[c][c] for x in A[c]]
        A = [row if r == c else [x - row[c] * y for x, y in zip(row, A[c])] for r, row in enumerate(A)]
    return [round(row[9]) for row in A]


READ = dict(V=lambda m, p, C, F: [v ^ known(ALL, p, ("V", l), C, 23) for l, v in enumerate(m["V"])], nu=lambda m, p, C, F: over_q(m, [known(F, p, ("nu", t), C) for t in range(9)]),
            N=lambda m, p, C, F: over_q(m, [n ^ known(F, p, ("N", t), C, 23) for t, n in enumerate(m["N"])]), k=lambda m, p, C, F: over_reals(m, [x ^ known(F, p, ("k", t), C, 43) for t, x in enumerate(m["k"])]))
for way, text, within in (("nu", "the residues nu", 0), ("N", "the masks of the bits of N", 0), ("k", "the masks of the quotients", 255), ("V", "", 0)):
    for plain in ([way], []) if text else ([],):
        read = {}
        for p in range(9):
            V, m = link(p, plain)
            for C in map(frozenset, combinations(set(range(9)) - {p}, 2)):
                if max(abs(a - b) for a, b in zip(V, READ[way](m, p, C, LINES if plain else ALL))) <= within: read.setdefault(C, []).append(p)
        third = all(len(x) == 1 and C | set(x) in LINES for C, x in read.items())
        gain = "%d of 36 pairs read all nine numbers of an honest dealer%s" % (len(read), " to within 255" * bool(within))
        check(("%s on the lines: %s, the third on their line" % (text, gain)) if plain else "control, %s: %s" % ("all owned, the same move" if text else "the masked bits of the numbers", gain), third and len(read) == 36 * bool(plain))
sys.exit(bool(bad))
