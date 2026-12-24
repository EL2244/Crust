"""Lines for large f (proofs/large-lines.md): circulant codes, their additions, and counts of gates for cores and for exact lines.

A code (M, f, R, E) has the lines x1 + (X^R[0] x2 + X^R[1] x3 + ...) prod(1 + X^e for e in E) modulo X^M - 1. Dealer i holds entry i of each x.
large_codes.py tests that the columns outside any f dealers have rank M modulo 8380417 and modulo 1021.
"""
from itertools import product
from math import ceil

from _cores import Q, column_shows

CODES = {      # holders, corrupt: (dealers, R, E)
    (25, 8): (25, (11,), (1, 3, 17)), (25, 9): (25, (9,), (1, 18, 21, 3)), (25, 10): (25, (23,), (1, 20, 14, 24)), (25, 11): (25, (11, 13), (1, 10, 7)), (25, 12): (25, (15, 0), (23, 16, 22)),
    (34, 11): (32, (6,), (17, 25, 3, 25)), (40, 13): (32, (4, 23), (1, 3, 15)), (50, 16): (48, (8,), (5, 22, 31, 26, 1)), (64, 21): (64, (49, 54), (62, 37, 38, 9)),
    (100, 33): (97, (27, 60, 84), (1, 43, 26, 94))}
USED = {25: 24, 32: 32, 48: 48, 64: 64, 97: 96}      # lines that a group uses, so that groups fill a block of 768 places


def shape(code):
    M, R, E = code
    return dict(dealers=M, numbers=1 + len(R), additions=len(R) + len(E), weight=1 + len(R) * 2 ** len(E))


def core(code, places, lines=None):
    """One line of a core. places: digits below the top four in each adder, from the inner sum to the last one. A sum drops low digits before the next adder.
    Gives kept bits, products, digits that dealers enter as wires (inner numbers, x1), and the points that the window loses by Lemma 3 (without the 16 of the cells)."""
    M, R, E = code
    lines, r, steps = lines or USED[M], len(R), len(E) + (len(R) > 1)
    places = [places] * steps if isinstance(places, int) else list(places)
    assert len(places) == steps and all(a >= b for a, b in zip(places, places[1:]))
    ops = [r] * (r > 1) + [2] * (len(E) - 1) + [3]
    kept = rows = 0
    gap, at = r * 2 ** (23 - places[0]), places[0]      # a node lies under 'gap' above q / 2^b times its index
    for i, (n, b) in enumerate(zip(ops, places)):
        gap += Q / 2 ** b - Q / 2 ** at
        at, share, cols = b, 1 if i == steps - 1 else M / lines, [n] * (b + 4)
        kept += share * column_shows(cols)
        rows += share * (column_shows(cols) + (n - 1) + (n > 2) * (n - 2))
        gap = gap if i == 0 and r > 1 else 2 * gap
    gap += 2 ** (23 - at)
    w = shape(code)["weight"]
    return dict(kept=kept, rows=rows, inner=places[0], last=at, cut=ceil(gap - Q / 2 ** at) + w, numbers=1 + r * M / lines, weight=w, places=places)


def best_core(code, loss=1536 / Q, extra=0.0, graded=True, middle=5):
    """The widths with the least (kept + extra) / (1 - cut)^1536. The last adder keeps at least 'middle' digits below the top."""
    steps = len(code[2]) + (len(code[1]) > 1)
    plans = [[b] * steps for b in range(16, 24)]
    if graded:
        plans = [[b - sum(d[:i]) for i in range(steps)] for b in range(17, 24) for d in product((0, 1, 2), repeat=steps - 1)]
    return min((core(code, p) for p in plans if p[-1] >= middle), key=lambda c: (c["kept"] + extra) / (1 - c["cut"] / Q) ** 1536)


def exact(code):
    """The code in the form of _exact_gates.py."""
    from _exact_gates import circulant
    M, R, E = code
    return circulant(M, None, R[0], [(r - R[0]) % M for r in R[1:]], [(e, 1) for e in E])


if __name__ == "__main__":
    for key, c in CODES.items():
        flat, gr = best_core(c, extra=40, graded=False), best_core(c, extra=40)
        print(key, shape(c), "| flat b %d: %.0f kept, cut %.0f | graded %s: %.0f kept, cut %.0f" % (flat["last"], flat["kept"], flat["cut"], gr["places"], gr["kept"], gr["cut"]))
