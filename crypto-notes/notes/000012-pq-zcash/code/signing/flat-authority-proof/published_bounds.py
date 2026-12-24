"""Round errors of the parameter sets in shapes.txt: by Theorem I of the standard-parts design, and, for the last
level, by published proximity gaps alone, counted as in Section 8 of the page on polynomial multipliers.

It also tests the conditions on a hiding shape (G.1 there, and C.2 of the sealed-cell design), and the limit of K6 in
H.1 on the words drawn in a round. Look-ups are the extractor's, which K6 limits to 2^21."""
from math import log2
from pathlib import Path

from borrow import borrow

formula = borrow("systems/standard-parts-design/shapes.py")
published = borrow("short-proofs/reed-solomon-polynomial-multipliers/published_bounds.py")
Q = 2**64


def last_level(s):
    """The weaker of the rounds of seeds and points: by unique decoding, and up to the Johnson bound."""
    n, N, w, t, g = s.n[-1], s.dim + s.seeds - 1, s.w, s.t[-1], s.g[-1]
    points = lambda A: g - log2(((A - 1) / n)**t + t / Q**3)
    seeds = lambda A: 64 - log2(published.bad_values(n, N - 1, A, 1) + published.bad_values(n, N - 1, A, w - 1))
    unique = min(log2(Q / (n * w)), points((n + N) // 2 + 1))
    lo, hi = n // 10, n // 2                    # seeds rises with A, and points falls
    while hi - lo > n // 4000:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if seeds(mid) < points(mid) else (lo, mid)
    return unique, max(min(seeds(A), points(A)) for A in (lo, hi))


print("set              bytes   weakest  pads  log2 look-ups  published: unique  Johnson")
for line in (Path(__file__).parent / "shapes.txt").read_text().splitlines():
    name, text = line.split()
    if not name.startswith("A"):                # The shapes for ML-DSA have lanes, with rounds of their own.
        continue
    s = formula.Shape(text.split("@")[0], 0)
    s.check()
    pads = 100 + 2 * (s.nb + s.Ln + 1 + s.k[0])
    drawn = max([-(-(g + t * d) // 64) + 3 for g, t, d in zip(s.g, s.t, s.d)] + [2 * s.seeds if s.pinned else 0])
    assert pads <= 146 and drawn <= 236, name
    row = f"{name:15}{8 * s.words():7,}{-log2(max(s.errors().values())):10.2f}{pads:6}{log2(2 * sum(s.n)):15.1f}"
    print(row + ("{:19.1f}{:9.1f}".format(*last_level(s)) if s.pinned else ""))
