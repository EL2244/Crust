#!/usr/bin/env python3
"""Rime on a ramp with one corrupt party more than its row assumes (ideas/test-split/rime-wider.md, Limits): the share of the
hidden sum's variance that is then left.

Run: python3 rime_wider_one_more.py

Each row of rime_wider_ramp.out with triples fixes, in each part of a vector, the variance v of a piece and the variance
n_s of the noise of a group of s parties, as the integers that the crate reads. With all holder sets and f corrupt
parties the hidden sum, given all estimates, has precision 1/(H v) + sum over s of C(g, s)^2 / (C(N - f, s) n_s), where
g = N - T + 1 and H = C(N - f, g) (proofs/rime-wider.md, Lemma 3). The row sets this variance to that of one hard key.
With f + 1 corrupt parties only N - f - 1 parties are honest, and the same formula gives the variance that is left, as a
share of the row's own.

Check: at f + 1 the formula equals 1^T Theta^-1 1 from the full matrix of hidden pieces and honest groups, at 7 of 10
and 9 of 13. Control: the same matrix with one hidden piece dropped gives another value.
"""
import ast
import re
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np

RHO = (7.04, 1.403)  # deviations of a hard key in the two parts
STEP2 = 2.0 ** 20  # the integers count variance in squared steps of the grid 2^-10


def rows():
    """The rows with triples: (T, N, f, integers), read from rime_wider_ramp.out."""
    lines = (Path(__file__).parent / "rime_wider_ramp.out").read_text().splitlines()
    out = []
    for at, line in enumerate(lines):
        m = re.match(r"(\d+) of (\d+), f = (\d+), sizes \[2, 3\]:", line)
        if m:
            ints = ast.literal_eval(lines[at + 1].split("integers", 1)[1].strip())
            out.append((int(m[1]), int(m[2]), int(m[3]), ints))
    return out


def variance(N, T, f, v, noise):
    """The hidden sum's variance by Lemma 3, in the units of v and noise."""
    g, n = N - T + 1, N - f
    precision = 1 / (comb(n, g) * v) + sum(comb(g, s) ** 2 / (comb(n, s) * ns) for s, ns in noise.items())
    return 1 / precision


def brute(N, T, f, v, noise, drop=False):
    """1^T Theta^-1 1 over the hidden pieces (sets of g of the n honest parties) and all honest groups."""
    g, n = N - T + 1, N - f
    pieces = [set(p) for p in combinations(range(n), g)]
    if drop:
        pieces = pieces[1:]
    theta = np.eye(len(pieces)) / v
    for s, ns in noise.items():
        P = np.array([[1.0 if set(G) <= p else 0.0 for p in pieces] for G in combinations(range(n), s)])
        theta += P.T @ P / ns
    ones = np.ones(len(pieces))
    return ones @ np.linalg.solve(theta, ones)


shares = []
print("T of N, f | hidden variance at f, in hard keys, per part | share left at f + 1, per part")
for T, N, f, ints in rows():
    at_f, left = [], []
    for part in (0, 1):
        v = ints["v"][part]
        noise = {s: pair[part] for s, pair in ints["noise"].items()}
        here = variance(N, T, f, v, noise)
        more = variance(N, T, f + 1, v, noise)
        at_f.append(here / (RHO[part] ** 2 * STEP2))
        left.append(more / here)
        if part == 0 and N <= 13:
            exact = brute(N, T, f + 1, v, noise)
            dropped = brute(N, T, f + 1, v, noise, drop=True)
            print(f"   check at {T} of {N}, f = {f + 1}: formula {more:.6g}, matrix {exact:.6g},"
                  f" equal {abs(exact / more - 1) < 1e-9}; control with a piece dropped {dropped:.6g},"
                  f" equal {abs(dropped / more - 1) < 1e-9}")
    shares += left
    print(f"{T} of {N}, f = {f} | {at_f[0]:.4f}, {at_f[1]:.4f} | {left[0]:.3f}, {left[1]:.3f}")
print(f"range of the share left: {min(shares):.2f} to {max(shares):.2f}")
