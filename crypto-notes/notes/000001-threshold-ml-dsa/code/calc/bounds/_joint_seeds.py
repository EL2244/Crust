"""The bounds that the scripts for proofs/lower-bounds/joint-seeds.md share, in bits for the whole nonce."""
import math
from functools import cache

import numpy as np

Q, N = 8380417, 1280
J = np.arange(1, 200001)
GRID = np.concatenate([np.arange(1.01, 8, 0.01), np.arange(8, 400)])


def pair(deficit, w=2 ** 20):
    """Theorem 4 of joint.md for one pair with all calls charged to one side, and Theorem 7: w points, one deficit for both sides."""
    return N * math.log2(1 / (1 + 1 / w - 2 ** (-deficit / N))) - deficit


@cache
def free(w):
    """log2(q / (w Sigma_a)) for each exponent a of GRID."""
    a = np.abs(np.sin(np.pi * J * w / Q) / (w * np.sin(np.pi * J / Q)))
    tail = lambda t: 2 * (Q / (2 * w * 2e5)) ** t * 2e5 / (t - 1)  # the terms past J, by sin(pi x) >= 2 x
    return np.array([math.log2(Q / (w * (1 + 2 * float((a ** t).sum()) + tail(t)))) for t in GRID])


def seeds(arcs, deficit, charged=True):
    """Theorem 10 at its best exponent in GRID, one deficit for both sides. arcs is a number of points, or a list of (coordinates, points)."""
    total = sum(count * free(w) for count, w in (arcs if isinstance(arcs, list) else [(N, arcs)]))
    return float(max(total - (GRID - 1) * deficit * charged))


def gyre_nonce():
    """Points and deficit of floor(xi / 8) less a mask on 576 values, for xi uniform modulo q (specs/gyre.md, A.1 and A.5)."""
    top = np.full((Q - 1) // 8 + 1, 8 / Q)
    top[-1] = 1 / Q
    sums = np.concatenate([np.zeros(576), np.cumsum(top), np.ones(575)])
    mass = (sums[576:] - sums[:-576]) / 576
    return len(mass), N * (math.log2(len(mass)) + float(mass @ np.log2(mass)))
