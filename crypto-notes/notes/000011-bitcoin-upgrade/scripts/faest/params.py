"""Signature size and signer's grinding work for any FAEST v3 parameter set."""

from functools import cache
from math import comb

import numpy as np

from crt import gate_count

WITNESS_BYTES = {
    "aes": 120,
    "em": 80,
    "variant-aes": 320,
    "variant-em": 280,
    "naest2-aes": 240,
    "naest2-em": 160,
    "naest3-aes": 320,
    "naest3-em": 280,
}
STANDARD = {
    "FAEST-128s": ("aes", 11, 7, 102),
    "FAEST-128f": ("aes", 17, 8, 108),
    "FAEST-EM-128s": ("em", 11, 7, 103),
    "FAEST-EM-128f": ("em", 17, 8, 105),
}


def size(relation, tau, grind, t_open):
    """The formula of the specification's section 3.1, in bytes."""
    per_vector = WITNESS_BYTES[relation] + (32 if relation.endswith("em") else 48)
    return tau * per_vector + 10 * ((gate_count(tau, grind) + 7) // 8) + 16 * t_open + 196


def leaves(tau, grind):
    """The number of leaves in the seed tree."""
    depth, larger = divmod(128 - grind, tau)
    return (tau + larger) << depth


@cache
def count(tree, tau):
    """Map (a, b) to the number of ways to hide a leaves of kind 0 and b of kind 1, by nodes hidden."""
    if tree in (0, 1):
        return {(0, 0): np.ones(1), (1 - tree, tree): np.array([0.0, 1.0])}
    out = {}
    left, right = (count(child, tau) for child in tree.children)
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            if 0 < a + b + c + d <= tau:
                z = np.convolve(x, y)
                out.setdefault((a + c, b + d), np.zeros(256))[1 : len(z) + 1] += z[:255]
    return {(0, 0): np.ones(1), **{k: np.trim_zeros(v, "b") for k, v in out.items()}}


@cache
class Node:  # cached, so that equal subtrees are one object
    def __init__(self, *children):
        self.children = children


@cache
def opening_cdf(tau, grind):
    """Entry t is the probability that an opening has at most t nodes.

    The tree's first tau * 2^depth leaves interleave all vectors, and the rest interleave the
    second halves of the larger vectors. We treat the hidden leaves as a uniform subset of each
    part. In fact neighbors always belong to different vectors, so this slightly overstates the work.
    """
    depth, larger = divmod(128 - grind, tau)
    total, first = leaves(tau, grind), tau << depth

    def build(n):
        lo, hi, height = n, n, 0
        while hi < total:
            lo, hi, height = 2 * lo, 2 * hi + 1, height + 1
        if lo < total or lo < total + first <= hi:
            return Node(build(2 * n), build(2 * n + 1))
        tree = int(lo >= total + first)
        for _ in range(height):
            tree = Node(tree, tree)
        return tree

    ways, pdf = count(build(1), tau), np.zeros(256)
    for b in range(larger + 1):
        x = ways[tau - b, b]
        pdf[: len(x)] += comb(larger, b) / 2**larger * x / x.sum()
    return np.cumsum(pdf[2 * tau - 1 :])


def tries(tau, grind, t_open):
    """Expected number of challenges that the signer hashes."""
    p = opening_cdf(tau, grind)[t_open]
    return 2**grind / p if p else float("inf")


def sign_ms(timing, tau, grind, t_open):
    """Expected signing time, from a line of bench.c's output."""
    return (
        timing["sign_base_ms"]
        + tries(tau, grind, t_open) * (timing["try_ns"] + timing["open_ns"] / 2**grind) / 1e6
    )
