"""Two openings of one seed tree: the work to find a challenge that hides every node that both openings hid."""

import random
from fractions import Fraction
from math import log2

SAMPLES = 60


def path(j, y, lanes, ell):
    """The nodes from the root to seed (j, y): prefixes of y, then intervals of lanes."""
    nodes = [("top", depth, y >> (ell - depth)) for depth in range(ell + 1)]
    first, n = 0, lanes
    while n > 1:
        left = (n + 1) // 2
        first, n = (first, left) if j < first + left else (first + left, n - left)
        nodes.append(("lanes", y, first, n))
    return nodes


def allowed_challenge(lanes, ell, limit):
    while True:
        delta = [random.randrange(2**ell) for _ in range(lanes)]
        hidden = {node for j, y in enumerate(delta) for node in path(j, y, lanes, ell)}
        if len(hidden) - 2 * lanes + 1 <= limit:
            return delta, hidden


def bits_to_cover(lanes, ell, limit):
    (delta, first), (_, second) = allowed_challenge(lanes, ell, limit), allowed_challenge(lanes, ell, limit)
    paths = [[node for node in path(j, y, lanes, ell) if node in second] for j, y in enumerate(delta)]
    deepest = list({p[-1] for p in paths} - {node for p in paths for node in p[:-1]})

    def hit(node, j):
        """The probability that the hidden seed of lane j lies below the node."""
        if node[0] == "top":
            return Fraction(1, 2 ** node[1])
        return Fraction(node[2] <= j < node[2] + node[3], 2**ell)

    # inclusion and exclusion over the nodes that the new challenge misses
    total = Fraction(0)
    for subset in range(2 ** len(deepest)):
        missed = [node for i, node in enumerate(deepest) if subset >> i & 1]
        term = Fraction((-1) ** len(missed))
        for j in range(lanes):
            term *= 1 - sum((hit(node, j) for node in missed), Fraction(0))
        total += term
    return -log2(total)


random.seed(1)
for section, lanes, ell, limit in (("C", 15, 8, 96), ("F", 19, 7, 98)):
    bits = sorted(bits_to_cover(lanes, ell, limit) for _ in range(SAMPLES))
    print(f"Section {section}, {SAMPLES} pairs of openings: median {bits[SAMPLES // 2]:.1f} bits,", end=" ")
    print(f"90th percentile {bits[SAMPLES * 9 // 10]:.1f}, largest {bits[-1]:.1f}")
