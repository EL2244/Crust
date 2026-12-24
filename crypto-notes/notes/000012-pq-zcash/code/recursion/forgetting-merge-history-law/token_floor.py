#!/usr/bin/env python3
"""The birthday attack of Theorem 15(c) on the cut token, at toy sizes: field F_p, t-bit tags, ideal oracle."""

import random
from math import ceil, log2


def attack(t, p):
    """One attack. Returns whether it succeeds, and its number of queries."""
    h = (t + log2(p)) / 2
    if log2(p) <= t:  # one false child, whose tag all parents take
        masks, parents, queries = {random.randrange(p)}, p, 1
    else:  # many false children with one tag
        masks, parents, queries = set(), ceil(2**h), 0
        for _ in range(ceil(2 ** (h - t))):
            queries += 1
            while random.getrandbits(t):
                queries += 1
            masks.add(random.randrange(p))
    copy_mask, won = random.randrange(p), False
    for _ in range(parents):
        xi, alpha = random.randrange(p), random.randrange(p)
        gap = (3 * xi * xi + xi + 5) % p  # <rec' - rec, wt(xi)> for a fixed pair of records
        won |= alpha != 0 and (copy_mask + gap * pow(alpha, -1, p)) % p in masks
    return won, queries + parents


def main():
    random.seed(1)
    runs = 400
    for t, p in (4, 4099), (8, 4099), (14, 1031):
        results = [attack(t, p) for _ in range(runs)]
        print(
            't %d, p %d: success %.2f, queries / 2^h %.2f'
            % (t, p, sum(w for w, _ in results) / runs, sum(q for _, q in results) / runs / sqrt_space(t, p))
        )


def sqrt_space(t, p):
    return 2 ** ((t + log2(p)) / 2)


if __name__ == '__main__':
    main()
