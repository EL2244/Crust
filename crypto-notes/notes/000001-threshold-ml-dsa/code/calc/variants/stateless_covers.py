"""Greedy coverings for the stateless signer with more parties for the same f (proofs/stateless.md, section 8).

Run:  python3 stateless_covers.py   (under a minute)

A block is a set of d parties, and the parties outside it hold its seed. Each set of f parties must lie in a block. The search adds one block at a time, the best of 60 tries (20 if there are
over 50,000 sets of f). A try starts from a set that is not yet covered and grows by the party that completes most such sets, or with chance 1/10 by any party. The search is not optimal.
A masked product draws a mask and the d terms of a zero from each seed of a party. With d = f the family holds all sets of f.
"""
import random
import sys
from itertools import combinations
from math import comb

import numpy as np

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def greedy(n, f, d):
    rng, tries, blocks = random.Random(1), 1 if d == f else 20 if comb(n, f) > 50000 else 60, []
    left = np.array([sum(1 << i for i in c) for c in combinations(range(n), f)], np.int64)
    while len(left):
        best = (0, 0)
        for _ in range(tries):
            b = int(left[rng.randrange(len(left))])
            while b.bit_count() < d:
                out = left & ~b
                one = out[(out & (out - 1) == 0) & (out != 0)]      # sets that lack one party
                if len(one) and rng.random() < 0.9:
                    party, count = np.unique(one, return_counts=True)
                    most = party[count == count.max()]
                    b |= int(most[rng.randrange(len(most))])
                else:
                    b |= 1 << rng.randrange(n)
            new = int((left & ~b == 0).sum())
            best = (new, b) if new > best[0] else best
        blocks.append(best[1])
        left = left[left & ~best[1] != 0]
    return [tuple(i for i in range(n) if b >> i & 1) for b in blocks]


def missed(n, f, blocks):
    """The sets of f that lie in no block, counted apart from the search."""
    return comb(n, f) - len({c for b in blocks for c in combinations(b, f)})


def least(n, f, d): return 1 if f == 0 else -(-n * least(n - 1, f - 1, d - 1) // d)      # Schoenheim's lower bound on a covering


print("N, f, d: seeds (all sets of f; the lower bound), seeds at the busiest party, its stream values for a masked product")
for n, f, d in ((10, 3, 3), (13, 4, 4), (16, 3, 6), (25, 4, 10), (28, 5, 11)):
    blocks = greedy(n, f, d)
    held = max(sum(j not in b for b in blocks) for j in range(n))
    check("%d, %d, %d: %d (%d; %d), %d, %d" % (n, f, d, len(blocks), comb(n, f), least(n, f, d), held, held * (1 + d)),
          n >= 2 * d + f + 1 and all(len(b) == d for b in blocks) and missed(n, f, blocks) == 0 and len(blocks) >= least(n, f, d))
    check("   control: without the last block, sets of f in no block: %d" % missed(n, f, blocks[:-1]), missed(n, f, blocks[:-1]) > 0)
sys.exit(bool(bad))
