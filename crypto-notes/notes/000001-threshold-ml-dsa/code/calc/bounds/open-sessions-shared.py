"""Work of Wagner's tree when one list of challenges serves all k sessions (security/randomness-local.md, one answer can be enough).

Run: python3 open-sessions-shared.py   (about a minute)

Each figure is the estimated cost of one algorithm at ML-DSA-65's sizes, for one expected solution, in hash calls and list entries.
"""
from collections import defaultdict
from math import log2

import numpy as np

import _trees as trees

START = trees.sessions.PLAIN[49][:5] + [(90, 43, 30, 24, 20, 17, 32)] + trees.sessions.PLAIN[49][5:]
print("k; log2 of the work on a list for each session; on one shared list; blocks")
for start in START:
    blocks, cost = trees.best(start, 49, True)
    print("%d; %.1f; %.1f; %s" % (2 ** len(start) - 1, trees.work(start, 49, False), cost, " ".join(map(str, blocks))))


def join(a, b, start, width, same):
    index = defaultdict(list)
    for j, x in enumerate(-b[:, start:start + width]):
        index[x.tobytes()].append(j)
    pairs = np.array([(i, j) for i, x in enumerate(a[:, start:start + width]) for j in index.get(x.tobytes(), ()) if not same or i < j]).reshape(-1, 2)
    return a[pairs[:, 0]] + b[pairs[:, 1]]


n, tau, size, blocks, runs = 48, 5, 4000, (26, 9, 13), 40
rng, found = np.random.default_rng(1), np.zeros(5)
for _ in range(runs):
    listed, held = np.zeros((2, size, n), np.int8)
    for v in (listed, held):
        np.put_along_axis(v, rng.random((size, n)).argsort(1)[:, :tau], rng.choice((-1, 1), (size, tau)).astype(np.int8), 1)
    for level, width in enumerate(blocks):
        held = join(held, listed, sum(blocks[:level]), width, False)
        found[2 + level] += len(held) / runs
        if level < 2:
            listed = join(listed, listed, sum(blocks[:level]), width, True)
            found[level] += len(listed) / runs
print(f"Toy: degree {n}, {tau} signs, k = 7, two lists of {size}, {runs} runs; sizes of the shared lists, then of the lists that hold targets")
for shared, name in ((True, "predicted"), (False, "control, both orders of a pair counted")):
    a, b = trees.sizes(blocks, n, tau, log2(size), log2(size), shared)
    gap = max(abs(log2(f) - x) for f, x in zip(found, a[1:] + b[1:]))
    print(f"  {name}: " + ", ".join(f"{2 ** x:.0f}" for x in a[1:] + b[1:]) + f"; largest gap {gap:.1f} bits")
    assert (gap < 0.4) == shared
print("  found: " + ", ".join(f"{f:.0f}" for f in found))
