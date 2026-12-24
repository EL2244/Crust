#!/usr/bin/env python3
"""Counts on the chained seeds of Glaze on a menu at 17 of 25.
Run: python3 attacks-glaze-menu-seeds.py   (from code/calc/security; needs numpy; under a minute)

1. A lasting seed of party i opens the boxes to i in a recording, and so the seed of each group with i that i does not deal. For each set H of nine honest parties with i:
   the share of the groups inside H with i that open, and whether all open, so that all links of i show and the key follows.
   At 3 of 6 this gives a forgery for 3 of 60 choices. The controls count these choices, and the kept seeds among ten parties.
2. What stays hidden of the honest part of the key on menu 6, in a linear model over the 511 copies of H. The recording holds the opened sums, rounded to bytes. Exact means of releases on all sets
   of all listed sizes each give the honest part less the rests of the honest signers. They leave one direction, of variance 1 in the unit of the squared width, and any opened copy ends it.
"""
import random
import sys
from itertools import combinations
from math import comb, gcd

import numpy as np

ALPHA = (81.97, 136.3, 1569, 931.7, 1156, 898.3, 429.4, 116.3, 13.75)
MANY = {17: (84581, -4399, 7871), 18: (90072, -4069, 7826), 19: (94178, -3854, 7969), 20: (100731, -2644, 7382), 21: (109119, -187, 6398), 23: (123684, 6560, 5016), 25: (130826, 0, 5073)}
KINDS = ((1, (65492, -7438, -250, -38, 22, 20, 14, 10, 8)), (2, (65515, -15486, -4133, 1730, 1325, 859, 605, 481)), (2, (-65495, 135, 1374, 627, 284, 148, 91, 66)), (3, (-65540, 5145, 1363, 495, 230, 131, 89)))
LAST = {17: (-16889, 14891, -68013), 18: (-17418, 16493, -75997), 19: (-17746, 17368, -82984), 20: (-15859, 14919, -96906), 21: (-12856, 8792, -117867), 23: (-8618, -8474, -165057), 25: (-8429,)}


def out(n, g): return g[sum(g) % len(g)] if len(g) > 2 else g[1] if 2 * (g[1] - g[0]) <= n else g[0]
def up(n, g): return tuple(x for x in g if x != out(n, g))
def dealer(n, g): return g[0] if len(g) == 1 else dealer(n, up(n, g))
def base(n, g, i): return g if g == (i,) or out(n, g) == i else base(n, up(n, g), i)
def holding(i, others, z): return (tuple(sorted(s + (i,))) for s in combinations(others, z - 1))


def windows(z, h):
    d = gcd(len(z), h)
    return [z] if len(z) <= h else [tuple(sorted(z[(w * d + x) % len(z)] for x in range(h))) for w in range(len(z) // d)]


def drawn(n, t, h, sizes, i):
    """Kept seeds, and those that Drawn reads."""
    others, m = [x for x in range(n) if x != i], n - t + 1
    read = {g for z in (2, 3) for g in holding(i, others, z)}
    absent = [[others[(r * (m - 1) + x) % (n - 1)] for x in range(m - 1)] for r in range(-(-(n - 1) // (m - 1)))]
    absent += [[x for x in range(n) if (x - i) % n >= s] for s in sizes]
    read |= {w for a in absent for z in range(4, len(a) + 2) for g in holding(i, sorted(a), z) for w in windows(g, h) if i in w}
    for j in others:
        for z in range(2, m + 1):
            read.add(next(w for g in combinations(range(n), z) if i in g and j in g for w in windows(g, h) if i in w and j in w))
    return sum(out(n, g) == i for z in range(2, h + 1) for g in holding(i, others, z)), len({base(n, w, i) for w in read} - {(i,)})


def all_open(n, m, i):
    """The sets of m honest parties with i in which i deals no group. A group that i deals grows from a pair that i deals."""
    return comb(sum(dealer(n, tuple(sorted((i, j)))) != i for j in range(n) if j != i), m - 1)


def share(n, m, h, i, rng):
    """For one drawn H, the share of its groups with i that open."""
    others = rng.sample([x for x in range(n) if x != i], m - 1)
    return sum(dealer(n, g) != i for z in range(2, h + 1) for g in holding(i, others, z)) / sum(comb(m - 1, z - 1) for z in range(2, h + 1))


def weights(size, n=25, t=17, m=9):
    """The weight of a copy of z parties, j of whom sign, by the rule of the key on small groups."""
    w = {(2, 2): MANY[size][0] / 2 ** 24, (3, 2): MANY[size][1] / 2 ** 24, (3, 3): MANY[size][2] / 2 ** 24}
    left = {u: 1 / u - sum(x * comb(u - 1, j - 1) * comb(m - u, z - j) for (z, j), x in w.items() if m - u >= z - j) for u in range(size - t + 1, m + 1)}
    for z in range(1, n - size + 2):
        w[z, 1] = left[m - z + 1]
        left = {u: x - w[z, 1] * comb(m - u, z - 1) for u, x in left.items()}
    return w


def hidden(honest, i):
    """The variance of the honest part beside the sums; and opened copies; and means; and both. The unknowns are the copies and the rounding of each sum, each at deviation 1."""
    sets = [g for z in range(1, 10) for g in combinations(honest, z)]
    places = [(v, p) for v, (d, _) in enumerate(KINDS) for p in combinations(honest, d)]
    dev, size = np.sqrt([ALPHA[len(g) - 1] for g in sets]), len(sets) + len(places)
    wide = lambda x: np.concatenate([x * dev, np.zeros(len(places))])

    def in_bytes(at, v, p):
        d, c = KINDS[v]
        step = np.sqrt(sum(x * x * comb(25 - d, z) * ALPHA[d + z - 1] for z, x in enumerate(c))) / 16
        return wide(np.array([c[len(g) - d] / step if set(p) <= set(g) else 0 for g in sets])) + np.eye(size)[len(sets) + at] / 12 ** 0.5

    sums = [in_bytes(at, v, p) for at, (v, p) in enumerate(places)]
    part = wide(np.array([(len(g) == 1) / 9 for g in sets]))
    own = np.array([x for x, (v, _) in zip(sums, places) if v == 3])
    on_own = lambda s, a: np.array([(j := len(a.intersection(p))) and j * LAST[s][3 - j] / 2 ** 24 for v, p in places if v == 3]) @ own
    rests = lambda w, a: wide(np.array([(j := len(a.intersection(g))) * w.get((len(g), j), 0) for g in sets]))
    means = [part - rests(weights(s), set(a)) + on_own(s, set(a)) for s in MANY for u in range(s - 16, 10) for a in combinations(honest, u)]
    sent = [x for x, (v, _) in zip(sums, places) if v < 3]
    opened = [np.eye(size)[x] for x, g in enumerate(sets) if i in g and dealer(25, g) != i]
    left = lambda seen: float(((part - (m := np.array(seen).T) @ np.linalg.lstsq(m, part, rcond=1e-9)[0]) ** 2).sum())
    return left(sent), left(sent + opened), left(sent + means), left(sent + means + opened)


if __name__ == "__main__":
    counted = lambda n, m: sum(all(dealer(n, g) != i for z in range(2, 5) for g in holding(i, h, z)) for i in range(n) for h in combinations([x for x in range(n) if x != i], m - 1))
    found = counted(6, 4), counted(10, 5), drawn(10, 7, 4, [8], 1), drawn(10, 6, 4, [8], 1)
    ok = found == (3, sum(all_open(10, 5, i) for i in range(10)), (37, 19), (37, 21)) and sum(all_open(6, 4, i) for i in range(6)) == 3
    print("controls: all links open for %d choices at 3 of 6 and %d at 6 of 10, set by set and by the formula; kept seeds of party 1 among ten and those that Drawn reads: %s at 7 of 10, %s at 6 of 10" % found)
    print("1. groups | mean share of groups that open, over 300 drawn sets | sets with all links open for the parties 0, 12, 24, of all sets")
    for h in (6, 9):
        rng = random.Random(h)
        print("%d | %.2f | %s of %d" % (h, sum(share(25, 9, h, rng.randrange(25), rng) for _ in range(300)) / 300, ", ".join(str(all_open(25, 9, i)) for i in (0, 12, 24)), comb(24, 8)))
    print("2. honest set, party | hidden variance beside the sums; and opened copies; and means; and both")
    rng = random.Random(1)
    for _ in range(4):
        honest = tuple(sorted(rng.sample(range(25), 9)))
        i = rng.choice(honest)
        x = hidden(honest, i)
        ok = ok and 0.99 < x[2] < 1.01
        print("%s, %d | %.2f; %.2f; %.2f; %.2f" % (" ".join(map(str, honest)), i, *x))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
