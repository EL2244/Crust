#!/usr/bin/env python3
"""The two tests that section 8 of specs/glaze-joined.md asks of the program for the coins, on the program and on false forms of it.
Run: python3 glaze_joined_program.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

Layout and program are those of section 6, on the totals of all shares, with exact products and true openings. The rows and combs come
from _glaze_joined.py. The first test sets the sources to all pairs of a chain's count K and an index J, with unlike squares, in two runs
that give each bit after the first zero both values, and compares E. The second follows what each value reads, on a pool of 4,100
quartets, which passes the end of a group of each kind. Part 1 runs both on each chain and comb of the rows. One of its faults, signs 0
to 2 read from the first group of their kind, does not act in the pools of the first test, which end inside this group, so one further
line runs it on 4,100 quartets. Part 2 runs one coin on uniform slots and counts the indices that some values of the twins join with the
same squares and openings, by the redraw of Lemma U (b) in proofs/glaze.md. These indices are equally likely. Part 3 counts them for each
two products that one twin could serve.
Controls: false values fail the first test, two of them only under the conditions that the section names, and the true program leaves
all indices open.
"""
import random
from collections import Counter
from itertools import combinations
from multiprocessing import Pool

from _glaze_joined import COMBS, LN2, NARROWER, P, ROWS, SLOTS, W, up

UNIT, HALF = 3 << 37, (P + 1) // 2
inv = lambda x: pow(x, -1, P)
WALSH = {n: [sum((-1) ** bin(~j & s & n - 1).count("1") * c[j] for j in range(n)) * inv(n) % P for s in range(n)] for n, c in COMBS.items()}
SIZES = {(r.chain, r.comb): (round(r.level / 1000 * UNIT / LN2) + round(W * UNIT / LN2) // 2 + P // 2) % P for r in ROWS + NARROWER}


class Place:
    """Table 5. A sign is ("c", i) in the chain or ("j", i) in the index, and a place counts slots through all ciphertexts."""

    def __init__(self, coins, n, points, fault=None):
        self.coins, self.n, self.wide, self.fault = coins, n, int(points == 128), fault
        self.kinds = {"one": (1, 1, n - 1), "pair": (2, 0, 1), "base": (3, 1, 1), "upper": (1, 3 + 2 * self.wide, 2), "four": (1, 4, self.wide)}
        self.first, self.pairs, at = {}, set(), up(coins, SLOTS)
        for kind, (s, t, u) in self.kinds.items():
            self.first[kind] = at
            for _ in range(up(u * coins, SLOTS)):
                self.pairs |= {(at + a, at + b) for a in range(s) for b in range(a, s)} | {(at + s - 1, at + s + j) for j in range(t)}
                at += s + t
        self.size = at
        self.signs = [("c", i) for i in range(n)] + [("j", i) for i in range(6 + self.wide)]

    def unit(self, sign):
        name, i = sign
        if name == "c":
            return ("one", i, 0) if i < self.n - 2 else ("pair", 0, i - self.n + 2)
        return ("base", 0, i) if i < 3 else ("one", self.n - 2, 0) if i == 3 else ("upper", i - 4, 0) if i < 6 else ("four", 0, 0)

    def at(self, sign, k, twin=None):
        kind, r, offset = self.unit(sign)
        s, t, u = self.kinds[kind]
        group, slot = divmod(k * u + r, SLOTS)
        group = 0 if self.fault == "first group" and kind == "base" else group
        return SLOTS * (self.first[kind] + group * (s + t) + (offset if twin is None else s + twin)) + slot

    def twins(self, sign):
        kind, _, offset = self.unit(sign)
        return range(self.kinds[kind][1] if offset + 1 == self.kinds[kind][0] else 0)


class Value:
    """A value, the factors of the slots that it reads alone, and the slots that it reads in products."""

    def __init__(self, x, alone=None, paired=frozenset()):
        self.x, self.alone, self.paired = x % P, alone or {}, paired

    def plus(self, other, a=1, b=1):
        alone = {s: c * a % P for s, c in self.alone.items()}
        for s, c in other.alone.items():
            alone[s] = (alone.get(s, 0) + c * b) % P
        return Value(self.x * a + other.x * b, alone, self.paired | other.paired)

    reads = property(lambda v: v.paired | {s for s, c in v.alone.items() if c})


def coin(place, slots, k, far, fault=None, share=None, follow=False, due=None):
    """E of coin k and its openings, as (round, value). share maps a sign and the number of a twin to another number. With a list of due
    values, an opening that reads a twin for the first time sets it so that the value is met."""
    n, w, c, opened, read = place.n, place.wide, WALSH[64 << place.wide], [], set()
    slot = lambda s: Value(slots[s], {s: 1} if follow else None)
    root = {s: inv(min(slots[place.at(s, k)], P - slots[place.at(s, k)])) for s in place.signs}  # of the root below P / 2 of the opened square
    if fault == "root":
        root["j", 4] = root["j", 5]

    def product(x, y):
        assert x % SLOTS == y % SLOTS and (x // SLOTS, y // SLOTS) in place.pairs, "no pair holds this product"
        return Value(slots[x] * slots[y], None, frozenset((x, y)) if follow else frozenset())

    sign = lambda s, f: Value(0).plus(slot(place.at(s, k)), 0, f * root[s])
    both = lambda s, t, f: Value(0).plus(product(place.at(s, k), place.at(t, k)), 0, f * root[s] * root[t])

    def times(turn, s, y, j):
        """Opens y less a mask, and gives the sign s times y. The mask is twin j."""
        a, mask = place.at(s, k), {(share or {}).get((s, j), j): 1}
        if fault == "bare" and s == ("j", 3):
            mask = {}
        if fault == "crossed" and s == ("j", 5) and j < 2:
            mask = {j: 1, 1 - j: -1}
        for i in [i for i in mask if due and (s, i) not in read][:1]:
            slots[place.at(s, k, i)] = (y.x - due[len(opened)] - sum(f * slots[place.at(s, k, x)] for x, f in mask.items() if x != i)) * mask[i] % P
        read.update((s, i) for i in mask)
        t, out = y, Value(0)
        for i, f in mask.items():
            t, out = t.plus(slot(place.at(s, k, i)), 1, -f), out.plus(product(a, place.at(s, k, i)), 1, f * root[s])
        opened.append((turn, t))
        return out.plus(slot(a), 1, t.x * root[s])

    def form(a):
        f = Value(c[a] + (fault == "coefficient" and a == 0))
        for i in range(3):
            f = f.plus(sign(("j", i), c[a | 1 << i]))
        for i, j in ((0, 1), (0, 2), (1, 2)):
            f = f.plus(both(("j", i), ("j", j), c[a | 1 << i | 1 << j]))
        return f.plus(triple, 1, c[a | 7])

    merge = lambda turn, x, i, y, j: x.plus(times(turn, ("j", i), y, j))
    q, a, b = (1 + far * inv(UNIT) - n) * HALF * HALF, ("c", n - 2), ("c", n - 1)
    chain = Value(HALF + q).plus(sign(a, HALF + q)).plus(sign(b, q)).plus(both(a, b, q))
    if fault == "equal":  # (1 + s s') / 2 in place of the product of the last two bits
        chain = Value(HALF + 2 * q).plus(sign(a, HALF)).plus(both(a, b, 2 * q))
    for turn in range(max(n - 2, 4 + w)):
        if turn < n - 2:
            y = chain.plus(Value(1))
            chain = y.plus(times(turn, ("c", n - 3 - turn), y, 0), HALF, HALF)
        if turn == 0:
            triple = times(0, ("j", 2), both(("j", 0), ("j", 1), 1), 0)
        elif turn == 1:
            level = [merge(1, form(x), 5 - b, form(x | 1 << 5 - b), j) for b in range(2) for j in range(2 << w) for x in [b << 3 | j >> w << 4 + b | (j & w) << 6]]
        elif turn == 2 + w:
            level = [merge(turn, level[0], 4, level[1], 2 + 2 * w), merge(turn, level[2], 4 if fault == "order" else 5, level[3], 2 + 2 * w)]
        elif turn == 3 + w:
            level = [merge(turn, level[0], 3, level[1], 0)]
        elif turn == 2:
            level = [merge(2, level[2 * j], 6, level[2 * j + 1], j) for j in range(4)]
    return level[0].plus(chain, 1, UNIT), opened


class Slots(dict):
    """Uniform values, drawn when they are first read."""

    def __init__(self, seed):
        self.rng = random.Random(seed)

    def __missing__(self, s):
        self[s] = self.rng.randrange(1, P)
        return self[s]

    def set(self, s, bit, root=None):
        root = root or self.rng.randrange(1, P // 2)
        self[s] = root if bit else P - root


def first(n, points, fault=None, share=None, after=(0, 1), root=None, coins=None):
    """The coins with a false E. Coin k has J = k mod points and K = k // points mod (n + 1). after gives the bits past the first zero."""
    coins, false = coins or (n + 1) * points, 0
    true, place = Place(coins, n, points), Place(coins, n, points, fault)
    for turned in after:
        slots = Slots(turned)
        for k in range(coins):
            count, index = k // points % (n + 1), k % points
            for name, i in true.signs:
                later = 1 if turned == "ones" else ((i + k) % 3 == 0) == turned
                slots.set(true.at((name, i), k), index >> i & 1 if name == "j" else i < count or i > count and later, root)
        for k in range(coins):
            count = k // points % (n + 1)
            false += coin(place, slots, k, SIZES[n, points], fault, share)[0].x != ((count * UNIT if count < n else SIZES[n, points]) + COMBS[points][k % points]) % P
    return false


def second(n, points, fault=None, share=None, quartets=4100):
    """The first rule that the program breaks, or None."""
    true, place, slots, rng = Place(4 * quartets, n, points), Place(4 * quartets, n, points, fault), Slots(2), random.Random(3)
    lam, last = [[rng.randrange(P) for _ in range(4)] for _ in range(4)], max(n - 2, 4 + true.wide)
    for g in range(quartets):
        runs = [coin(place, slots, k, SIZES[n, points], fault, share, True) for k in range(4 * g, 4 * g + 4)]
        masks, opened = set(range(4 * g, 4 * g + 4)), [x for _, o in runs for x in o]
        for k, (e, o) in zip(range(4 * g, 4 * g + 4), runs):
            twins = {true.at(s, k, j) for s in true.signs for j in true.twins(s)}
            if not e.reads.union(*(x[1].reads for x in o)) <= twins | {true.at(s, k) for s in true.signs}:
                return "coin %d reads a slot of another coin" % k
            masks |= twins
        for j in range(4):
            link = Value(-slots[4 * g + j], {4 * g + j: P - 1})
            for p in range(4):
                link = link.plus(runs[p][0], 1, lam[p][j])
            opened.append((last, link))
        reads = [x.reads for _, x in opened]  # Coins read their own slots alone, so a quartet is tested apart from the others.
        for i, (turn, x) in enumerate(opened):
            own = [s for s, c in x.alone.items() if c in (1, P - 1) and s in masks and s not in x.paired]
            if not any(all(s not in reads[j] for j, y in enumerate(opened) if j != i and y[0] <= turn) for s in own):
                return "a value of round %d has no mask of its own" % turn
    return None


def agree(n, points, fault=None, share=None, runs=20):
    """The least and the largest count of indices that agree with the openings of a run."""
    place, counts = Place(4, n, points), []
    for run in range(runs):
        slots = Slots(1000 + run)
        values = lambda **x: [y.x for _, y in coin(place, slots, 0, SIZES[n, points], fault, share, **x)[1]]
        seen, count = values(), 0
        for index in range(points):
            for i in range(6 + place.wide):
                s = place.at(("j", i), 0)
                slots.set(s, index >> i & 1, min(slots[s], P - slots[s]))
            count += values(due=seen) == seen
        counts.append(count)
    return min(counts), max(counts)


twice = lambda points: {(("j", 4), points // 32): points // 32 - 1}  # the last product by sign 4 takes the twin before its own
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def line(size):
    n, points = size
    full, place = Place(SLOTS, n, points), Place(4, n, points)
    missed = [(first(n, points, **x), second(n, points, **x)) for x in (dict(share=twice(points)), dict(fault="bare"), dict(fault="crossed"), dict(fault="first group"))]
    seen = [first(n, points, x) for x in ("coefficient", "order", "equal", "root")]
    weaker = first(n, points, "equal", after=("ones",)), first(n, points, "root", root=3)
    return (full.size, len(full.pairs), len(coin(place, Slots(0), 0, SIZES[size])[1]) + 1), (first(n, points), second(n, points)), missed, seen, weaker


if __name__ == "__main__":
    with Pool(4) as workers:
        lines = workers.map(line, sorted(SIZES), 1)
    print("1. chain, points | ciphertexts, pairs of a full layout; values that an attempt opens | the program: false values of E; second test"
          " | false values of E with a twin twice, a value with no mask, two values under each other's twin, sources from the first group (idle in these pools)"
          " | controls: a coefficient, an order of signs, equality for the product of the last two bits, the root of another source"
          " | the last two with ones alone after the first zero, with equal squares")
    for (n, points), (shape, true, missed, seen, weaker) in zip(sorted(SIZES), lines):
        due = (2 * n + 22, 2 * n + 25, n + 15) if points == 128 else (2 * n + 13, 2 * n + 16, n + 7)
        check(shape == due and true == (0, None) and all(x[0] == 0 and x[1] for x in missed) and min(seen) > 0 and weaker == (0, 0),
              "%d, %d | %d, %d; %d | %d of %d; passes | %s | %s | %d, %d" % (n, points, *shape, true[0], 2 * (n + 1) * points, ", ".join(str(x[0]) for x in missed), ", ".join(map(str, seen)), *weaker))
    print("      the second test refuses these four at each size, and at the first it says: " + "; ".join(x[1] for x in lines[0][2]))
    check(first(9, 128, "first group", coins=16400) == 0, "9, 128: with sources from the first group E is true on a pool of 4,100 quartets too, where the fault acts, since 16,384 is a multiple of the points")

    print("2. points | indices that agree with the openings, least and most in 20 runs: a twin twice; no mask; each other's twin | control, the true program")
    for n, points in ((9, 128), (16, 64)):
        found, control = [agree(n, points, **x) for x in (dict(share=twice(points)), dict(fault="bare"), dict(fault="crossed"))], agree(n, points)
        check(all(0 < x[0] <= x[1] < points for x in found) and control == (points, points), "%d | %s | %d, %d" % (points, "; ".join("%d, %d" % x for x in found), *control))

    print("3. points, sign | pairs of its products | how many pairs leave how many indices, if one twin serves both")
    for n, points in ((9, 128), (16, 64)):
        place = Place(4, n, points)
        for s in [x for x in place.signs if len(place.twins(x)) > 1]:
            left = Counter(agree(n, points, share={(s, j): i}, runs=4) for i, j in combinations(place.twins(s), 2))
            check(all(0 < x[0] == x[1] < points for x in left), "%d, %d | %d | %s" % (points, s[1], sum(left.values()), ", ".join("%d leave %d" % (c, x[0]) for x, c in sorted(left.items()))))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
