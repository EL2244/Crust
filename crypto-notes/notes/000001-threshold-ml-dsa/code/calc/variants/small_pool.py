#!/usr/bin/env python3
"""The pool on squares (proofs/glaze-small-pool.md): places, program, redraw, and a run on additive shares with a lying coordinator.
Run: python3 small_pool.py   (from code/calc/variants; about five minutes)

It places all values and tests L1, L2 and L4, plays the program on all pairs (K, J) with L5 tested at each opening, redraws, and runs quartets on shares
with an ideal final check. Products are exact, there is no ring-LWE, and nothing is signed. Controls: planted faults are refused, give a false value or are seen to leak.
In part 4 the adversary reads opened values only, and a judge compares its answer with the bits of the sources.
"""
import os
import random
import re
import sys
from itertools import product

from _small_pool import CAPS, CROSS, SLOTS, best, counts, high, places, rounds, row_sums, shape, up

HERE = os.path.dirname(os.path.abspath(__file__))
P, LN2 = 240 * 8380417 * 8192 + 1, 3 << 37
LEAN = open(os.path.join(HERE, "../../../proofs/glaze-lean.md")).read()
COMB = {128: [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()], 64: [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", LEAN, re.S).group(1).split()]}
HALF, FAR, failed, rng = (P + 1) // 2, P // 2 + 5 * LN2, [], random.Random(1)
inv = lambda x: pow(x, P - 2, P)


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found)
    failed.extend([] if ok else [name])


def moebius(v):
    v = list(v)
    for i in range(len(v).bit_length() - 1):
        v = [(x - v[k ^ 1 << i]) % P if k >> i & 1 else x for k, x in enumerate(v)]
    return v


TABLE = {m: [moebius(COMB[m][8 * b:8 * b + 8]) for b in range(m // 8)] for m in COMB}  # TABLE[b][I]: the value of f_I at the high bits b
FORMS = {m: [[moebius([pow(t[i], e, P) for t in TABLE[m]]) for i in range(8)] for e in (1, 2)] for m in COMB}


class Fault(Exception):
    pass


class Form:
    """A constant plus variables times public factors, and the first round in which it may open. A variable is (x,) or a product (x, y)."""

    def __init__(self, terms=(), const=0, ready=0):
        self.terms, self.const, self.ready = dict(terms), const % P, ready


def mix(*parts):
    out = Form(ready=max(f.ready for _, f in parts))
    for c, f in parts:
        out.const = (out.const + c * f.const) % P
        for v, x in f.terms.items():
            out.terms[v] = (out.terms.get(v, 0) + c * x) % P
    return out


ONE = Form(const=1)


class Run:
    """A quartet. values holds the totals of the slots; with parties > 1 each variable is shared. With targets, each opening sets its mask (the redraw)."""

    def __init__(self, n, points, flags, values, lam, parties=1, targets=None, plant=None, lie=None, tree=False, strict=True):
        self.n, self.points, self.flags, self.v, self.lam, self.parties, self.targets, self.plant, self.lie, self.tree, self.strict = n, points, flags, values, lam, parties, targets, plant, lie or {}, tree, strict
        self.opened, self.used, self.shares, self.read, self.masks, self.squares = [], {}, {}, set(), [0] * 4, {}

    def total(self, var):
        if any(self.v.setdefault(x, rng.randrange(1, P)) is None for x in var):
            raise Fault("redraw: a value reads a mask that is not yet set")
        return self.v[var[0]] * (self.v[var[1]] if len(var) == 2 else 1) % P

    true = lambda self, f: (f.const + sum(c * self.total(v) for v, c in f.terms.items())) % P

    def share(self, var):
        if var not in self.shares:
            s = [rng.randrange(P) for _ in range(self.parties - 1)]
            self.shares[var] = [(self.total(var) - sum(s) + self.lie.get(var, 0)) % P] + s  # rank 0 takes the returned hidden slot
        return self.shares[var]

    own = lambda self, f: [(f.const * (i == 0) + sum(c * self.share(v)[i] for v, c in f.terms.items())) % P for i in range(self.parties)]

    def open(self, x, mask, sign):
        if self.strict and (mask in self.used or mask[1][0] in "clh" or any(mask in v for v, c in x.terms.items() if c)):
            raise Fault("L5: %s is in use, a source, or read by the value that it masks" % (mask,))
        if self.targets:
            self.v[mask] = (self.targets[len(self.opened)] - self.true(x)) * sign % P
        f = mix((1, x), (sign, Form({(mask,): 1})))
        t = sum(self.own(f)) % P if self.parties > 1 else self.true(f)
        if self.lie.get("mend"):
            t = (t - sum(c * self.lie.get(v, 0) for v, c in f.terms.items())) % P
        t = (t + self.lie.get(len(self.opened), 0)) % P
        self.used[mask] = x.ready
        self.opened.append((f, t, x.ready, mask))
        return t

    def sign(self, a):
        x = self.total((a,)) * self.lie.get(("square", a), 1) % P  # a false square is returned as another square, which passes C7
        self.squares[a] = x * x % P
        return inv(min(x, P - x))  # the root below P/2

    bit = lambda self, a: Form({(a,): HALF * self.sign(a) % P}, HALF)

    def crossed(self, a, b):
        self.read.add((a, b))
        x, y, q = self.sign(a), self.sign(b), HALF * HALF % P
        return Form({(a,): q * x, (b,): q * y, (a, b): q * x * y}, q)

    def times(self, k, x, y, xx, yy):
        """x y from one square, for x^2 = xx and y^2 = yy."""
        r = (k, "r%d" % (self.masks[k] - (self.plant == "twice" and self.masks[k] == 2)))
        self.masks[k] += 1
        t = self.open(mix((1, x), (1, y)), r, -1)
        square = Form({(r,): 2 * t, (r, r): 1}, t * t, max(x.ready, y.ready) + (self.plant != "early" or r[1] != "r0"))
        return mix((HALF, square), (-HALF, xx), (-HALF, yy))

    both = lambda self, k, x, y: self.times(k, x, y, x, y)

    def prefixes(self, k, names):
        if self.tree:
            out = [self.bit((k, a)) for a in names]
            for d in range((len(out) - 1).bit_length()):
                out = [self.both(k, out[i - (1 << d) if self.plant == "wire" else (i >> d << d) - 1], x) if i >> d & 1 else x for i, x in enumerate(out)]
            return out
        out = [self.bit((k, names[0]))]
        for j, a in enumerate(names[1:]):
            out.append(self.crossed((k, names[0]), (k, a)) if j == 0 and self.flags[0] else self.both(k, out[-1], self.bit((k, a))))
        return out

    def monomials(self, k, letter, size, cross):
        m = {0: ONE, **{1 << i: self.bit((k, letter + str(i))) for i in range(size)}}
        for i, j in ((i, j) for j in range(size) for i in range(j)):
            m[1 << i | 1 << j] = self.crossed((k, letter + str(i)), (k, letter + str(j))) if cross and (i, j) in CROSS[size] else self.both(k, m[1 << i], m[1 << j])
        for s, (a, b) in {7: (3, 4), 11: (3, 8), 13: (5, 8), 14: (6, 8), 15: (5, 10)}.items():
            if s < 1 << size:
                m[s] = self.both(k, m[a], m[b])
        return m

    def coin(self, k):
        n, names = self.n, ["c%d" % i for i in range(self.n)]
        lo, hi = self.prefixes(k, names[:up(n, 2)]), self.prefixes(k, names[up(n, 2):])
        g = [i * LN2 for i in range(len(hi))] + [FAR - len(lo) * LN2]
        form = lambda power: mix(*[(pow(g[i + 1], power, P) - pow(g[i], power, P), x) for i, x in enumerate(hi)])
        last = self.bit((k, names[len(lo) - 1])) if self.plant == "join" else lo[-1]
        terms = [self.bit((k, a)) for a in names[:len(lo)]] if self.plant == "sum" else lo
        e = mix(*[(LN2, p) for p in terms], (1, self.times(k, last, form(1), last, form(1 if self.plant == "chain" else 2))))
        low, top = self.monomials(k, "l", 3, self.flags[1]), self.monomials(k, "h", high(self.points), self.flags[2])
        f = lambda power, i: mix(*[(c, top[s]) for s, c in enumerate(FORMS[self.points][power - 1][i])])
        return mix((1, e), (1, f(1, 0)), *[(1, self.times(k, low[i], f(1, i), low[i], f(1 if self.plant == "comb" else 2, i))) for i in range(1, 8)])

    def play(self):
        self.e = [self.coin(k) for k in range(4)]
        self.rounds = max(e.ready for e in self.e)
        for j in range(4):
            x = mix(*[(self.lam[p][j], self.e[p]) for p in range(4)])
            x.ready = self.rounds + 2  # after List and Toss
            self.open(x, {"source": (j, "l0"), "used": (j, "r0"), "one": (0, "mu")}.get(self.plant, (j, "mu")), 1)
        for f, _, when, mask in self.opened:
            if self.strict and any(x != mask and self.used.get(x, -1) >= when for v, c in f.terms.items() if c for x in v):
                raise Fault("L5: a value opens in or before the round of a mask that it reads")
        return self

    def final(self):
        """Three lanes of random weights on all opened values, squares among them, against the formulas on exact products."""
        gaps = [t - self.true(f) for f, t, _, _ in self.opened] + [t - self.total((a, a)) for a, t in self.squares.items()]
        return all(sum(rng.randrange(P) * x for x in gaps) % P == 0 for _ in range(3))


def sources(n, points, pairs):
    """Sources whose signs give the four pairs (K, J); bits after the first zero are random."""
    v = {}
    for k, (c, j) in enumerate(pairs):
        bits = {"c%d" % i: 1 if i < c else 0 if i == c else rng.randrange(2) for i in range(n)}
        bits.update({"l%d" % i: j >> i & 1 for i in range(3)}, **{"h%d" % i: j >> 3 + i & 1 for i in range(high(points))})
        v.update({(k, x): (lambda a: a if b else P - a)(rng.randrange(1, P // 2)) for x, b in bits.items()})
    return v


toss = lambda: [[rng.randrange(P) for _ in range(4)] for _ in range(4)]
value = lambda n, points, c, j: ((FAR if c == n else c * LN2) + COMB[points][j]) % P
fair = lambda n, points: [(next((i for i in range(n) if rng.randrange(2)), n), rng.randrange(points)) for _ in range(4)]
WEIGHTS = (233472, 2048 * 48, 5.5)

print("1. Places: chain, comb, coins | flags, groups of four, three and two | ciphertexts, pairs, largest row of B^2")
reads = {(m, x): Run(14, m, x, sources(14, m, fair(14, m)), toss()).play().read for m in COMB for x in product((0, 1), repeat=3)}


def placed(coins, n, points, flags, groups, drop=None, slots=SLOTS, tree=False):
    c, pairs, where = places(coins, n, points, flags, groups, slots, tree)
    pairs, a = [p for p in pairs if p != drop], up(n, 2)
    name = lambda x: {"c7": "c%d" % a, "c8": "c%d" % (a + 1)}.get(x, x)
    all_places = [x for w in where for x in w.values()]
    need = {(name(x[1]), name(y[1])) for x, y in reads[points, flags]}
    good = all(w[x][1] == w[y][1] and tuple(sorted((w[x][0], w[y][0]))) in have for have in [set(pairs)] for w in where for x, y in need)
    good = good and len(set(all_places)) == len(all_places) == coins * sum(counts(n, points, flags, tree)[:3]) and all(0 <= j < c and 0 <= i < slots for j, i in all_places)
    good = good and all((j, j) in pairs for j in range(c)) and len(set(pairs)) == len(pairs)
    return good and c <= CAPS[0] and len(pairs) <= CAPS[1] and max(row_sums(c, pairs)) <= CAPS[2], c, len(pairs), max(row_sums(c, pairs))


for n, points, coins in ((14, 128, 284), (14, 128, 4592), (14, 128, 16384), (14, 128, 49140), (9, 128, 2788), (12, 128, 9892), (22, 64, 1836), (22, 64, 32132), (16, 64, 49152)):
    flags, groups, _ = best(coins, n, points, WEIGHTS)
    ok, *found = placed(coins, n, points, flags, groups)
    check("%d, %d, %d | %s %s |" % (n, points, coins, flags, groups), ok, *found)
small = [(a, n, m, *best(a, n, m, WEIGHTS, True, 64)[:2]) for a in range(4, 193, 4) for n, m in ((8, 128), (13, 128), (16, 64))]
check("the cheapest layouts for 4 to 192 coins on ciphertexts of 64 slots", all(placed(*x, slots=64)[0] for x in small), len(small), "layouts,", len({x[3:] for x in small}), "shapes")
small = [(a, n, m, *best(a, n, m, WEIGHTS, True, 64, True)[:2]) for a in range(4, 145, 4) for n, m in ((8, 128), (13, 128), (16, 64))]
check("the same with the tree, up to 144 coins, and 92 and 2,448 coins at full size", all(placed(*x, slots=64, tree=True)[0] for x in small)
      and all(placed(a, n, m, *best(a, n, m, WEIGHTS, tree=True)[:2], tree=True)[0] for a, n, m in ((92, 14, 128), (2448, 22, 64))), len(small), "layouts,", len({x[3:] for x in small}), "shapes")
check("control: a layout with one cross dropped misses L4", not placed(4592, 14, 128, *best(4592, 14, 128, WEIGHTS)[:2], drop=(0, 1))[0])
check("control: four ciphertexts with all six crosses miss L1", max(row_sums(4, [(j, j) for j in range(4)] + CROSS[4] + [(2, 3)])) > CAPS[2], max(row_sums(4, [(j, j) for j in range(4)] + CROSS[4] + [(2, 3)])))
check("control: 49,152 coins at a chain of 22 pass the caps", best(49152, 22, 64, WEIGHTS) is None)

print("2. Program: chain, comb, flags | square masks and rounds, as counted | pairs (K, J) with true E and links | redraws that keep all openings, and move some E")
cases = [(n, 128, x) for n in range(8, 16) for x in ((0, 0, 0), (1, 1, 1))] + [(n, 64, x) for n in (16, 18, 22) for x in ((0, 0, 0), (1, 1, 1))]
cases += [(n, m, x) for n, m in ((9, 128), (16, 64)) for x in product((0, 1), repeat=3) if 0 < sum(x) < 3]


def redraw(run, **k):
    v = {x: (a if rng.randrange(2) else P - a) if x[1][0] in "clh" else None for x, a in run.v.items()}
    again = Run(run.n, run.points, run.flags, v, run.lam, targets=[t for _, t, _, _ in run.opened], **k).play()
    return again, all(again.true(f) == t for f, t, _, _ in again.opened) and [o[1] for o in again.opened] == [o[1] for o in run.opened]


def played(n, points, flags, **k):
    pairs, true, kept, moved = [(c, j) for c in range(n + 1) for j in range(points)], 0, 0, 0
    for at in range(0, len(pairs), 4):
        run = Run(n, points, flags, sources(n, points, pairs[at:at + 4]), toss(), **k).play()
        want = [value(n, points, *x) for x in pairs[at:at + 4]]
        links = all(run.opened[j - 4][1] == (run.v[j, "mu"] + sum(run.lam[p][j] * want[p] for p in range(4))) % P for j in range(4))
        true += 4 * (links and [run.true(e) for e in run.e] == want)
        if at % 160 == 0:
            again, same = redraw(run, **k)
            kept, moved = kept + same, moved + ([again.true(e) for e in again.e] != want)
    return run, true, len(pairs), kept, moved, len(range(0, len(pairs), 160))


for n, points, flags in cases:
    run, true, size, kept, moved, tries = played(n, points, flags)
    check("%d, %d, %s |" % (n, points, flags), set(run.masks) == {counts(n, points, flags)[1]} and run.rounds == rounds(n, flags) and true == size and kept == moved == tries,
          run.masks[0], run.rounds, "|", true, "of", size, "|", kept, moved, "of", tries)
for n, points, flags in [(n, 128, (0, 0, 0)) for n in range(8, 15)] + [(n, 64, (0, 0, 0)) for n in (16, 18, 22)] + [(9, 128, (0, 1, 1)), (16, 64, (0, 1, 1))]:
    run, true, size, kept, moved, tries = played(n, points, flags, tree=True)
    check("with the tree: %d, %d, %s |" % (n, points, flags), set(run.masks) == {counts(n, points, flags, True)[1]} and run.rounds == rounds(n, flags, True) and true == size and kept == moved == tries,
          run.masks[0], run.rounds, "|", true, "of", size, "|", kept, moved, "of", tries)
for plant, what in (("chain", "G in place of its square"), ("comb", "f in place of its square")):
    _, true, size, *_ = played(8, 128, (0, 0, 0), plant=plant)
    check("control: %s gives false values" % what, true < size / 2, true, "true of", size)
for plant, what in (("twice", "a square mask used twice"), ("early", "a result used in the round of its opening"), ("source", "a link under a source"), ("used", "a link under a square mask in use"), ("one", "four rows of a link under one mask")):
    try:
        Run(9, 128, (0, 0, 0), sources(9, 128, fair(9, 128)), toss(), plant=plant).play()
        check("control: %s is refused" % what, False)
    except Fault as e:
        check("control: %s is refused" % what, True, "(%s)" % e)

print("3. The redraw draws fair coins: one view, 600 redraws of a quartet at a chain of 8; shares of K = 0, 1, 2 (1/2, 1/4, 1/8), cells of the comb that occur")
run = Run(8, 128, (1, 1, 1), sources(8, 128, fair(8, 128)), toss()).play()
back = {value(8, 128, c, j): (c, j) for c in range(9) for j in range(128)}
seen = [back[a.true(e)] for a in (redraw(run)[0] for _ in range(600)) for e in a.e]
rate = [sum(c == i for c, _ in seen) / len(seen) for i in range(3)]
check("fair", all(abs(x - 2.0 ** -(i + 1)) < 0.04 for i, x in enumerate(rate)) and len({j for _, j in seen}) == 128, *["%.3f" % x for x in rate], len({j for _, j in seen}))
check("control: with one mask for four rows of the link and the test off, no redraw keeps the openings",
      not any(redraw(Run(8, 128, (0, 0, 0), sources(8, 128, fair(8, 128)), toss(), plant="one", strict=False).play(), plant="one", strict=False)[1] for _ in range(20)))

print("4. What the rules stop, with the test off: of 200 runs, those in which the view gives a secret; the same move on the view under all rules")


def root(x):
    """A square root modulo P, by Tonelli and Shanks."""
    odd, z = (P - 1) >> 17, next(a for a in range(2, 99) if pow(a, P // 2, P) != 1)
    m, c, t, r = 17, pow(z, odd, P), pow(x, odd, P), pow(x, (odd + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, m) if pow(t, 1 << i, P) == 1)
        b = pow(c, 1 << m - i - 1, P)
        m, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return r


both_ways = lambda t, x: {(t + x) % P, (t - x) % P}
guess = lambda: pow(rng.randrange(1, P), 2, P)  # a view that lacks a value leaves a guess at it
hit = [[0, 0], [0, 0], [0, 0]]
for _ in range(200):
    for i, plant in enumerate(("twice", None)):
        run = Run(8, 128, (0, 0, 0), sources(8, 128, fair(8, 128)), toss(), plant=plant, strict=not plant).play()
        b = [int(run.v[0, "c%d" % j] < P // 2) for j in range(4)]
        hit[0][i] += (run.opened[2][1] - run.opened[1][1]) % P == (b[0] * b[1] * b[2] + b[3] - b[0] * b[1] - b[2]) % P
    t, r, a = run.opened[0][1], (0, "r0"), (1, "l0")
    for i in (0, 1):
        hit[1][i] += [x for x in both_ways(t, root(guess() if i else run.total((r, r)))) if x < 3] == [b[0] + b[1]]
        hit[2][i] += [x for x in both_ways(t, (guess() if i else run.total((a, r))) * inv(root(run.squares[a]))) if x < 3] == [b[0] + b[1]]
check("a mask used twice gives a difference of sums of bits; an opened square of a mask, or product of a mask and a source, gives the sum of two bits", hit == [[200, 0]] * 3, *hit)


def strung(n, coins):
    """Sources for four coins, each named by the bits of its chain and by J."""
    v = sources(n, 128, [(0, j) for _, j in coins])
    v.update({(k, "c%d" % i): (lambda a: a if x else P - a)(rng.randrange(1, P // 2)) for k, (bits, _) in enumerate(coins) for i, x in enumerate(bits)})
    return v


def clear(coins):
    """The values under the masks of each coin, which follow from its bits."""
    run = Run(8, 128, (0, 0, 0), strung(8, coins) | {(k, "r%d" % i): 0 for k in range(4) for i in range(29)}, toss()).play()
    return [[t for _, t, _, _ in run.opened[29 * k:29 * k + 29]] for k in range(4)]


lead = lambda bits: next((i for i, x in enumerate(bits) if not x), len(bits))
chains = list(product((0, 1), repeat=8))
on_chain = [(lead(c), x[:7]) for at in range(0, 256, 4) for c, x in zip(chains[at:], clear([(c, 0) for c in chains[at:at + 4]]))]
on_comb = [(at + j, x[7:]) for at in range(0, 128, 4) for j, x in enumerate(clear([(chains[0], at + j) for j in range(4)]))]
hit = [[0, 0, 0], [0, 0, 0]]
for _ in range(50):
    pairs = fair(8, 128)
    run = Run(8, 128, (0, 0, 0), sources(8, 128, pairs), toss()).play()
    for k, i in product(range(4), (0, 1)):
        seen = [both_ways(t, root(guess() if i else run.total((r, r)))) for _, t, _, r in run.opened[29 * k:29 * k + 29]]
        c, j = ({name for name, x in table if all(y in z for y, z in zip(x, part))} for table, part in ((on_chain, seen[:7]), (on_comb, seen[7:])))
        hit[i] = [x + y for x, y in zip(hit[i], (j == {pairs[k][1]}, c == {pairs[k][0]}, c == {0, 1} and pairs[k][0] in c))]
check("of 200 coins, the squares of all masks give J; give K; leave K = 0 or 1", hit[0][0] == 200 == hit[0][1] + hit[0][2] and hit[1] == [0, 0, 0], *hit)


def solve(rows):
    for i in range(4):
        j = next(r for r in range(i, 4) if rows[r][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x * inv(rows[i][i]) % P for x in rows[i]]
        rows = [r if r is rows[i] else [(x - r[i] * y) % P for x, y in zip(r, rows[i])] for r in rows]
    return [r[4] for r in rows]


hit, table = [0, 0], {value(14, 128, c, j) for c in range(15) for j in range(128)}
for _ in range(100):
    pairs = fair(14, 128)
    run = Run(14, 128, (0, 0, 0), sources(14, 128, pairs), toss()).play()
    for i, roots in enumerate(([root(run.total(((j, "mu"), (j, "mu")))) for j in range(4)], [root(guess()) for _ in range(4)])):
        found = [solve([[run.lam[p][j] for p in range(4)] + [(run.opened[j - 4][1] - s[j] * roots[j]) % P] for j in range(4)]) for s in product((1, -1), repeat=4)]
        hit[i] += [e for e in found if set(e) <= table] == [[value(14, 128, *x) for x in pairs]]
check("of 100 quartets, the opened squares of the four plain values give all four E; control: other squares do not", hit == [100, 0], *hit)

print("5. On shares of five parties, 60 quartets each, half with the tree: the final check passes; the shares of E, less the known term, sum to the true value; this term is not zero")
def shared(lie, plant=None):
    out = [0, 0, 0]
    for _ in range(60):
        (flags, tree), pairs = rng.choice([((0, 0, 0), False), ((1, 1, 1), False), ((0, 0, 0), True), ((0, 1, 1), True)]), fair(12, 128)
        run = Run(12, 128, flags, sources(12, 128, pairs), toss(), parties=5, lie=lie(4 * counts(12, 128, flags, tree)[1]), tree=tree, plant=plant).play()
        shift = [sum(c * run.lie.get(v, 0) for v, c in e.terms.items()) for e in run.e]
        out[0] += run.final()
        out[1] += [(sum(run.own(e)) - s) % P for e, s in zip(run.e, shift)] == [value(12, 128, *x) for x in pairs]
        out[2] += any(s % P for s in shift)
    return out
hidden = lambda m: ((lambda r: (r, r))((rng.randrange(4), "r%d" % rng.randrange(m // 4))))
x = shared(lambda m: {})
check("honest", x == [60, 60, 0], *x)
for plant, what in (("chain", "G in place of its square"), ("comb", "f in place of its square")):
    x = shared(lambda m: {}, plant)
    check("with %s all openings pass the final check, and most quartets hold a false E" % what, x[0] == 60 and x[1] < 15, *x)
x = shared(lambda m: {rng.randrange(m + 4): rng.randrange(1, P)})
check("control: one false opening or link never passes", x[0] == 0, *x)
x = shared(lambda m: {("square", (rng.randrange(4), rng.choice(["c0", "c11", "l1", "h3"]))): rng.randrange(2, P - 1)})
check("control: one false square of a source never passes", x[0] == 0, *x)
x = shared(lambda m: {hidden(m): rng.randrange(1, P)})
check("control: one false hidden slot never passes", x[0] == 0, *x)
x = shared(lambda m: {hidden(m): rng.randrange(1, P), "mend": 1})
check("a false hidden slot that the coordinator takes out of later sums passes, and moves the shares of E by a term that it knows", x == [60, 60, 60], *x)
cross = lambda: (lambda k: ((k, "l0"), (k, "l1")))(rng.randrange(4))


def on_cross(mend):
    out = [0, 0, 0]
    for _ in range(30):
        pairs = fair(12, 128)
        run = Run(12, 128, (1, 1, 1), sources(12, 128, pairs), toss(), parties=5, lie={cross(): rng.randrange(1, P), **mend}).play()
        out[0] += run.final()
        shift = [sum(c * run.lie.get(v, 0) for v, c in e.terms.items()) % P for e in run.e]
        out[1] += [(sum(run.own(e)) - s) % P for e, s in zip(run.e, shift)] == [value(12, 128, *x) for x in pairs]
        out[2] += any(shift)
    return out


x = on_cross({}), on_cross({"mend": 1})
check("the same on a slot of a cross, 30 quartets each: false, and taken out", x[0][0] == 0 and x[1] == [30, 30, 30], *x)

print("6. The products of a half on all bit strings: length, tree | strings on which all are true; of those with zeros after the first zero")


def strings(size, **k):
    out = [0, 0]
    for bits in product((0, 1), repeat=size):
        run = Run(2 * size, 128, (0, 0, 0), {(0, "c%d" % i): (lambda a: a if b else P - a)(rng.randrange(1, P // 2)) for i, b in enumerate(bits)}, None, **k)
        good = [run.true(x) for x in run.prefixes(0, ["c%d" % i for i in range(size)])] == [int(all(bits[:i + 1])) for i in range(size)]
        out = [out[0] + good, out[1] + (good and sorted(bits, reverse=True) == list(bits))]
    return out


for size in range(4, 12):
    for tree in (False, True):
        x = strings(size, tree=tree)
        check("%d, %s |" % (size, tree), x == [2 ** size, size + 1], *x)
x = strings(7, tree=True, plant="wire")
check("control: a tree with the partner i - 2^d fails on some strings, and on none with a tail of zeros", x[0] < 128 and x[1] == 8, *x)

print("7. The wires into the join and the sum, at a chain of 8: true coins of the 9 counts with zeros after the first zero; of the 80 strings of the lower half beside a count of the upper half")


def wired(plant, chains):
    true = 0
    for at in range(0, len(chains), 4):
        coins = [(c, rng.randrange(128)) for c in (chains[at:at + 4] + chains[:3])[:4]]
        run = Run(8, 128, (0, 0, 0), strung(8, coins), toss(), plant=plant).play()
        true += sum(run.true(e) == value(8, 128, lead(c), j) for e, (c, j) in list(zip(run.e, coins))[:len(chains) - at])
    return true


tails, halves = [(1,) * c + (0,) * (8 - c) for c in range(9)], [a + (1,) * c + (0,) * (4 - c) for a in product((0, 1), repeat=4) for c in range(5)]
for plant, what in ((None, "as written"), ("join", "control: the last bit of the lower half in place of its prefix product in the join"), ("sum", "control: the bits of the lower half in place of their prefix products in the sum")):
    x = wired(plant, tails), wired(plant, halves)
    check(what, x[0] == 9 and (x[1] < 80 if plant else x[1] == 80), *x)
print("all checks hold" if not failed else "FAILED: %s" % failed)
sys.exit(1 if failed else 0)
