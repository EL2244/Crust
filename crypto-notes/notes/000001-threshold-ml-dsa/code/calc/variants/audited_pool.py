#!/usr/bin/env python3
"""The pool of audited Glaze: links opened inside the engine (proofs/glaze-audited.md, Lemmas M1 and M2 and the rules of section 3).

Run: python3 audited_pool.py   (from code/calc/variants; about a minute)
It checks the layout and the program with no MAC rows, the redraw and the coin pads, and it prints the chance that a ground pool name meets an earlier one. Controls: planted faults are refused or seen to leak.
"""
import bisect
import math
import os
import random
import sys

HERE = next(d for d in [os.path.dirname(os.path.abspath(__file__))] + sys.path if os.path.exists(os.path.join(d, "comb-128.txt")))
Q = 8380417
P = 240 * Q * 8192 + 1
UNIT, SLOTS, CAPS = 3 << 37, 16384, (176, 192, 24)
COMB = [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()]
failed = []


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found)
    failed.extend([] if ok else [name])


# ---------------------------------------------------------------- the layout
KINDS = {
    "one": (2, [(0, 0), (0, 1)]),
    "pair": (2, [(0, 0), (1, 1), (0, 1)]),
    "base": (4, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)]),
    "five": (6, [(0, 0)] + [(0, j) for j in range(1, 6)]),
}
STACK, PLAIN = (6, [(l, 3 + g) for g in range(3) for l in range(3)]), (4, [])
units = lambda kind, n: {"one": n - 1, "pair": 1, "base": 1, "five": 3}[kind]
up = lambda x: -(-x // SLOTS)


def layout(attempts, n, macs):
    """Ciphertexts, pairs, and the hidden slots of each pair."""
    blocks = [(STACK, 0)] * up(2 * attempts) if macs else [(PLAIN, 0)] * up(attempts)
    for kind in KINDS:
        total = units(kind, n) * attempts
        blocks += [(KINDS[kind], min(SLOTS, total - g * SLOTS)) for g in range(up(total))]
    at, pairs, hidden = 0, [], []
    for (size, ps), used in blocks:
        pairs += [(at + a, at + b) for a, b in ps]
        hidden += [SLOTS - used * (a == b) for a, b in ps]
        at += size
    return at, pairs, hidden


def row_sums(size, pairs):
    assert len({tuple(sorted(p)) for p in pairs}) == len(pairs), "a pair comes twice"
    b = [dict() for _ in range(size)]
    for x, y in pairs:
        b[x][y] = b[y][x] = 2 if x == y else 1
    degree = [sum(r.values()) for r in b]
    return [sum(v * degree[y] for y, v in b[x].items()) for x in range(size)]


def fits(attempts, n):
    c, p, _ = layout(attempts, n, False)
    return c <= CAPS[0] and len(p) <= CAPS[1]


print("1. Layout: chain | ciphertexts, pairs of one full layout | of two | largest row of B^2 | most attempts in a session")
for n in (12, 13, 14, 15, 16, 18, 19, 21, 22):
    (c1, p1, _), (c2, p2, _) = layout(SLOTS, n, False), layout(2 * SLOTS, n, False)
    most = bisect.bisect_left(range(4 * SLOTS), True, key=lambda a: not fits(a, n)) - 1  # both counts rise with the attempts
    check(f"{n} |", (c1, len(p1)) == (2 * n + 26, 2 * n + 26) and c2 <= CAPS[0] and max(row_sums(c2, p2)) <= CAPS[2], c1, len(p1), "|", c2, len(p2), "|", max(row_sums(c2, p2)), "|", most)
c, p, _ = layout(3 * SLOTS, 22, False)
check("control: three full layouts at a chain of 22 pass the caps", c > CAPS[0], c, len(p))


# ---------------------------------------------------------------- the program of one attempt, as in glaze_layout.py up to the links
class Fault(Exception):
    pass


def inv(x):
    return pow(x, P - 2, P)


HALF = inv(2)
COEFF = [sum((-1) ** bin(~j & s & 127).count("1") * COMB[j] for j in range(128)) * inv(128) % P for s in range(128)]


class Form:
    """A constant plus variables times public factors, the fresh values that it reads, and its first round."""

    def __init__(self, terms=None, const=0, reads=frozenset(), ready=0):
        self.terms, self.const, self.reads, self.ready = terms or {}, const % P, reads, ready

    def plus(self, other, a=1, b=1):
        t = {v: c * a % P for v, c in self.terms.items()}
        for v, c in other.terms.items():
            t[v] = (t.get(v, 0) + c * b) % P
        return Form(t, self.const * a + other.const * b, self.reads | other.reads, max(self.ready, other.ready))


class Run:
    """The program on totals of fresh values. With targets, each masked opening sets its mask instead (the redraw)."""

    def __init__(self, n, far, values, lam, targets=None, plant=None):
        self.lam = lam
        self.n, self.far, self.v, self.targets, self.plant = n, far, values, targets, plant
        self.sources = ["c%d" % i for i in range(n)] + ["j%d" % i for i in range(7)]
        self.twins = {"c%d" % i: 1 for i in range(n - 2)}
        self.twins.update({"j2": 1, "j3": 1, "j4": 5, "j5": 5, "j6": 5})
        self.pairs = {frozenset(("c%d" % (n - 2), "c%d" % (n - 1))), frozenset(("j0", "j1")), frozenset(("j0", "j2")), frozenset(("j1", "j2"))}
        self.pairs |= {frozenset((s, "%s.t%d" % (s, j))) for s, k in self.twins.items() for j in range(k)}
        self.opened, self.used, self.round = [], {}, 0
        self.root = {s: min(values[s], P - values[s]) for s in self.sources}  # the root below P/2 of the opened square

    def var(self, x):
        return Form({x: 1}, 0, frozenset([x]))

    def prod(self, x, y):
        if frozenset((x, y)) not in self.pairs:
            raise Fault("L4: no pair holds the product of %s and %s" % (x, y))
        return Form({(x, y): 1}, 0, frozenset([x, y]))

    def value(self, f):
        s = f.const
        for x, c in f.terms.items():
            names = x if isinstance(x, tuple) else (x,)
            if any(self.v.get(y) is None for y in names):
                raise Fault("redraw: a value reads a mask that is not yet set")
            s += c * math.prod(self.v[y] for y in names)
        return s % P

    def tie(self, y, mask):
        if y.ready > self.round:
            raise Fault("a value opens before an opening that it reads has returned")
        if mask in self.used and self.plant not in ("loose", "loose mask"):
            raise Fault("L5: the mask %s serves twice" % mask)
        if mask in self.sources:
            raise Fault("L5: %s is a source" % mask)
        self.used[mask] = self.round
        if self.targets is not None:
            if self.v.get(mask) is None:
                self.v[mask] = (self.value(y) - self.targets[len(self.opened)][0]) % P
        self.opened.append(((self.value(y) - self.v[mask]) % P, self.round, y.reads, mask))
        return self.opened[-1][0]

    def sign(self, s, scale=1):
        return Form({s: scale * inv(self.root[s]) % P}, 0, frozenset([s]))

    def both(self, s, t, scale=1):
        f = self.prod(s, t)
        return Form({x: scale * inv(self.root[s] * self.root[t] % P) % P for x in f.terms}, 0, f.reads)

    def by_sign(self, s, j, y):
        r = "%s.t%d" % (s, j)
        t, i = self.tie(y, r), inv(self.root[s])
        f = self.var(s).plus(self.prod(s, r), t * i, i)
        f.ready = self.round + 1
        return f

    def chain_step(self):
        if self.bit >= 0:
            y = self.chain.plus(Form(const=1))
            self.chain = y.plus(self.by_sign("c%d" % self.bit, 0, y), HALF, HALF)
            self.bit -= 1

    def form(self, t):
        f = Form(const=COEFF[t])
        for i in range(3):
            f = f.plus(self.sign("j%d" % i, COEFF[t | 1 << i]))
        for a, b in ((0, 1), (0, 2), (1, 2)):
            f = f.plus(self.both("j%d" % a, "j%d" % b, COEFF[t | 1 << a | 1 << b]))
        return f.plus(self.triple, 1, COEFF[t | 7])

    def merge(self, x, s, j, y):
        return x.plus(self.by_sign(s, j, y))

    def play(self):
        n = self.n
        top = (self.far * inv(UNIT) - n) % P
        q = (1 + top) * HALF * HALF % P
        a, b = "c%d" % (n - 2), "c%d" % (n - 1)
        self.chain = Form(const=HALF + q).plus(self.sign(a, HALF + q)).plus(self.sign(b, q)).plus(self.both(a, b, q))
        self.bit = n - 3
        self.chain_step()
        self.triple = self.by_sign("j2", 0, self.both("j0", "j1"))
        last = max(n - 3, 4)  # the last round with a twin; List and Toss follow with no opening, then Link
        for s in range(1, last + 1):
            self.round = s
            self.chain_step()
            if s == 1:
                level = []
                for side in range(2):
                    for x in range(2):
                        for z in range(2):
                            given, var = (x << 4 | z << 6, 5) if side == 0 else (8 | x << 5 | z << 6, 4)
                            level.append(self.merge(self.form(given), "j%d" % var, 2 * x + z, self.form(given | 1 << var)))
            elif s == 2:
                level = [self.merge(level[2 * u], "j6", u, level[2 * u + 1]) for u in range(4)]
            elif s == 3:
                level = [self.merge(level[0], "j4", 3 if self.plant in ("twice", "loose") else 4, level[1]), self.merge(level[2], "j5", 4, level[3])]
            elif s == 4:
                level = [self.merge(level[0], "j3", 0, level[1])]
        self.e = self.chain.plus(level[0], UNIT, 1)
        self.round = last + (0 if self.plant == "early" else 3)
        masks = {"one mask": ("m1", "m1", "m3", "m4"), "loose mask": ("m1", "m1", "m3", "m4"), "source": ("c0", "m2", "m3", "m4")}
        for weight, mask in zip(self.lam, masks.get(self.plant, ("m1", "m2", "m3", "m4"))):
            self.tie(self.e.plus(Form(), -weight % P, 0), mask)  # minus the link: -(lambda E) - mu
        # L5: no value reads a mask whose opening comes in the same round or later, also inside a product.
        for _, rnd, reads, _ in self.opened:
            for x in reads:
                if self.used.get(x, -1) >= rnd and self.plant not in ("loose", "loose mask"):
                    raise Fault("L5: a value reads the mask %s of its own or a later round" % x)
        return self


def fresh(n, rng):
    names = ["c%d" % i for i in range(n)] + ["j%d" % i for i in range(7)]
    names += ["c%d.t0" % i for i in range(n - 2)] + ["j2.t0", "j3.t0"] + ["j%d.t%d" % (i, j) for i in (4, 5, 6) for j in range(5)]
    return {x: rng.randrange(1, P) for x in names + ["m1", "m2", "m3", "m4"]}


def with_bits(values, bits):
    for s, bit in bits.items():
        low = min(values[s], P - values[s])
        values[s] = low if bit else P - low


def far_of(level):
    per_nat = UNIT / math.log(2)
    return (round(level * per_nat) + round(3.5 * per_nat) // 2 + P // 2) % P


rng = random.Random(1)
weights = lambda: [rng.randrange(P) for _ in range(4)]


def redraws(n, far, plant=None):
    """Of 200 redraws (new roots, masks solved in order): how many keep every opened value, and how many of these change E."""
    kept = moved = 0
    for _ in range(200):
        lam = weights()
        first = Run(n, far, fresh(n, rng), lam, plant=plant).play()
        again = fresh(n, rng)
        for s in first.sources:
            again[s] = first.v[s] if rng.randrange(2) else P - first.v[s]
        for mask in first.used:
            again[mask] = None
        second = Run(n, far, again, lam, targets=first.opened, plant=plant).play()
        third = Run(n, far, dict(second.v), lam, plant=plant).play()
        same = [o[0] for o in third.opened] == [o[0] for o in first.opened]
        kept, moved = kept + same, moved + (same and third.value(third.e) != first.value(first.e))
    return kept, moved


print("\n2. Program: chain | values in use, products, openings from round 4, rounds with List, Toss and Link | pairs (K, J) with true E and links | redraws that keep all openings, and move E")
PLAYED = {}  # chain: rounds of the program
for n, level in ((12, 2.0), (13, 2.41), (14, 2.79), (16, 3.565), (18, 4.26), (19, 4.39), (21, 5.31), (22, 5.52)):
    far, good = far_of(level), 0
    for k in range(n + 1):
        for j in range(128):
            v, lam = fresh(n, rng), weights()
            bits = {"c%d" % i: 1 if i < k else (0 if i == k else rng.randrange(2)) for i in range(n)}
            bits.update({"j%d" % i: j >> i & 1 for i in range(7)})
            with_bits(v, bits)
            run = Run(n, far, v, lam).play()
            due = (k * UNIT + COMB[j]) % P if k < n else (far + COMB[j]) % P
            good += run.value(run.e) == due and all((-o[0] - v["m%d" % (i + 1)] - lam[i] * due) % P == 0 for i, o in enumerate(run.opened[-4:]))
    (kept, moved), PLAYED[n] = redraws(n, far), run.round + 1
    check(f"{n} |", good == 128 * (n + 1) and kept == 200 and moved > 190 and len(run.opened) == n + 18 and run.round + 1 == n + 1,
          len(v), n + 7 + len(run.pairs), len(run.opened), run.round + 1, "|", good, "of", 128 * (n + 1), "|", kept, moved)
for plant, what in (("twice", "sign 4 takes twin 3 twice"), ("early", "the links open with the last twin"), ("one mask", "two links under one mask"), ("source", "a link under a source")):
    try:
        Run(13, far_of(2.41), fresh(13, rng), weights(), plant=plant).play()
        check("control: " + what + " is refused", False)
    except Fault as f:
        check("control: " + what + " is refused", True, "(" + str(f) + ")")
kept, moved = redraws(13, far_of(2.41), "loose mask")
check("control: two links under one mask, with the test off, fix E: redraws that keep all openings, and move E", kept < 20 and moved == 0, kept, moved)


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] % P), None)
        if pivot is not None:
            rows[r], rows[pivot] = rows[pivot], rows[r]
            for i in range(len(rows)):
                if i != r:
                    f = rows[i][col] * inv(rows[r][col]) % P
                    rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
            r += 1
    return r


def free_pads(h, split):
    """How many of the h - 1 free pads on E stay free given the link shares of h honest parties."""
    pairs = [(i, l) for i in range(h) for l in range(i + 1, h)]
    lam = [weights() for _ in range(h)] if split else [weights()] * h
    sign = lambda i, pair: 1 if i == pair[0] else -1 if i == pair[1] else 0
    shown = [[sign(i, pair) * (lam[i][j] if t == 0 else t == j + 1) for pair in pairs for t in range(5)] for i in range(h) for j in range(4)]
    pads = [[sign(i, pair) * (t == 0) for pair in pairs for t in range(5)] for i in range(h)]
    return rank(shown + pads) - rank(shown)


print("\n3. Coin pads of h honest parties: free pads on E after the links, with one toss; with a toss each")
for h in (2, 3, 5, 9):
    check(f"h = {h}:", free_pads(h, False) == h - 1 and free_pads(h, True) < h - 1, free_pads(h, False), free_pads(h, True))

print("\n4. Small terms")
print(f"control: a pool name of 32 bytes that cheaters can grind meets an earlier one with chance 2^{180 + 64 - 256} at the caps; of 64 bytes 2^{2 * 180 - 513}")

print("all checks hold" if not failed else "A CHECK FAILED")
sys.exit(bool(failed))
