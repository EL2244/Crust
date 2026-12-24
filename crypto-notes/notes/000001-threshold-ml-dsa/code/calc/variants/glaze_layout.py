#!/usr/bin/env python3
"""Glaze's program on the engine: the caps of its layout, one use of each mask, the values that it gives, the redraw,
and the small terms of the engine's step (proofs/glaze.md, Lemmas L, U, F, C and 6).
Run: python3 glaze_layout.py   (from code/calc/variants; standard library only)

The layout follows code/glaze/engine/src/place.rs and the program follows gates.rs, written again here from the text
of specs/glaze.md, section 7. The rows come from _glaze_rows.py and the comb from comb-128.txt. Each check has a control
that must fail.
"""
import math
import os
import random

from _glaze_rows import TABLE_3B, TABLE_3E, table_3

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 8380417
P = 240 * Q * 8192 + 1
UNIT = 3 << 37
SLOTS = 16384
CAPS = (176, 192, 24)


def rows():
    return [(r.t, r.n, r.level / 10, r.chain) for r in table_3()]


COMB = [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()]

# ---------------------------------------------------------------- the layout (L1)
KINDS = {
    "one": (2, [(0, 0), (0, 1)]),
    "pair": (2, [(0, 0), (1, 1), (0, 1)]),
    "base": (4, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)]),
    "five": (6, [(0, 0)] + [(0, j) for j in range(1, 6)]),
}
STACK = (6, [(l, 3 + g) for g in range(3) for l in range(3)])


def units(kind, n):
    return {"one": n - 1, "pair": 1, "base": 1, "five": 3}[kind]


def layout(attempts, n):
    up = lambda x: -(-x // SLOTS)
    blocks = [STACK] * up(2 * attempts)
    for kind in KINDS:
        blocks += [KINDS[kind]] * up(units(kind, n) * attempts)
    at, pairs = 0, []
    for size, ps in blocks:
        pairs += [(at + a, at + b) for a, b in ps]
        at += size
    return at, pairs


def row_sums(size, pairs):
    assert len({tuple(sorted(p)) for p in pairs}) == len(pairs), "a pair comes twice"
    b = [dict() for _ in range(size)]
    for x, y in pairs:
        if x == y:
            b[x][x] = 2
        else:
            b[x][y] = b[y][x] = 1
    degree = [sum(r.values()) for r in b]
    return [sum(v * degree[y] for y, v in b[x].items()) for x in range(size)]


print("rows of B^2:", ", ".join("%s %s" % (k, row_sums(*KINDS[k])) for k in KINDS), ", stack", row_sums(*STACK))
four = (4, [(i, i) for i in range(4)] + [(i, j) for i in range(4) for j in range(i + 1, 4)])
print("control, four base signs with all six products: largest row", max(row_sums(*four)), "against the cap", CAPS[2])
print("chain  one full layout  two full layouts  largest row  most attempts in one session")


def caps(n):
    c1, p1 = layout(SLOTS, n)
    c2, p2 = layout(2 * SLOTS, n)
    assert (c1, len(p1)) == (2 * n + 34, 2 * n + 44)
    lo, hi = 1, 10 * SLOTS
    while lo < hi:
        mid = (lo + hi + 1) // 2
        c, p = layout(mid, n)
        if c <= CAPS[0] and len(p) <= CAPS[1]:
            lo = mid
        else:
            hi = mid - 1
    print("%3d    %3d, %3d         %3d, %3d          %2d           %d" % (n, c1, len(p1), c2, len(p2), max(row_sums(c2, p2)), lo))


for n in sorted({r[3] for r in rows()}):
    caps(n)
c, p = layout(3 * SLOTS, 22)
print("control, three full layouts at n = 22: %d ciphertexts and %d pairs, within the caps: %s" % (c, len(p), c <= CAPS[0] and len(p) <= CAPS[1]))


# ---------------------------------------------------------------- the program of one attempt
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

    def __init__(self, n, far, values, targets=None, plant=None):
        self.n, self.far, self.v, self.targets, self.plant = n, far, values, targets, plant
        self.sources = ["c%d" % i for i in range(n)] + ["j%d" % i for i in range(7)]
        self.twins = {"c%d" % i: 1 for i in range(n - 2)}
        self.twins.update({"j2": 1, "j3": 1, "j4": 5, "j5": 5, "j6": 5})
        self.pairs = {frozenset(("c%d" % (n - 2), "c%d" % (n - 1))), frozenset(("j0", "j1")), frozenset(("j0", "j2")), frozenset(("j1", "j2"))}
        self.pairs |= {frozenset((s, "%s.t%d" % (s, j))) for s, k in self.twins.items() for j in range(k)}
        self.pairs |= {frozenset(("key%d.%d" % (v // 3, l), "m%d" % v)) for v in range(6) for l in range(3)}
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
        if mask in self.used and self.plant != "loose":
            raise Fault("L5: the mask %s serves twice" % mask)
        if mask in self.sources or mask.startswith("key0") or mask in ("m1", "m2", "m3", "m4"):
            raise Fault("L5: %s is a source, a first key or a bare mask" % mask)
        self.used[mask] = self.round
        if self.targets is not None:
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
        f = Form(const=COEFF[t] + (1 if self.plant == "coeff" and t == 0 else 0))
        for i in range(3):
            f = f.plus(self.sign("j%d" % i, COEFF[t | 1 << i]))
        for a, b in ((0, 1), (0, 2), (1, 2)):
            f = f.plus(self.both("j%d" % a, "j%d" % b, COEFF[t | 1 << a | 1 << b]))
        return f.plus(self.triple, 1, COEFF[t | 7])

    def merge(self, x, s, j, y):
        return x.plus(self.by_sign(s, j, y))

    def play(self):
        n = self.n
        self.links = [self.tie(self.var("key0.%d" % l), "key1.%d" % l) for l in range(3)]
        top = (self.far * inv(UNIT) - n) % P
        q = (1 + top) * HALF * HALF % P
        a, b = "c%d" % (n - 2), "c%d" % (n - 1)
        self.chain = Form(const=HALF + q).plus(self.sign(a, HALF + q)).plus(self.sign(b, q)).plus(self.both(a, b, q))
        self.bit = n - 3
        self.chain_step()
        self.triple = self.by_sign("j2", 0, self.both("j0", "j1"))
        last = max(n - 2, 5) - (1 if self.plant == "early" else 0)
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
        self.tied = self.tie(self.e, "m1" if self.plant == "bare" else "m0")
        # L5: no value reads a mask whose opening comes in the same round or later, also inside a product.
        for _, rnd, reads, _ in self.opened:
            for x in reads:
                if self.used.get(x, -1) >= rnd and self.plant != "loose":
                    raise Fault("L5: a value reads the mask %s of its own or a later round" % x)
        return self

    def macs(self):
        """The MACs of E and mu_1..4 as gates.rs keeps them, by coordinate of the first key."""
        out = []
        for v in range(5):
            row = []
            for l in range(3):
                held = self.value(self.prod("key%d.%d" % (v // 3, l), "m%d" % v))
                x = held + (self.links[l] * self.v["m%d" % v] if v >= 3 and self.plant != "unlinked" else 0)
                row.append((x + (self.tied * self.v["key0.%d" % l] if v == 0 else 0)) % P)
            out.append(row)
        return out


def fresh(n, rng):
    names = ["c%d" % i for i in range(n)] + ["j%d" % i for i in range(7)]
    names += ["c%d.t0" % i for i in range(n - 2)] + ["j2.t0", "j3.t0"] + ["j%d.t%d" % (i, j) for i in (4, 5, 6) for j in range(5)]
    names += ["key%d.%d" % (p, l) for p in range(2) for l in range(3)] + ["m%d" % v for v in range(6)]
    return {x: rng.randrange(1, P) for x in names}


def with_bits(values, bits):
    for s, bit in bits.items():
        low = min(values[s], P - values[s])
        values[s] = low if bit else P - low


def far_of(level_hundredths):
    per_nat = UNIT / math.log(2)
    return (round(level_hundredths / 100 * per_nat) + round(3.5 * per_nat) // 2 + P // 2) % P


rng = random.Random(1)


def redraws(n, far, plant=None):
    """How many of 200 redraws (new roots, new free values, masks solved in order) keep every opened value."""
    kept = 0
    for _ in range(200):
        first = Run(n, far, fresh(n, rng), plant=plant).play()
        again = fresh(n, rng)
        for s in first.sources:
            again[s] = first.v[s] if rng.randrange(2) else P - first.v[s]
        for mask in first.used:
            again[mask] = None
        second = Run(n, far, again, targets=first.opened, plant=plant).play()
        kept += [o[0] for o in Run(n, far, dict(second.v), plant=plant).play().opened] == [o[0] for o in first.opened]
    return kept


print("chain  fresh values  products  openings from round 4  rounds  all (K, J) give E and the MACs  redraws that keep every opening")


def gives(n, far, plant=None):
    """On how many pairs (K, J) the run gives E, on how many the MACs of the values that it holds, on how many both, and the last run."""
    seen = [0, 0, 0]
    for k in range(n + 1):
        for j in range(128):
            v = fresh(n, rng)
            bits = {"c%d" % i: 1 if i < k else (0 if i == k else rng.randrange(2)) for i in range(n)}
            bits.update({"j%d" % i: j >> i & 1 for i in range(7)})
            with_bits(v, bits)
            run = Run(n, far, v, plant=plant).play()
            e = run.value(run.e)
            due = (k * UNIT + COMB[j]) % P if k < n else (far + COMB[j]) % P
            values = [e] + [v["m%d" % i] for i in range(1, 5)]
            a, b = e == due, run.macs() == [[v["key0.%d" % l] * x % P for l in range(3)] for x in values]
            seen = [seen[0] + a, seen[1] + b, seen[2] + (a and b)]
    return seen, run


def program(n, far):
    seen, run = gives(n, far)
    kept = redraws(n, far)
    print("%3d    %3d           %3d       %3d                    %2d      %d of %d                     %d of 200"
          % (n, len(run.v), n + 7 + len(run.pairs), len(run.opened), run.round + 1, seen[2], 128 * (n + 1), kept))


for n, far in sorted({(r[3], far_of(r[2])) for r in rows()}):
    program(n, far)
for plant, what in (("twice", "sign 4 takes twin 3 a second time"), ("early", "E opens one round early"), ("bare", "E opens under mu_1")):
    try:
        Run(13, far_of(241), fresh(13, rng), plant=plant).play()
        print("control,", what + ": passes")
    except Fault as f:
        print("control,", what + ": refused,", f)

print("control, twin 3 of sign 4 twice with the test switched off: redraws that keep every opening %d of 200" % redraws(13, far_of(241), "loose"))
for plant, what in (("coeff", "one coefficient of the comb is off by one"), ("unlinked", "the MACs under the second key leave out its link")):
    print("control, %s: of 1792 pairs (K, J), E is right on %d, the MACs on %d, both on %d" % (what, *gives(13, far_of(241), plant)[0]))

# ---------------------------------------------------------------- small terms
lg = math.log2
binom = lg(math.comb(256, 32))


def two_cases(l, k, cap, box=2 ** 14 - 1):
    """log2 of the two ways in which two draws give one t1, and of the bound on the mean largest mass of t1."""
    vanish, spread = binom + 224 * l * lg(cap), k * 33 * lg(box / Q)
    return vanish, spread, math.ceil((max(vanish, spread) + 1) / 2)


print("two draws of the hidden piece give one t1: log2 of the two cases %.0f and %.0f; mean largest mass of t1 under 2^%.0f" % two_cases(5, 6, 1 / 9))
print("control, the same count with the box as wide as q: log2 of the second case %.0f, so the bound is 2^%.0f and says nothing" % two_cases(5, 6, 1 / 9, Q)[1:])
for qh in (128, 180):
    qrun, m = 64, 7
    once = [qrun + qh - 256, 2 * qrun - 256, 2 * qh - 512, qrun + qh - 508]
    per_key = [lg(math.comb(m, 2)) + qh - 256, 7 + qrun - 256, -293]
    add = lambda xs: lg(sum(2.0 ** (x - max(xs)) for x in xs)) + max(xs)
    print("Q_h = 2^%d, Q_run = 2^64, m = 7: statistical part of Chan 2^%.1f (with seeds of 32 bytes in place of 64 it would be 2^%.1f), of Pair and Trap 2^%.1f"
          % (qh, add(once[1:]), add(once), add(per_key)))
print("eta = exp(2^64 2^-75.78) = %.6f" % math.exp(2 ** (64 - 75.78)))

# ---------------------------------------------------------------- Table 3b
print("Table 3b, chains that Table 3 does not use: chain, one full layout, two full layouts, largest row, most attempts in one session")
for n in sorted({r.chain for r in TABLE_3B} - {r[3] for r in rows()}):
    caps(n)
print("Table 3b, the program on each row's chain and level")
for n, far in sorted({(r.chain, far_of(r.level / 10)) for r in TABLE_3B}):
    program(n, far)


def largest_mass(variance):
    """A bound on every mass of a discrete Gaussian on the integers, at any centre, by Poisson summation."""
    return 1 / math.sqrt(2 * math.pi * variance) / (1 - 2 * sum(math.exp(-2 * math.pi ** 2 * variance * x * x) for x in range(1, 9)))


def seen_mass(variance):
    """The same by direct sums, at 64 centres."""
    weights = [[math.exp(-(x - c / 64) ** 2 / (2 * variance)) for x in range(-200, 201)] for c in range(64)]
    return max(max(w) / sum(w) for w in weights)


for fmt, width, cap in sorted({(r.fmt, r.widths[0] / 1000, 1 / 9 if r.widths[0] > 7000 else 0.4) for r in TABLE_3B}):
    mass = largest_mass(width ** 2) * (1 + 2.0 ** -40) ** 2
    assert seen_mass(width ** 2) <= mass <= cap < seen_mass((width / 8) ** 2)
    print("format %s, first part of deviation %g: largest mass %.4f (seen %.4f; control, an eighth of the deviation: %.2f), under %.3f;"
          " log2 of the two cases %.0f and %.0f; mean largest mass of t1 under 2^%.0f"
          % (fmt.name, width, mass, seen_mass(width ** 2), seen_mass((width / 8) ** 2), cap, *two_cases(fmt.l, fmt.k, cap)))
for qh in (128, 180):
    print("Q_h = 2^%d, Q_run = 2^64, m = 9: statistical part of Pair and Trap 2^%.1f; Chan does not read m"
          % (qh, add([lg(math.comb(9, 2)) + qh - 256, 7 + 64 - 256, -293])))

# ---------------------------------------------------------------- Table 3e
print("Table 3e, chains that no other table uses: chain, one full layout, two full layouts, largest row, most attempts in one session")
for n in sorted({r.chain for r in TABLE_3E} - {r.chain for r in TABLE_3B} - {r[3] for r in rows()}):
    caps(n)
print("Table 3e, the program on each row's chain and level")
for n, far in sorted({(r.chain, far_of(r.level / 10)) for r in TABLE_3E}):
    program(n, far)
assert {(r.fmt, r.widths[0]) for r in TABLE_3E} <= {(r.fmt, r.widths[0]) for r in TABLE_3B}  # the largest masses above serve
