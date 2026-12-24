"""What a field engine gives the planner. An engine fixes the prime, the multiplier, the limbs and where they lie.

A *vector* holds one field element in each of its slots. Narrow vectors (lists of nreg registers) can be factors, or become factors by a few
additions; wide ones (nwide registers, None where a register is 0) are sums of products that have not been carried."""
import random
from ssa import ANY, Graph, Rng

P384, P521 = 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**521 - 1


class Engine:
    name, p, lanes, isa, slots = None, None, None, "evex", None
    pos = None          # pos[r][l]: the bit at which the limb in lane l of register r stands (None: no limb)
    width = None        # width[r][l]: its bits
    wpos = None         # wpos[r][l]: the weight, an integer, of lane l of wide register r (None: nothing)
    slack = 0           # about what a carried limb has beyond its width, as a share of 2^width
    scale = 1           # a vector holds each element times this (ten limbs: 1/2)
    signed = False      # limbs may be negative
    passes = False      # products can go on in the accumulators of the round before, with no merge between

    loads = True        # a slot can be spread over all slots by a load
    mad = True          # small multiples can be added by the multiplier
    perm_ok = perm2_ok = None                       # which permutations of slots are one instruction (None: all)

    packed = False      # a narrow register holds two limbs a lane, and widen takes instructions
    mad_in = ("factor", "narrow", "wide")           # the kinds of sums in which the multiplier may add small multiples
    into_wide = {}      # operations for a narrow vector to enter a wide sum, beyond the additions
    tight = False       # the second factor has less room than the first, and sums often have to be carried before they are multiplied
    cheap_narrow = False                            # sums of carried values have a carry of their own (carry_narrow)
    masks = 0           # mask registers that the engine takes for itself
    add_class, scale_class, mul_class, bcast_class = "alu", "shift", "mul", "load"
    signed_share = 0.5  # with signed limbs: the size of a carried limb, in units
    halved_when_joined = False

    wide_limit = 0.9    # the spread that a sum may have when it is carried, as a share of 2^64

    def excess(self, size, plan, script, planner):
        """How far sums of products of factors of these sizes would overflow (0: not)."""
        return 0

    # ---- linear steps on one register; None stands for 0, k is a mask of lanes (None: all)
    def plus(self, g, a, b, sign, k):
        if g.is_zero(b):
            return a
        if g.is_zero(a) and sign > 0:
            return self.put(g, None, b, k)
        a = a or g.zero()
        if k is not None and self.isa == "avx2":
            b, k = g.keep(b, k), None
        return (g.add if sign > 0 else g.sub)(a, b, k, a)

    def put(self, g, a, b, k):
        """b in the lanes of k, a in the others"""
        if k is None:
            return b
        if g.is_zero(a) and g.is_zero(b):
            return None
        if g.is_zero(a) or g.is_zero(b):
            x, k = (b, k) if g.is_zero(a) else (a, ~k & 2**self.lanes - 1)
            return g.keep(x, k)
        return g.blend(a, b, k)

    def anew(self, g, a, x, y, sign, k):
        """x + sign y in the lanes of k, a in the others"""
        if g.is_zero(y):
            return self.put(g, a, x, k)
        if g.is_zero(x) and sign > 0:
            return self.put(g, a, y, k)
        if self.isa == "avx2":
            return self.put(g, a, (g.add if sign > 0 else g.sub)(x or g.zero(), y), k)
        return (g.add if sign > 0 else g.sub)(x or g.zero(), y, k, None if g.is_zero(a) else a)

    def times_two(self, g, a, e):
        """a times 2^e[l] in lane l"""
        return a if g.is_zero(a) else g.twice(a) if set(e) == {1} else g.sll(a, e)

    def times_small(self, g, a, b, c): return a if g.is_zero(b) else g.scaled(a or g.zero(), b, c)

    def input_range(self, g, key, r):
        """What a limb of an input in memory may be; it can be stored raised."""
        out = []
        for l in range(self.lanes):
            w = self.width[r][l]
            if w is None:
                out.append(Rng(0, 0))
                continue
            s = g.name((("x",) + key, r, l))
            g.unknowns[s] = (2**w, 0, 8 * 2**w)
            g.outer.add(s)
            up = g.known.get(s, 0) if g.known is not None else 0
            out.append(Rng(up, up + 2**w + int(2**w * self.slack), None if g.known is not None else {s: 1.0}))
        return out

    def runs_on(self, core): return core != "zen3" or self.isa == "avx2"

    def wide_sizes(self, size, script, planner, own, thin=0):
        """For each carry the largest size of what it is given; own(a, b, square): the size of a product of factors of these sizes; thin: of a carried value."""
        from moves import term
        have, mag, out = script["have"], {}, []
        of = lambda i, j: sum(abs(c) * mag.get(planner.ageless(u), thin) for u, c in (term(have[i][j]) or {}).items())
        for _ in range(2):
            out = []
            for s in script["steps"]:
                if s[0] == "product":
                    for j, u in enumerate(have[s[-1]]):
                        if u is not None:
                            mag[planner.ageless(u)] = own(size.get((s[1], 0, j), 0), size.get((s[1], 1, j), 0), s[4]) + (of(s[5], j) if s[5] is not None else 0)
                elif s[0] == "carry":
                    out.append(max(of(s[2], j) for j in range(len(have[s[2]]))))
        return out

    raw = False         # carried limbs keep a known constant, which a factor has to lose again
    banded = False      # the limbs of factors have to lie in bands: bands(ops, script) and refine(script) place them
    loose = False       # narrow registers are right in their low 52 bits only, and no sum is made of them before they are widened
    bare = False        # only carried values are factors, no sums of them
    biases = True       # factors may get a multiple of p
    one = 1             # the unit of ranges
    free_mad = False    # small multiples of any sign can be added exactly

    def alike(self, g, *vs): return vs              # registers that are to meet, in one form
    def forces_bias(self, f): return not self.signed and max(f.values()) < 0
    def start_range(self, g, r, wide, tag): return [self.first_range(r, l, wide) for l in range(self.lanes)]

    def perm_class(self, x):
        from emit import perm_form, perm2_form
        return (perm_form(self.lanes, self.isa, self.move(x[2])) if x[0] == "pm" else perm2_form(self.lanes, self.isa, self.move(x[3])))[0]

    def slot(self, lane): return 0 if self.copies > 1 else lane % self.slots if self.interleaved else lane // (self.lanes // self.slots)
    interleaved = False
    copies = 1          # vertical: every lane holds an element of its own, and the slot is one

    def lanes_of(self, s): return [l for l in range(self.lanes) if self.slot(l) == s]
    def mask(self, slots): return sum(1 << l for l in range(self.lanes) if self.slot(l) in slots)
    def spread(self, per_slot): return [per_slot[self.slot(l)] for l in range(self.lanes)]

    def move(self, idx):
        """Lanes for a permutation of slots; idx[s] is the slot to take (from a second vector: slots and up), or None."""
        out = [None] * self.lanes
        for s, t in enumerate(idx):
            if t is not None:
                for a, b in zip(self.lanes_of(s), self.lanes_of(t % self.slots)):
                    out[a] = b + self.lanes * (t // self.slots)
        return out

    def bcast(self, g, v, s):
        """Slot s of register v in all slots, by a load; None if no load does it."""
        return g.bcast(v, s) if self.slots == self.lanes else None

    @property
    def nreg(self): return len(self.pos)
    @property
    def nwide(self): return len(self.wpos)

    def weights(self, wide=False):
        t = self.wpos if wide else [[None if x is None else 2**x for x in row] for row in self.pos]
        if self.copies > 1:
            return [[(r, l, row[l]) for r, row in enumerate(t) if row[l] is not None] for l in range(self.lanes)]
        return [[(r, l, row[l]) for r, row in enumerate(t) for l in self.lanes_of(s) if row[l] is not None] for s in range(self.slots)]

    def widen(self, a, g=None):
        """A narrow vector as a wide one; in most engines without an instruction."""
        return list(a) + [None] * (self.nwide - self.nreg)

    def times_into(self, g, acc, b, c):
        """The wide vector acc plus c times the narrow vector b."""
        return [self.times_small(g, x, y, c) for x, y in zip(acc, self.widen(b, g))]

    def carry_narrow(self, g, a, tag): return self.carry(g, self.widen(a, g), tag)

    def first_range(self, r, l, wide): return Rng(0, 2**56 if wide else 2**(self.width[r][l] or 0))

    def product(self, g, terms, start, tag):
        """start + the sum of a b over terms (a, b, caps of a, caps of b), a wide vector. a is b for a square. caps[r][l] bounds a limb while
        unknowns are open. start: a list of (sign, wide vector). Free constants are named (tag, anything, lane)."""
        raise NotImplementedError

    def carry(self, g, w, tag):
        """The narrow vector of w; raises are unknowns (tag, anything, lane) with a step and bounds."""
        raise NotImplementedError

    def most(self, role):
        """most[r][l]: the largest limb that a factor may have; role "a", "b" or "s" (of a square)."""
        raise NotImplementedError

    def stairs(self, role):
        """Pairs ((r, l), (r2, l2)): the first limb of a factor in this role may not be below the second."""
        return []

    # ---- numbers
    def decode(self, regs, ranges, wide=False):
        """The elements of a vector, one a slot (vertical: one a lane); ranges say which integers the words stand for."""
        true = lambda x, q: q.lo + (x - q.lo) % 2**64
        inv = pow(self.scale, -1, self.p)
        return [None if any(ranges[r] is not None and ranges[r][l] is ANY for r, l, _ in place) else
                sum(true(regs[r][l], ranges[r][l]) * w for r, l, w in place if ranges[r] is not None) * inv % self.p for place in self.weights(wide)]

    def encode(self, values, ranges, wide=False, edge=0.0):
        """Words within the ranges that stand for the values; with chance edge a limb starts from an end of its range."""
        regs = [None if q is None else [random.getrandbits(64) for _ in range(self.lanes)] for q in ranges]
        for s, place in enumerate(self.weights(wide)):
            place = [x for x in place if ranges[x[0]] is not None]
            if values[s] is None or any(ranges[r][l] is ANY for r, l, _ in place):
                continue
            for _ in range(200):
                pick = self.fit(values[s] * self.scale % self.p, place, ranges, edge)
                if pick:
                    break
            else:
                raise ValueError("no words within the ranges")
            for (r, l, _), x in zip(place, pick):
                regs[r][l] = x % 2**64
        for r, q in enumerate(ranges):              # lanes without a limb
            if q is not None:
                for l, x in enumerate(q):
                    if x is not ANY and (self.wpos[r][l] if wide else self.pos[r][l]) is None:
                        regs[r][l] = random.randint(x.lo, x.hi) % 2**64
        return regs

    def fit(self, value, place, ranges, edge):
        order = sorted(range(len(place)), key=lambda i: place[i][2])
        main = [i for i in order if self.is_limb(place[i])]
        x = [0] * len(place)
        for i in order:
            q = ranges[place[i][0]][place[i][1]]
            x[i] = random.choice((q.lo, q.hi)) if random.random() < edge else random.randint(q.lo, q.hi)
        rng = lambda i: ranges[place[i][0]][place[i][1]]
        steps = [place[b][2] // place[a][2] for a, b in zip(main, main[1:])] + [-(-self.p // place[main[-1]][2])]
        if all(rng(i).hi - rng(i).lo + 1 >= s > 1 for i, s in zip(main, steps)):            # every limb has room for a whole digit
            for i, s in zip(main, steps):
                x[i] = min(x[i], rng(i).hi + 1 - s)
            rest = (value - sum(v * w for v, (_, _, w) in zip(x, place))) % self.p
            for i, s in zip(main, steps):
                x[i] += rest // place[i][2] % s
            if sum(v * w for v, (_, _, w) in zip(x, place)) % self.p == value:
                return x
        base = [ranges[place[i][0]][place[i][1]].lo if i in main else x[i] for i in range(len(place))]
        rest = (value - sum(b * place[i][2] for i, b in enumerate(base))) % self.p
        # digits from the lowest limb up: each takes the residue that it must have, at a place in its range near the one drawn
        for n, i in enumerate(main):
            q, w = ranges[place[i][0]][place[i][1]], place[i][2]
            if n + 1 < len(main):
                step = place[main[n + 1]][2] // w
                d = rest // w % step
                d += max(0, (x[i] - q.lo - d) // step) * step
                if q.lo + d > q.hi:
                    return None
                while rest < d * w:
                    rest += self.p * (1 + (d * w - rest) // self.p)
                    if (rest // w - d) % step:
                        return None
            else:
                d = rest // w
                if q.lo + d > q.hi:
                    return None
            rest -= d * w
            base[i] = q.lo + d
        return base

    def within(self, x, q): return q.holds(x)

    def is_limb(self, place): return place[0] < self.nreg

    # ---- prices for the planner, read off small graphs
    room = 2**8         # how far the low bits of constants may move a carried limb
    shifted = None      # shifted(terms): how many high sums of a sum of products (size, size, square) are too large to be merged by the multiplier
    helps = False       # where no constants are found, built sums get constants of their own before their carry
    two_forms = False   # product() takes alone: the result is only carried
    typical = 2         # the size of factors, in units, at which prices are read

    def carry_room(self, r, l):
        """The range of what constants can add to a carried limb through the carry from below."""
        return 0, 2**(64 - self.width[r][l])

    def nothing(self, g, tag, slots):
        """A narrow constant that stands for 0 in the slots named, with limbs of some units to be chosen (Graph.linear)."""
        raise NotImplementedError

    def prices(self, core):
        """Operations by class and latencies: of a product without the preparation of its factors, of each preparation, and so on."""
        from emit import counts, path_bound
        key = (self.name, core)
        if key in PRICES:
            return PRICES[key]
        small = [[int(2**(x or 0) * self.typical) for x in row] for row in self.width]

        def trial(make, wide=0, late=None):
            g = Graph(self.lanes, self.isa)
            g.lenient = True
            g.centre, g.sums = {}, {}
            rng = lambda r, w: self.start_range(g, r, w, None) if self.one > 1 else [self.first_range(r, l, False) if not w else Rng(0, 2**52) for l in range(self.lanes)]
            v = [[g.state(rng(r, i < wide), (("W" if i < wide else "N",),)) if late is None or i in late else g.input(rng(r, i < wide)) for r in range(self.nwide if i < wide else self.nreg)] for i in range(4)]
            out = [x for x in make(g, *v) if x is not None]
            for x in out:
                g.close(g.state([ANY] * self.lanes), x)
            c = counts(g)
            c.pop("load", 0) if late else None
            return c, path_bound(g, core, once=True)
        P = lambda g, tag, *ts, start=(): self.product(g, [(a, b, small, small) for a, b in ts], list(start), tag)
        minus = lambda a, *bs: {k: a.get(k, 0) - sum(b.get(k, 0) for b in bs) for k in set(a).union(*bs)}
        mul, lm = trial(lambda g, a, b, c, d: P(g, 1, (a, b)))
        sqr, ls = trial(lambda g, a, b, c, d: P(g, 1, (a, a)))
        same_a = minus(trial(lambda g, a, b, c, d: P(g, 1, (a, b)) + P(g, 2, (a, c)))[0], mul)
        same_b = minus(trial(lambda g, a, b, c, d: P(g, 1, (a, b)) + P(g, 2, (c, b)))[0], mul)
        pa, pb = minus(mul, same_a), minus(mul, same_b)
        ps = minus(sqr, minus(trial(lambda g, a, b, c, d: P(g, 1, (a, b)) + P(g, 2, (a, a)))[0], mul))      # what a square shares with the role a
        psb = minus(sqr, minus(trial(lambda g, a, b, c, d: P(g, 1, (b, a)) + P(g, 2, (a, a)))[0], mul))
        both = lambda x, y: {k: x.get(k, 0) + y.get(k, 0) for k in set(x) | set(y)}
        out = dict(mul=minus(mul, pa, pb), a=pa, b=pb, sqr=sqr, sa=ps, sb=psb, lmul=lm, lsqr=ls,
                   la=trial(lambda g, a, b, c, d: P(g, 1, (a, b)), late={0})[1], lb=trial(lambda g, a, b, c, d: P(g, 1, (a, b)), late={1})[1])
        for name, ts, whole in (("mm", lambda a, b, c, d: [(a, b), (c, d)], both(mul, mul)), ("ms", lambda a, b, c, d: [(a, b), (c, c)], both(mul, sqr)),
                                ("ss", lambda a, b, c, d: [(a, a), (c, c)], both(sqr, sqr))):
            c, l = trial(lambda g, *v: P(g, 1, *ts(*v)))
            out["save" + name], out["l" + name] = {k: v - c.get(k, 0) for k, v in whole.items()}, l
        c, _ = trial(lambda g, w, a, b, d: P(g, 1, (a, b), start=[(1, w)]), 1)
        out["start"], out["lstart"] = minus(c, mul), trial(lambda g, w, a, b, d: P(g, 1, (a, b), start=[(1, w)]), 1, late={0})[1]
        out["startn"] = minus(trial(lambda g, w, a, b, d: P(g, 1, (a, b), start=[(1, self.widen(w, g))]))[0], mul)
        out["starts"] = minus(trial(lambda g, w, a, b, d: P(g, 1, (a, a), start=[(1, w)]), 1)[0], sqr)
        out["startns"] = minus(trial(lambda g, w, a, b, d: P(g, 1, (a, a), start=[(1, self.widen(w, g))]))[0], sqr)
        out["carry"], out["lcarry"] = trial(lambda g, w, a, b, d: self.carry(g, w, 1), 1)
        out["carryn"], _ = trial(lambda g, w, a, b, d: self.carry_narrow(g, w, 1))
        for name, pair in (("m", lambda a, b: (a, b, small, small)), ("s", lambda a, b: (a, a, small, small))):       # what a result saves that is only carried
            f = lambda alone: trial(lambda g, a, b, c, d: self.carry(g, self.product(g, [pair(a, b)], [], 1, alone=alone), 2))[0] if self.two_forms else {}
            x, y = f(False), f(True)
            out["alone" + name] = {k: x.get(k, 0) - y.get(k, 0) for k in set(x) | set(y)}
        if self.one == 1:                           # the spread of a column, as a share of 2^64: alpha + beta a b for factors of a and b units
            def spread(m, square):
                g, cap = Graph(self.lanes, self.isa), [[int(2**(x or 0) * m) for x in row] for row in self.width]
                g.lenient = True
                a, b = ([g.input([Rng(0, c) for c in row]) for row in cap] for _ in "ab")
                return max(x.hi - x.lo for v in self.product(g, [(a, a if square else b, cap, cap)], [], 1) if v is not None for x in v.r if x is not ANY) / 2**64
            for k in (0, 1):
                x, y = (0, 0) if self.tight else (spread(1, k), spread(1 if self.bare else 2, k))
                out["column", k] = x - (y - x) / 3, (y - x) / 3
        PRICES[key] = out
        return out


PRICES = {}
