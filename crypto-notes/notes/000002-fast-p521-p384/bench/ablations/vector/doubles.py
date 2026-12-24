"""What the engines in doubles share: limbs are doubles, sums of products are 64-bit integers (bit patterns, added up), and the steps between.

Lanes of empty slots are not followed by ranges. They hold integers of bounded size all the same: sums of a few limbs, and after each product the
carry sets the top 16 bits of a word to those of 1.5 2^52. gen.py runs the kernels with the exceptions of the processor unmasked."""
import ctypes as C
import random
from fractions import Fraction
import circuit
import emit
import fp
import solve
import ssa
from engine import Engine
from fp import FR, S
from ssa import ANY, M64, ONE, Rng

C52 = 3 * 2**51
MAGIC = fp.pattern(C52)


def wrap(g, a, name, low=0):
    """The same register, read as a number from low to low + 2^64 - 1."""
    r = []
    for l, x in enumerate(a.r):
        s = g.name(name + (l,))
        if x is not ANY:
            n = -((x.lo + x.hi) // 2 - low >> 64)
            if g.known is not None:
                x = x.plus(g.word(g.known.get(s, n << 64)))
            elif x.k:
                g.unknowns[s] = (2**64, n << 64, n << 64)
                x = x.plus(Rng(0, 0, {s: 1.0}, {s: ONE}))
            else:
                x = x.plus(g.word(n << 64))
        r.append(x)
    return g.narrow_to(a, r)


def clear(a, low): return all(x is ANY or x.lo - low - 2**54 >> 64 == x.hi - low + 2**54 >> 64 for x in a.r)


def unsigned(g, a, name, free=False):
    """a, with a free constant added if its range would pass a multiple of 2^64, read as unsigned."""
    if not g.choose(name + ("clear",), lambda: clear(a, 0)):
        mid = g.choose(name + ("mid",), lambda: [0 if x is ANY else (2**63 - (x.lo + x.hi) // 2) % 2**64 for x in a.r])
        k = g.unknown([(name[0], name[1:] + ("k",), l) for l in range(g.lanes)]) if free else g.const([0])
        if g.known is None and free:
            k = g.narrow_to(k, [x.plus(g.word(m)) for x, m in zip(k.r, mid)])
        else:
            k = g.const([x.lo + m for x, m in zip(k.r, mid)])
        a = g.add(a, k)
    return wrap(g, a, name)


def down(g, a, n, name):
    """(a or a plus a constant, that >> n)"""
    if g.isa != "avx2" and g.choose(name + ("signed",), lambda: not clear(a, 0) and clear(a, -2**63)):
        return a, g.sra(wrap(g, a, name, -2**63), n, "wide shift")
    a = unsigned(g, a, name)
    return a, g.srl(a, n, "wide shift")


def placed(g, x, want, name, reach):
    """x, with a free constant added if its middle is further than reach from want modulo 2^64 (None: anywhere)."""
    off = g.choose(name + ("off",), lambda: [0 if y is ANY or m is None else (m - (y.lo + y.hi) // 2 + 2**63) % 2**64 - 2**63 for y, m in zip(x.r, want)])
    if max(map(abs, off)) <= reach:
        return x
    k = g.unknown([(name[0], name[1:] + ("place",), l) for l in range(g.lanes)])
    return g.add(x, g.narrow_to(k, [y.plus(g.word(m)) for y, m in zip(k.r, off)]) if g.known is None else g.const([y.lo + m for y, m in zip(k.r, off)]))


def shuffle(g, name, a, pick, f):
    idx = g.const([sum((0x80 if pick[b] is None else 8 * (l % 2) + pick[b]) << 8 * b for b in range(8)) for l in range(g.lanes)])
    return g.new("pick8", g.each(f, (a,), None, None), (a, idx), imm=tuple(pick))


def up32(g, a): return shuffle(g, "up32", a, [None] * 4 + [0, 1, None, None], lambda l, x: Rng(0, 2**48 - 2**32))


def top_twice(g, a):
    """c (1 + 2^32) for the top 16 bits c"""
    def f(l, x):
        g.need(x, 0, M64, "wide top")
        return x.down(48).times(1 + 2**32)
    return shuffle(g, "dup", a, [6, 7, None, None, 6, 7, None, None], f)


def turn_upper(g, a, top):
    """c (1 - 2^32) from c (1 + 2^32), by vpsignd"""
    return g.new("psignd", g.each(lambda l, x: x.down(48).times(1 - 2**32), (top,), None, None), (a, g.const([0xffffffff00000001])))


def under(g, a, bits, top):
    """The low bits of a, under the constant top (words)."""
    if g.isa != "avx2" or set(g.counts(bits)) != {48}:
        return g.low(a, bits, g.const(top))
    t = g.const(top)
    return g.new("blendw", g.each(lambda l, x, y: Rng(0, 2**48 - 1).plus(y), (a, t), None, None), (a, t))


def _shufb(w, op, i):
    a, b, d = w.get(op.src[0]), w.get(op.src[1], len(set(op.src[1].const)) > 1), w.r()
    w.put(f"vpshufb {b}, {a}, {d}")
    return d


def _plain(text):
    def put(w, op, i):
        a, b, d = w.get(op.src[0]), w.get(op.src[1], True), w.r()
        w.put(f"{text} {b}, {a}, {d}")
        return d
    return put


ssa.EXTRA.update(pick8=lambda op, a: [sum((x >> 8 * p & 255) << 8 * b for b, p in enumerate(op.imm) if p is not None) for x in a[0]],
                 psignd=lambda op, a: [x % 2**32 | (-(x >> 32) % 2**32) << 32 for x in a[0]], blendw=lambda op, a: [x % 2**48 | y >> 48 << 48 for x, y in zip(*a)])
emit.PRINT.update(pick8=_shufb, psignd=_plain("vpsignd"), blendw=_plain("vpblendw $0x88,"))
emit.CLASS.update(pick8="shuf", psignd="shift", blendw="shufd")


class Factor(C.Structure): _fields_ = [("n", C.c_int), ("bias", C.c_int), ("u", C.c_int * 10), ("c", C.c_int * 10)]
class Product(C.Structure): _fields_ = [("f", Factor * 2)] + [(n, C.c_int) for n in ("square", "alone", "first", "fix")]
class Bands(C.Structure): _fields_ = [(n, C.c_int) for n in ("nv", "np", "nl")] + [(n, C.c_double) for n in ("spread", "room")] + [("hw", C.c_double * 96), ("frac", C.c_double * 12 * 96), ("has", C.c_int * 96), ("p", Product * 96)]


PLACE = circuit.library("bands").place
PLACE.restype = C.c_double


class Doubles(Engine):
    one, add_class, scale_class, mul_class, free_mad = S, "fadd", "fma", "fma", True
    unit = None         # unit[r][l]: exponent; a limb is an integer times 2^unit
    tol = 2**39         # room, in units, for the low bits of the constants that are taken off carried limbs
    levels = 16

    def lay(self, lanes, isa, vertical):
        self.lanes = self.slots = lanes
        self.isa = isa or ("avx2" if lanes == 4 else "avx512f")
        if vertical:
            self.slots, self.copies = 1, lanes
        if self.isa == "avx2":
            self.perm2_ok = lambda idx: emit.perm2_form(self.lanes, "avx2", self.move(idx)) is not None

    def runs_on(self, core): return core != "zen3" or self.isa == "avx2"
    def half(self, r, l): return int(2**(self.width[r][l] - 1) * (1 + self.slack))
    def base(self, r, l): return C52 + 2**(self.width[r][l] - 1) + self.lift[r]     # what a raw limb has on top
    def skew(self, r, l): return 0                  # where the limbs of this place are centred, if not at the element's level
    def most(self, role): return [[int(self.size[role] * 2**(w or 0)) for w in row] for row in self.width]
    def forces_bias(self, f): return sum(f.values()) != 0 if self.raw else self.banded and max(f.values()) < 0

    def limb(self, g, r, l, centre, more=0):
        u, c, h = fp.two(self.unit[r][l]), int(centre * 2**self.width[r][l]) + self.skew(r, l), self.half(r, l) + more
        b = self.base(r, l) if self.raw else 0
        return FR((b + c - h) * u, (b + c + h) * u, self.unit[r][l], None, {1: b * u * ONE} if b and g.known is None else None)

    def factors(self, g, terms):
        """While ranges are not held to, a raw limb that is offered as a factor counts as a plain one."""
        if not (self.raw and g.lenient):
            return terms
        cut = lambda x, r, l: x if x is ANY or max(-x.lo, x.hi) < fp.two(51 + self.unit[r][l]) else FR(-fp.two(self.width[r][l] - 1 + self.unit[r][l]), fp.two(self.width[r][l] - 1 + self.unit[r][l]), self.unit[r][l])
        plain = {id(a): [g.narrow_to(v, [cut(x, r, l) for l, x in enumerate(v.r)]) for r, v in enumerate(a)] for t in terms for a in t[:2]}
        return [(plain[id(a)], plain[id(b)], c, d) for a, b, c, d in terms]

    def loads_on(self, size, sc, more=(0, 0)):
        """For each slot and group of joined rounds, the sum of the products of the factors' sizes, with more for each multiplication or squaring."""
        out, square = {}, {s[1]: s[4] for s in sc["steps"] if s[0] == "product"}
        for (r, side, j), a in size.items():
            if side == 0:
                q = r
                while q in sc["joined"]:
                    q = sc["joined"][q]
                out[q, j] = out.get((q, j), 0) + a * size.get((r, 1, j), a) + more[square[r]]
        return out

    def widest(self, size, sc, planner, column, more, above):
        """The largest sum on the way to a carry, if a product of factors of sizes a and b has columns of up to column (a b + more), and more counts twice above a load."""
        load, vecs, mag, most = self.loads_on(size, sc, more), sc["vecs"], {}, 0
        load = {k: load[k] + (load[k] - x) * (x > above) for k, x in self.loads_on(size, sc).items()}
        of = lambda u: mag.get(planner.ageless(u), column / 4) if planner.forms[u][1] else 0.5
        for _ in range(2):
            sums = {}
            for s in sc["steps"]:
                if s[0] == "build" and s[2] == "wide":
                    sums[s[5] + s[6] + len(s[4]) - 1] = [f and sum(abs(c) * of(u) for u, c in f.items()) for f in s[8]]
                    most = max([most] + [x for x in sums[s[5] + s[6] + len(s[4]) - 1] if x])
                elif s[0] == "product" and s[1] not in sc["joined"]:
                    i = s[5]
                    for j, u in enumerate(vecs[s[-1]].vals):
                        if u is not None:
                            first = 0 if i is None else (sums[i][j] or 0) if i in sums else 0 if vecs[i].vals is None or vecs[i].vals[j] is None else of(vecs[i].vals[j])
                            mag[planner.ageless(u)] = column * load.get((s[1], j), 0) + first
                            most = max(most, mag[planner.ageless(u)])
        return most

    def centres(self, g, tag): return self.spread(g.centre.get(tag) or [self.usual] * self.slots)
    usual = 0

    def start_range(self, g, r, wide, tag):
        return [Rng(2**61, 2**61 + 2**56)] * self.lanes if wide else [self.limb(g, r, l, c) for l, c in enumerate(self.centres(g, tag))]

    def input_range(self, g, key, r): return [self.limb(g, r, l, c) for l, c in enumerate(self.centres(g, ("x",) + key))]

    def weights(self, wide=False):
        w = Engine.weights(self, wide)
        return w if wide else [[(r, l, x * pow(fp.two(self.unit[r][l]), -1, self.p) % self.p) for r, l, x in place] for place in w]

    def nothing(self, g, tag, lanes):
        k, s = self.centres(g, tag), self.spread(g.sums.get(tag) or [0] * self.slots)
        return [fp.const(g, [(k[l] * self.level[r][l] - s[l] * self.base(r, l) * self.raw) * Fraction(2)**self.unit[r][l] if l in lanes else 0 for l in range(self.lanes)])
                for r in range(self.nreg)]

    # ---- numbers
    def whole(self, ranges):
        return [[x if x is ANY else Rng(-(-x.lo // fp.two(self.unit[r][l])), x.hi // fp.two(self.unit[r][l])) for l, x in enumerate(q)] for r, q in enumerate(ranges)]

    def decode(self, regs, ranges, wide=False):
        if wide:
            return Engine.decode(self, regs, ranges, True)
        return [None if any(ranges[r][l] is ANY for r, l, _ in place) else sum(fp.scaled(fp.real(regs[r][l])) * w for r, l, w in place) % self.p for place in self.weights()]

    def encode(self, values, ranges, wide=False, edge=0.0):
        if wide:
            return Engine.encode(self, values, ranges, True, edge)
        q = self.whole(ranges)
        regs = [[fp.pattern(Fraction(self.base(r, l) * self.raw + random.getrandbits(40)) * Fraction(2)**self.unit[r][l]) for l in range(self.lanes)] for r in range(self.nreg)]
        for s, place in enumerate(Engine.weights(self)):
            if any(q[r][l] is ANY for r, l, _ in place):
                continue
            value = random.randrange(self.p) if values[s] is None else values[s]
            pick = next(x for x in (self.fit(value, place, q, edge) for _ in range(400)) if x)
            for (r, l, _), x in zip(place, pick):
                regs[r][l] = fp.pattern(x * Fraction(2)**self.unit[r][l])
        return regs

    # ---- linear steps; r is found from the register's grid where it matters
    def integer(self, g, v):
        """A register of limbs as integers, for sums of products."""
        if g.is_zero(v) or not fp.is_fp(v):
            return v
        if ("raw", v.id) in g.memo:
            return g.memo["raw", v.id]
        if ("int", v.id) not in g.memo:
            live = [(l, fp.fr(x)) for l, x in enumerate(v.r) if x is not ANY]
            unit = self.unit_of(v)
            off = g.choose(("int", len(g.choices) if g.known is None else g.asked()), lambda: [0 if all(fp.two(52 + unit[l]) <= x.lo and x.hi < fp.two(53 + unit[l]) for l, x in live) else
                           C52 - round(Fraction(dict(live)[l].lo + dict(live)[l].hi, 2 * fp.two(unit[l]) * 2**48)) * 2**48 if l in dict(live) else C52 for l in range(self.lanes)])
            u = fp.add(g, v, fp.const(g, [x * Fraction(2)**unit[l] for l, x in enumerate(off)])) if any(off) else v
            g.memo["int", v.id] = fp.as_int(g, u, [52 + x for x in unit], "pattern")
        return g.memo["int", v.id]

    def unit_of(self, v): return self.unit[0]

    def alike(self, g, *vs):
        real = [v for v in vs if not g.is_zero(v)]
        return vs if all(map(fp.is_fp, real)) else [self.integer(g, v) for v in vs]

    def plus(self, g, a, b, sign, k):
        a, b = self.alike(g, a, b)
        if g.is_zero(b) or not fp.is_fp(b) or (g.is_zero(a) and sign > 0):
            return Engine.plus(self, g, a, b, sign, k)
        if k is not None and self.isa == "avx2":
            return self.times_small(g, a, b, [sign * (k >> l & 1) for l in range(self.lanes)])
        return fp.add(g, a or g.zero(), b, sign, k, a or g.zero())

    def put(self, g, a, b, k): return Engine.put(self, g, *self.alike(g, a, b), k)

    def anew(self, g, a, x, y, sign, k):
        a, x, y = self.alike(g, a, x, y)
        if g.is_zero(y) or not fp.is_fp(y) or (g.is_zero(x) and sign > 0):
            return Engine.anew(self, g, a, x, y, sign, k)
        return fp.add(g, x or g.zero(), y, sign, k, None if g.is_zero(a) else a)

    def times_two(self, g, a, e):
        if g.is_zero(a) or not fp.is_fp(a):
            return Engine.times_two(self, g, a, e)
        if set(e) != {1}:
            return fp.mul(g, a, fp.const(g, [2**x for x in e]))
        return fp.twice(g, a)

    def times_small(self, g, a, b, c, words=False):
        if g.is_zero(b):
            return a
        b = g.narrow_to(b, [x if k else FR(0, 0, fp.NONE) for x, k in zip(b.r, c)])
        k = fp.const(g, c)
        if g.is_zero(a) and not words:
            return fp.mul(g, b, k)
        if not g.is_zero(a) and fp.is_fp(a):
            return fp.fma(g, b, k, a)
        unit = self.unit_of(b)
        mid = [0 if x is ANY else round(Fraction((x.lo + x.hi) * y, 2 * fp.two(u) * 2**48)) * 2**48 for x, y, u in zip(b.r, c, unit)]
        mid = g.choose(("small", len(g.choices) if g.known is None else g.asked()), lambda: mid)
        t = fp.fma(g, b, k, fp.const(g, [(C52 - m) * Fraction(2)**u for m, u in zip(mid, unit)]))
        return Engine.plus(self, g, a, fp.as_int(g, t, [52 + u for u in unit], "pattern"), 1, None)

    def finish(self, g, words, tag):
        """Carried limbs from their words (48 bits or fewer under the top bits of 1.5 2^52, and the carry): raw, or less a constant."""
        L, out, centre = range(self.lanes), [], self.centres(g, tag)
        raw = [fp.as_fp(g, w, [52 + u for u in self.unit[r]]) if not any(self.unit[r]) else
               fp.as_fp(g, w, [52 + u for u in self.unit[r]]) for r, w in enumerate(words)]
        if self.raw:
            less = [g.narrow_to(v, [x if x is ANY else x.sum(FR(b, b, x.grid, None, {1: b * ONE} if g.known is None else None), -1)
                                    for l, x in enumerate(v.r) for b in [self.base(r, l) * fp.two(self.unit[r][l])]]) for r, v in enumerate(raw)]
            g.settle(less, self.weights(), tag)
        if self.natural:
            return self.as_it_falls(g, words, raw, centre, tag)
        for r, v in enumerate(raw):
            if not self.raw:
                u = self.unit[r]
                guess = [(C52 + 2**(self.width[r][l] - 1) - int(centre[l] * 2**self.width[r][l]) - self.skew(r, l)) * Fraction(2)**u[l] for l in L]
                v = fp.add(g, v, fp.unknown(g, [(self.home(tag), ("off", r), l) for l in L], guess, u), -1)
                g.memo["raw", v.id] = words[r]
            wide = lambda x, l: max(0, -(-(x.hi - x.lo) // fp.two(self.unit[r][l])) // 2 + (2**self.width[r][l] * 5 // 8 if tag in g.shared and not self.raw else self.tol) - self.half(r, l))
            more = g.choose((tag, "more", r), lambda: [0 if x is ANY else wide(x, l) for l, x in enumerate(v.r)])
            rs = []
            for l, x in enumerate(v.r):
                y = x if x is ANY else self.limb(g, r, l, centre[l], more[l])
                if x is not ANY:
                    g.need(x, y.lo, y.hi, "wide limb")
                    y = y if self.raw else FR(y.lo, y.hi, y.grid, None, x.e)
                rs.append(y)
            out.append(g.narrow_to(v, rs))
        return out

    natural, lifts = False, None

    def falls(self, r, l):
        """Where the carry into a limb falls in a plain product."""
        if self.lifts is None:
            g = ssa.Graph(self.lanes, self.isa)
            g.lenient, g.centre, g.sums, raw, self.raw = True, {}, {}, self.raw, False
            a, b = ([g.input(self.input_range(g, (), r)) for r in range(self.nreg)] for _ in "ab")
            value = lambda x: (x.lo + x.hi) // 2 + int(sum(k * (g.unknowns[s][1] or 0) for s, k in x.k.items()))
            self.lifts = [[value(x) for x in y.r] for y in self.carry(g, self.product(g, [(a, b, None, None)], [], "p"), "c", True)]
            self.raw = raw
        return self.lifts[r][l]

    def as_it_falls(self, g, words, raw, centre, tag):
        """No constant is free: what is taken off is the nearest that stands for the right residue, and each limb has a centre of its own."""
        def near():
            out = [[0] * self.lanes for _ in raw]
            for place, plain in zip(self.weights(), Engine.weights(self)):
                if all(raw[r].r[l] is not ANY for r, l, _ in place):
                    fixed = lambda s: 1 if s == 1 else g.unknowns[s][1] if g.unknowns[s][1] is not None else 0
                    total = sum(w * c * fixed(s) for r, l, w in place for s, c in raw[r].r[l].e.items()) * pow(ONE, -1, self.p)
                    want = [(raw[r].r[l].lo + raw[r].r[l].hi + 2 * int(sum(c * fixed(s) for s, c in raw[r].r[l].k.items()))) // (2 * fp.two(self.unit[r][l])) -
                            int(centre[l] * 2**self.width[r][l]) for r, l, _ in place]
                    _, d = solve.nearest([w for _, _, w in plain], (total - sum(x * w for x, (_, _, w) in zip(want, plain))) % self.p, [2.0**self.width[r][l] for r, l, _ in place], self.p)
                    for (r, l, _), x, y in zip(place, want, d):
                        out[r][l] = x + y
                else:
                    for r, l, _ in place:
                        out[r][l] = C52
            return out
        off, out = g.choose((tag, "off"), near), []
        for r, v in enumerate(raw):
            v = fp.add(g, v, fp.const(g, [x * Fraction(2)**u for x, u in zip(off[r], self.unit[r])]), -1)
            g.memo["raw", v.id] = words[r]
            if g.known is None:                     # what is still open in the range are the multiples of 2^64, which are known
                v = g.narrow_to(v, [x if x is ANY else FR(x.lo + t, x.hi + t + 1, x.grid, {s: c for s, c in x.k.items() if g.unknowns[s][1] is None}, x.e)
                                    for x in v.r for t in [x is ANY or int(sum(c * g.unknowns[s][1] for s, c in x.k.items() if g.unknowns[s][1] is not None))]])
            out.append(v)
        return out

    def home(self, tag): return tag

    # ---- bands of offset limbs
    def bands(self, ops, sc):
        """Centres of the values and levels of the biases, so that the products of limbs of each slot lie in one binade."""
        name, prods = {}, {}
        for r, side, j, f, role in ops:
            prods.setdefault((r, j), []).append((tuple((name.setdefault(u, len(name)), c) for u, c in f), (r, side, j) in sc["biased"]))
        group = {r: r for r, _ in prods}
        for q, r in sorted(sc["joined"].items(), reverse=True):
            group[q] = group[r]
        keys = sorted(prods)
        sig = tuple((tuple(prods[k]), keys.index(min(x for x in keys if x[1] == k[1] and group[x[0]] == group[k[0]])),
                     not self.ksq and all(len(prods[x]) == 1 for x in keys if group[x[0]] == group[k[0]])) for k in keys)
        if sig not in self.placed:
            self.placed[sig] = self.place(sig, [self.last.get(u, 5.0) for u in name])
        bad, k, beta, _ = self.placed[sig]
        self.last.update(zip(name, k))
        sc["bands"] = sig, list(name), keys
        size = {}
        for key, (pair, *_), b in zip(keys, sig, beta):
            for side in (0, 1):
                f, _ = pair[side % len(pair)]
                size[key[0], side, key[1]] = sum(c * k[u] + abs(c) * self.hw for u, c in f) + b[side % len(pair)]
        return size, bad / 2

    def place(self, sig, k, room=1.004, tries=3, frac=None, fix=None):
        """(how far the bands are missed, centres, biases, binades). frac: where the limbs of each value can be centred, modulo 1."""
        if len(k) > 96 or len(sig) > 96 or any(len(f) > 10 for pair, *_ in sig for f, _ in pair):
            return 9, k, [(0, 0)] * len(sig), None
        x = Bands(len(k), len(sig), self.nreg if frac else 1, 0 if frac else 0.2 * self.natural, room)
        x.hw[:len(k)] = [f[1] if f else self.hw for f in frac or [None] * len(k)]
        for u, f in enumerate(frac or ()):
            x.has[u] = f is not None
            x.frac[u][:self.nreg] = f[0] if f else [0] * self.nreg
        for n, (pair, first, alone) in enumerate(sig):
            p = x.p[n]
            p.square, p.alone, p.first, p.fix = len(pair) == 1, alone, first, fix[n] if fix else 0
            for y, (f, b) in zip(p.f, pair):
                y.n, y.bias = len(f), b
                y.u[:len(f)], y.c[:len(f)] = zip(*f)
        k, beta, chosen = (C.c_double * len(k))(*k), (C.c_int * (2 * len(sig)))(), (C.c_int * len(sig))()
        bad = PLACE(C.byref(x), k, tries, room > 1.004, beta, chosen)
        return max(bad, 0), list(k), list(zip(beta[::2], beta[1::2])), list(chosen)

    def refine(self, sc, frac=None, turn=0):
        """Centres and levels by name. frac: {value: centres of its limbs modulo 1}, as they fell in a graph with the binades found before."""
        sig, names, keys = sc["bands"]
        k, fix = sc.get("placed") or (self.placed[sig][1], None)
        frac = frac and [frac.get(u) for u in names]
        for room, tries, keep in ((1.012, 60, fix), (1.0045, 200, fix), (1.012, 60 + turn, None)):
            bad, new, beta, chosen = self.place(sig, list(k), room, tries, frac, keep if frac else None)
            if not bad:
                break
        sc["placed"] = new, chosen
        out = dict(zip(names, new))
        for (r, j), b in zip(keys, beta):
            out["bias", r, 0, j], out["bias", r, 1, j] = b
        return out
