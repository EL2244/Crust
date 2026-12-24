"""Single-assignment graphs of vector instructions on 64-bit lanes, with a range for every lane.

A range is that of the true integer which a lane stands for; the lane holds it modulo 2^64 (modulo 2^52 where m52 is set).
Constants that are still to be chosen (starts of accumulators, raises) are *unknowns*: a range then also has a linear part in them,
and every condition on a range becomes a linear inequality (Graph.need). With the unknowns fixed the same conditions are assertions."""
from fractions import Fraction

M64, M52 = 2**64 - 1, 2**52 - 1


class Refused(Exception):
    """A range leaves what an instruction can take."""


def comb(x, y, c):
    """x + c y for sparse vectors"""
    if not y:
        return x
    x = dict(x)
    for s, v in y.items():
        v = x.get(s, 0) + c * v
        if v:
            x[s] = v
        else:
            x.pop(s, None)
    return x


ONE = 2**896                                        # the unit of exact coefficients


class Rng:
    """From lo to hi, plus the sum of k[s] times unknown s. e: exactly, over ONE, what constants have added to the value since the element was
    last settled (key 1: known constants); a shift to the right takes all of it along, and the low bits none."""
    __slots__ = ("lo", "hi", "k", "e")

    def __init__(self, lo, hi, k=None, e=None):
        self.lo, self.hi, self.k, self.e = lo, hi, k or {}, e or {}

    def times(self, c):
        k, e = comb({}, self.k, c), comb({}, self.e, c)
        return Rng(self.lo * c, self.hi * c, k, e) if c >= 0 else Rng(self.hi * c, self.lo * c, k, e)

    def plus(self, o, c=1):
        k, e = comb(self.k, o.k, c), comb(self.e, o.e, c)
        return Rng(self.lo + c * o.lo, self.hi + c * o.hi, k, e) if c >= 0 else Rng(self.lo + c * o.hi, self.hi + c * o.lo, k, e)

    def down(self, n):
        e = {s: v >> n for s, v in self.e.items()}
        assert all(v % 2**n == 0 for v in self.e.values())
        if not self.k:
            return Rng(self.lo >> n, self.hi >> n, None, e)
        k, lo, hi = {}, (self.lo >> n) - 1, (self.hi >> n) + 1
        for s, v in self.k.items():
            v = v / 2**n
            if abs(v) < 2.0**-62:                  # unknowns stay below 2^68 in size
                far = int(abs(v) * 2.0**68) + 1
                lo, hi = lo - far, hi + far
            else:
                k[s] = v
        return Rng(lo, hi, k, e)

    def inside(self, o): return two(self).inside(o) if isinstance(o, Two) else o.lo <= self.lo and self.hi <= o.hi

    def fixed(self, known):
        v = int(sum(Fraction(c) * known.get(s, 0) for s, c in self.k.items()))
        return Rng(self.lo + v, self.hi + v + bool(self.k))

    def join(self, o):
        if isinstance(o, Two):
            return o.join(self)
        return Rng(min(self.lo, o.lo), max(self.hi, o.hi), self.k, self.e)

    def bare(self): return Rng(self.lo, self.hi, self.k)

    def holds(self, w, m52=False):
        m = 2**52 if m52 else 2**64
        return self.hi - self.lo >= m or (w - self.lo) % m <= self.hi - self.lo

    def __repr__(self):
        f = lambda x: ("-" if x < 0 else "") + hex(abs(x))
        return f"[{f(self.lo)},{f(self.hi)}]" + (f"+{len(self.k)}k" if self.k else "")


class Two:
    """A lane that holds two signed numbers of 32 bits, each modulo 2^32: a in the low half, b in the high half (None: anything)."""
    __slots__ = ("a", "b")
    k = e = {}

    def __init__(self, a, b): self.a, self.b = a, b
    lo = property(lambda s: min(x.lo for x in (s.a, s.b) if x is not None))
    hi = property(lambda s: max(x.hi for x in (s.a, s.b) if x is not None))
    def both(self, f, o=None): return Two(*(None if x is None or y is None else f(x, y) for x, y in zip((self.a, self.b), (o.a, o.b) if o else (0, 0))))
    def times(self, c): return self.both(lambda x, _: x.times(c))
    def plus(self, o, c=1): return self.both(lambda x, y: x.plus(y, c), two(o))
    def join(self, o): return self.both(Rng.join, two(o))
    def fixed(self, known): return self
    def inside(self, o): return all(y is None or (x is not None and x.inside(y)) for x, y in zip((two(self).a, two(self).b), (two(o).a, two(o).b)))
    def holds(self, w, m52=False): return all(q is None or (x - q.lo) % 2**32 <= q.hi - q.lo for x, q in ((w % 2**32, self.a), (w >> 32, self.b)))
    def __repr__(self): return f"({self.a}|{self.b})"


def two(x):
    assert isinstance(x, Two) or x.lo == x.hi == 0
    return x if isinstance(x, Two) else Two(x, x)


ANY = None                                          # a lane that holds anything; nothing that matters may depend on it


class Val:
    __slots__ = ("id", "r", "m52", "op", "const", "home")

    def __init__(self, id, r, m52=False):
        self.id, self.r, self.m52, self.op, self.const, self.home = id, r, m52, None, None, None


class Op:
    __slots__ = ("name", "dst", "src", "imm", "mask", "note")

    def __init__(self, name, dst, src, imm=None, mask=None):
        self.name, self.dst, self.src, self.imm, self.mask, self.note = name, dst, src, imm, mask, None


class Graph:
    """lanes: 2, 4 or 8. isa: "evex" (AVX-512VL with IFMA, VBMI, VBMI2), "avx512f" or "avx2". known: values of the unknowns, or None."""

    hold = False                                    # factors are held to the bounds promised for them
    gprs = frozenset()                              # general registers that instructions of the graph name
    helped = frozenset()                            # tags of carries whose sums need constants of their own
    reach = 2000                                    # free constants stay below this many times 2^52
    idle = frozenset()                              # tags of products that are not carried as they stand
    fresh = True                                    # no ranges of an earlier turn are known yet
    in_turn = False                                 # how solve.py meets the equations
    shared = ()                                     # tags of carries whose sums have no constants of their own
    lenient = False                                 # for counting only: ranges are not held to

    def __init__(self, lanes, isa="evex", known=None):
        self.lanes, self.isa, self.known = lanes, isa, known
        self.rooms = {}                             # by the tag of a carry: (Engine.room, Engine.carry_room) where it differs
        self.choices, self.outer, self.answered = {}, set(), set()
        self.ops, self.n, self.equations, self.needs, self.unknowns = [], 0, [], [], {}
        self.carried, self.inputs, self.memo, self.words, self.in_memory = [], [], {}, 0, set()

    # ---- values
    def new(self, name, r, src, imm=None, mask=None, m52=False):
        v = Val(self.n, r, m52)
        self.n += 1
        v.op = Op(name, v, tuple(src), imm, mask)
        self.ops.append(v.op)
        return v

    def made(self, key, name, r, src, **more): return self.once(key, r, lambda: self.new(name, r, src, **more))

    def need(self, r, lo, hi, why):
        """lo <= r <= hi"""
        if r is ANY:
            raise Refused("a lane that holds anything is read: " + why)
        if r.k:
            self.needs.append((r, lo, hi, why))
        elif (r.lo < lo or r.hi > hi) and not self.lenient:
            raise Refused(f"{why}: {r} leaves [{hex(lo)}, {hex(hi)}]")

    same = False                                    # all lanes do the same work and share their constants

    def name(self, s): return s[:-1] + (0,) if self.same else s

    def word(self, w): return Rng(w, w, None, {1: w * ONE} if w and self.known is None else None)

    def settle(self, regs, weights, why):
        """regs hold elements, and weights[s] lists (register, lane, weight) for slot s: what constants have added to each is to vanish modulo p."""
        if self.known is not None:
            return regs
        for place in weights:
            eq = {}
            for r, l, w in place:
                if regs[r].r[l] is not ANY:
                    eq = comb(eq, regs[r].r[l].e, w)
            if eq:
                self.equations.append((eq, why))
        return [self.narrow_to(v, [x if x is ANY or not x.e else x.bare() for x in v.r]) for v in regs]

    def const(self, words):
        words = tuple(words) * (self.lanes // len(words))
        key = ("c",) + tuple(w % 2**64 for w in words)
        if key not in self.memo:
            v = self.new("const", [self.word(w) for w in words], ())
            v.const = key[1:]
            self.memo[key] = v
        v = self.memo[key]
        if any(r.lo != w for r, w in zip(v.r, words)):   # the same bits read as another integer
            u = Val(v.id, [self.word(w) for w in words])
            u.op, u.const = v.op, v.const
            return u
        return v

    def unknown(self, names, step=1, lo=None, hi=None, outer=False):
        """A constant vector to be chosen; names: one key a lane (None: 0). Each is a multiple of step between lo and hi (lists: by lane).
        Without lo and hi it is free, and its low bits serve to make the sum of all constants vanish modulo p (solve.py)."""
        names = [s and self.name(s) for s in names]
        for l, s in enumerate(names):
            if s is not None:
                self.unknowns[s] = tuple(x[l] if isinstance(x, list) else x for x in (step, lo, hi))
                if outer:                           # a raise, which other elements see
                    self.outer.add(s)
        if self.known is not None:
            return self.const([0 if s is None else self.known.get(s, 0) for s in names])
        v = self.new("const", [Rng(0, 0) if s is None else Rng(0, 0, {s: 1.0}, {s: ONE}) for s in names], ())
        v.const = tuple(names)
        return v

    def linear(self, forms, bounds):
        """A constant vector of sums of whole unknowns, forms: one {name: factor} a lane, which together stand for 0; bounds: (lo, hi) of each name."""
        forms = [{self.name(s): c for s, c in f.items()} for f in forms]
        for f in forms:
            for s in f:
                self.unknowns[s] = (1,) + tuple(bounds)
                self.outer.add(s)
        if self.known is not None:
            return self.const([sum(c * self.known.get(s, 0) for s, c in f.items()) for f in forms])
        v = self.new("const", [Rng(0, 0, {s: float(c) for s, c in f.items()}) for f in forms], ())
        v.const = tuple(("form", id(f)) for f in forms)
        return v

    def join_constants(self, a, b):
        """One constant vector from two that are 0 in each other's lanes."""
        if self.known is not None:
            return self.const([x.lo + y.lo for x, y in zip(a.r, b.r)])
        v = self.new("const", [x.plus(y) for x, y in zip(a.r, b.r)], ())
        v.const = tuple(x or y for x, y in zip(a.const, b.const))
        return v

    def choose(self, key, make):
        """A decision that rests on ranges: made while the unknowns are open, and kept when they are fixed."""
        if self.known is not None and ("choice", key) in self.known:
            self.answered.add(key)
            return self.known["choice", key]
        self.choices["choice", key] = make()
        return self.choices["choice", key]

    def asked(self):
        """How many decisions have been taken so far, as a key for the next."""
        return len(self.answered)

    def zero(self): return self.const([0])
    def is_zero(self, v): return v is None or (v.op.name == "const" and not any(v.const))

    def state(self, r, name=None):
        """A value that the last turn of the loop left."""
        v = self.new("state", list(r), (), imm=len(self.carried))
        self.carried.append([v, None, name])
        return v

    def close(self, v, out):
        self.carried[v.op.imm][1] = out

    def input(self, r, name=None):
        """A vector in memory that the loop only reads."""
        v = self.new("input", list(r), (), imm=len(self.inputs))
        self.inputs.append((v, name))
        v.home = ("in", v.op.imm)
        return v

    # ---- lane by lane
    def each(self, f, srcs, mask, old):
        out = []
        for l in range(self.lanes):
            if mask is not None and not mask >> l & 1:
                out.append(Rng(0, 0) if old is None else old.r[l])
            else:
                rs = [s.r[l] for s in srcs]
                out.append(ANY if any(r is ANY for r in rs) else f(l, *rs))
        return out

    def full(self, mask): return None if mask is None or mask == 2**self.lanes - 1 else mask

    @staticmethod
    def halves(*vs): return any(isinstance(x, Two) for v in vs for x in v.r)

    def binary(self, name, f, a, b, mask, old):
        mask = self.full(mask)
        if self.halves(a, b):
            name, plain = name + "d", f
            f = lambda l, x, y: plain(l, two(x), y)
        key = (name, a.id, b.id, mask, old.id if old is not None and mask is not None else None)
        r = self.each(f, (a, b), mask, old)
        src = (a, b) if mask is None or old is None else (a, b, old)
        if key in self.memo:
            v = self.memo[key]
            u = Val(v.id, r, v.m52)
            u.op = v.op
            return u
        v = self.memo[key] = self.new(name, r, src, mask=mask, m52=any(s.m52 for s in src))
        return v

    def add(self, a, b, mask=None, old=None):
        if mask is None and a.id > b.id and a.op.name not in ("bcast",):
            a, b = b, a
        return self.binary("add", lambda l, x, y: x.plus(y), a, b, mask, old)

    def sub(self, a, b, mask=None, old=None): return self.binary("sub", lambda l, x, y: x.plus(y, -1), a, b, mask, old)

    def once(self, key, r, make):
        """An instruction is made once; the ranges are those of the sources as the caller holds them."""
        if key not in self.memo:
            self.memo[key] = make()
            return self.memo[key]
        return self.narrow_to(self.memo[key], r)

    def twice(self, a):
        r = self.each(lambda l, x: x.times(2), (a,), None, None)
        return self.once(("twice", a.id), r, lambda: self.new("addd" if self.halves(a) else "add", r, (a, a), m52=a.m52))

    def counts(self, n): return [n] * self.lanes if isinstance(n, int) else list(n) * (self.lanes // len(n))

    def shift(self, name, a, n, f, mask=None, old=None):
        c = self.counts(n)
        if self.halves(a):
            assert name == "sll"
            name = "slld"
        key = (name, a.id, tuple(c), mask, old and old.id)
        r = self.each(lambda l, x: f(x, c[l]), (a,), mask, old)
        tail = (old,) if mask is not None and old is not None else ()
        if len(set(c)) == 1:
            return self.once(key, r, lambda: self.new(name, r, (a,) + tail, imm=c[0], mask=mask, m52=a.m52))
        return self.once(key, r, lambda: self.new(name + "v", r, (a, self.const([x | x << 32 for x in c] if name == "slld" else c)) + tail, mask=mask, m52=a.m52))

    def sll(self, a, n, mask=None, old=None):
        if mask is None and not any(self.counts(n)):
            return a
        return self.shift("sll", a, n, lambda x, c: x.times(2**c) if c < 64 else Rng(0, 0), mask, old)

    def srl(self, a, n, why="srl"):
        assert not a.m52
        def f(x, c):
            if c >= 64:
                return Rng(0, 0)
            self.need(x, 0, M64, why)
            return x.down(c)
        return self.shift("srl", a, n, f)

    def sra(self, a, n, why="sra"):
        assert not a.m52
        def f(x, c):
            self.need(x, -2**63, 2**63 - 1, why)
            return x.down(c)
        return self.shift("sra", a, n, f)

    def shrd(self, a, top, n, why="shrd"):
        """a >> n with the low n bits of the constant top above it (vpshrdq, vpshrdvq)."""
        assert not a.m52
        c = self.counts(n)
        def f(l, x, t):
            self.need(x, 0, M64, why)
            self.need(t, 0, 2**c[l] - 1, why + " top")
            return x.down(c[l]).plus(t.times(2**(64 - c[l])))
        r = self.each(f, (a, top), None, None)
        if len(set(c)) == 1:
            return self.new("shrd", r, (a, top), imm=c[0])
        return self.new("shrdv", r, (a, top, self.const(c)))

    def low(self, a, n, above=None):
        """a modulo 2^n, lane by lane; with above (a constant, multiples of 2^n) set over it."""
        c = self.counts(n)
        assert not a.m52 or max(c) <= 52
        m = self.const([2**x - 1 for x in c])
        def cut(x, n): return Rng(0, 2**n - 1)
        if above is None:
            return self.new("and", self.each(lambda l, x: cut(x, c[l]), (a,), None, None), (a, m))
        return self.new("andor", self.each(lambda l, x, t: cut(x, c[l]).plus(t), (a, above), None, None), (a, m, above))

    def keep(self, a, mask):
        """The lanes of mask, 0 in the others (an and with a constant)."""
        m = self.const([M64 if mask >> l & 1 else 0 for l in range(self.lanes)])
        return self.new("and", [a.r[l] if mask >> l & 1 else Rng(0, 0) for l in range(self.lanes)], (a, m), m52=a.m52)

    def factor(self, x, cap, why):
        """The range of a multiplier's operand; cap: what the plan promises while unknowns are open."""
        if x.k or self.lenient:
            self.need(x, 0, min(cap, M52) if self.hold else M52, why)
            return 0, min(cap, M52)
        self.need(x, 0, M52, why)
        return x.lo, x.hi

    def mad(self, half, acc, a, b, caps=(M52, M52), why="factor", mask=None):
        """acc + the low or high 52 bits of a b, in the lanes of mask"""
        ca, cb = (c if isinstance(c, (list, tuple)) else [c] * self.lanes for c in caps)
        def f(l, s, x, y):
            (xl, xh), (yl, yh) = self.factor(x, ca[l], why), self.factor(y, cb[l], why)
            if half == "hi":
                return s.plus(Rng(xl * yl >> 52, xh * yh >> 52))
            return s.plus(Rng(xl * yl, xh * yh) if xh * yh <= M52 else Rng(0, M52))
        r = []
        for l in range(self.lanes):
            s, x, y = acc.r[l], a.r[l], b.r[l]
            if (mask is not None and not mask >> l & 1) or (x is not ANY and not x.k and x.lo == x.hi == 0) or (y is not ANY and not y.k and y.lo == y.hi == 0):
                r.append(s)
            else:
                r.append(ANY if s is ANY or x is ANY or y is ANY else f(l, s, x, y))
        return self.new("mad" + half, r, (acc, a, b), mask=mask, m52=acc.m52)

    def scaled(self, acc, a, c, cap=M52):
        """acc + c a for small constants c, one a lane, by the multiplier; a negative c leaves a value that is right modulo 2^52 only."""
        c = self.counts(c)
        def f(l, s, x):
            if c[l] == 0:
                return s
            self.need(x, 0, M52 if c[l] < 0 else M52 // c[l], "scaled")
            return s.plus(x, c[l])
        r = [acc.r[l] if c[l] == 0 else ANY if acc.r[l] is ANY or a.r[l] is ANY else f(l, acc.r[l], a.r[l]) for l in range(self.lanes)]
        k = self.const([x % 2**52 for x in c])
        src = (acc, k, a) if a.op.name == "bcast" else (acc, a, k)
        return self.new("madlo", r, src, m52=acc.m52 or min(c) < 0)

    def times_low(self, acc, a, e):
        """acc + (a 2^e modulo 2^52), for any a: only its low 52 - e bits count."""
        r = self.each(lambda l, s, x: s.plus(Rng(0, 2**52 - 2**e)), (acc, a), None, None)
        return self.new("madlo", r, (acc, a, self.const([2**e])), m52=acc.m52)

    def bytes2(self, low, high, n, m):
        """n bytes of low, then m bytes of high above them, zero on top (vpshufb under a mask)."""
        assert not (low.m52 or high.m52)
        r = self.each(lambda l, x, y: Rng(0, 2**(8 * (n + m)) - 1), (low, high), None, None)
        idx = [sum((8 * (l % 2) + b - n if n <= b < n + m else 0x80) << 8 * b for b in range(8)) for l in range(self.lanes)]
        return self.new("shufbm", r, (low, high, self.const(idx)), imm=(n, m), mask=("bytes", 0xff & ~(2**n - 1)))

    # ---- products of signed numbers of 32 bits
    def const2(self, lo, hi):
        lo, hi = self.counts(lo), self.counts(hi)
        return self.narrow_to(self.const([x % 2**32 | y % 2**32 << 32 for x, y in zip(lo, hi)]), [Two(Rng(x, x), Rng(y, y)) for x, y in zip(lo, hi)])

    def muld(self, a, b, signed=True, why="factor"):
        """The product of the low halves (vpmuldq; vpmuludq where both are unsigned)."""
        lo, hi = (-2**31, 2**31 - 1) if signed else (0, 2**32 - 1)
        def f(l, x, y):
            x, y = (q.a if isinstance(q, Two) else q for q in (x, y))
            if x is ANY or y is ANY:
                return ANY
            self.need(x, lo, hi, why), self.need(y, lo, hi, why)
            if x.k or y.k:
                return Rng(-2**62 * signed, 2**62 if signed else 2**64)
            if a.id == b.id:
                return Rng(0 if x.lo <= 0 <= x.hi else min(x.lo**2, x.hi**2), max(x.lo**2, x.hi**2))
            c = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi]
            return Rng(min(c), max(c))
        key = ("muld", signed) + tuple(sorted((a.id, b.id)))
        r = self.each(f, (a, b), None, None)
        return self.once(key, r, lambda: self.new("muldq" if signed else "muludq", r, (a, b)))

    def upper(self, a, how="dup"):
        """The high halves in the low halves: vmovshdup from memory ("dup") or from the register ("shuffle"), a shift, or a load four bytes on ("load")."""
        both = how in ("dup", "shuffle") or ("upper", a.id, True) in self.memo
        key, r = ("upper", a.id, both), [x if x is ANY else Two(two(x).b, two(x).b if both else None) for x in a.r]
        if how in ("shuffle", "shift"):
            return self.made(key, "hdupr" if how == "shuffle" else "srl", r, (a,), imm=32)
        return self.made(key, "hdup" if how == "dup" else "load4", r, (self.stored(a),))

    def lower(self, a, how="dup"):
        """The low halves in both halves (vmovsldup), from memory or from the register."""
        r = [x if x is ANY else Two(two(x).a, two(x).a) for x in a.r]
        return self.made(("lower", a.id), "ldup", r, (self.stored(a),)) if how == "dup" else self.made(("lower", a.id), "ldupr", r, (a,))

    def pack(self, lo, hi, how="sll"):
        """The low halves of lo and hi side by side."""
        half = lambda x: x if x is ANY else x.a if isinstance(x, Two) else x if x.hi - x.lo < 2**32 and not x.k else Rng(0, 2**32 - 1)
        r = [x if x is ANY else Two(Rng(0, 0) if how == "sll" else half(x), half(x)) for x in hi.r]
        up = self.new("ldup", r, (self.stored(hi),)) if how == "mem" else self.new("sll" if how == "sll" else "ldupr", r, (hi,), imm=32)
        return self.new("blendd", [ANY if x is ANY or y is ANY else Two(half(x), y.b) for x, y in zip(lo.r, up.r)], (lo, up))

    def srad(self, a, n, m):
        """The halves shifted to the right by n and m, with their signs."""
        def f(l, x):
            for q in (x.a, x.b):
                self.need(q, -2**31, 2**31 - 1, "halves")
            return Two(x.a.down(n), x.b.down(m))
        r = self.each(f, (a,), None, None)
        return self.new("srad", r, (a,), imm=n) if n == m else self.new("sradv", r, (a, self.const([n | m << 32])))

    def low2(self, a, n, m):
        """The halves modulo 2^n and 2^m (32: as they are)."""
        cut = lambda x, n: x if n == 32 else Rng(0, 2**n - 1)
        return self.new("and", [x if x is ANY else Two(cut(x.a, n), cut(x.b, m)) for x in a.r], (a, self.const([2**n - 1 | 2**m - 1 << 32])))

    # ---- across lanes
    def perm(self, a, idx, mask=None, old=None):
        """Lane l takes lane idx[l] of a (None: anything)."""
        mask = self.full(mask)
        idx = [i if mask is None or mask >> l & 1 else None for l, i in enumerate(idx)]
        if mask is None and all(i is None or i == l for l, i in enumerate(idx)):
            return a
        key = ("perm", a.id, tuple(idx), mask, old and old.id)
        r = [(ANY if i is None else a.r[i]) if mask is None or mask >> l & 1 else Rng(0, 0) if old is None else old.r[l] for l, i in enumerate(idx)]
        src = (a,) if mask is None or old is None else (a, old)
        return self.once(key, r, lambda: self.new("perm", r, src, imm=tuple(idx), mask=mask, m52=any(s.m52 for s in src)))

    def perm2(self, a, b, idx, zero=None):
        """Lanes 0 .. n-1 are a's, n .. 2n-1 b's; zero: a mask of the lanes that are kept, the others become 0."""
        n = self.lanes
        if zero is None and all(i is None or i < n for i in idx):
            return self.perm(a, idx)
        if zero is None and all(i is None or i >= n for i in idx):
            return self.perm(b, [i and i - n for i in idx])
        key = ("perm2", a.id, b.id, tuple(idx), zero)
        r = [Rng(0, 0) if zero is not None and not zero >> l & 1 else ANY if i is None else (a.r + b.r)[i] for l, i in enumerate(idx)]
        return self.once(key, r, lambda: self.new("perm2", r, (a, b), imm=tuple(idx), mask=zero, m52=a.m52 or b.m52))

    def blend(self, old, a, mask):
        """a in the lanes of mask, old in the others."""
        mask = self.full(mask)
        if mask is None:
            return a
        key = ("blend", old.id, a.id, mask)
        r = [a.r[l] if mask >> l & 1 else old.r[l] for l in range(self.lanes)]
        return self.once(key, r, lambda: self.new("blend", r, (a, old), mask=mask, m52=a.m52 or old.m52))

    def stored(self, a):
        """a in memory, for loads of its parts."""
        if a.op.name == "state":                   # the turn before stores it (emit.py)
            self.in_memory.add(a.op.imm)
            return a
        if a.home is None:
            key = ("store", a.id)
            if key not in self.memo:
                self.memo[key] = self.new("store", a.r, (a,), imm=self.words, m52=a.m52)
                self.memo[key].home = ("tmp", self.words)
                self.words += 1
            return self.memo[key]
        return a

    def tape(self, parts):
        """Registers stored one after the other: parts (value, word at which it starts, words); a later one overwrites an earlier one."""
        key = ("tape",) + tuple((v.id, at, n) for v, at, n in parts)
        if key not in self.memo:
            size, last = -(-max(at + self.lanes for _, at, _ in parts) // self.lanes), None
            for v, at, n in parts:
                last = self.new("part", [ANY] * self.lanes, (v,) + ((last,) if last else ()), imm=(self.words, size, at, n))
            self.words += size
            self.memo[key] = last
        words = {at + l: v.r[l] for v, at, n in parts for l in range(n)}
        return self.memo[key], words, {at: v for v, at, n in parts if n == self.lanes}

    def window(self, tape, at):
        """The words of a tape from at on, by a load across what was stored; a part that was stored whole is taken as it stands."""
        last, words, whole = tape
        if at in whole:
            return whole[at]
        return self.made(("window", last.id, at), "window", [words.get(at + l, ANY) for l in range(self.lanes)], (last,), imm=at)

    def bcast(self, a, lane, group=1):
        """The group of lanes from lane on, in every group of lanes: a load from memory."""
        key = ("bcast", a.id, lane, group)
        r = [a.r[lane + l % group] for l in range(self.lanes)]
        return self.once(key, r, lambda: self.new("bcast", r, (self.stored(a),), imm=(lane, group), m52=a.m52))

    def dup(self, a):
        """The even lanes, each twice: a load from memory (vmovddup)."""
        key = ("dup", a.id)
        r = [a.r[l & ~1] for l in range(self.lanes)]
        return self.once(key, r, lambda: self.new("dup", r, (self.stored(a),), m52=a.m52))

    def narrow_to(self, a, r):
        """The same register under ranges that an argument outside the graph gives (the caller says which)."""
        v = Val(a.id, r, a.m52)
        v.op, v.const, v.home = a.op, a.const, a.home
        return v

    # ---- sums
    def total(self, terms, chain=99):
        """The sum of terms: values, ("-", value), or (half, a, b, caps) for a multiply-add; at most chain multiply-adds wait for one another."""
        plus = [t for t in terms if isinstance(t, Val)]
        minus = [t[1] for t in terms if not isinstance(t, Val) and t[0] == "-"]
        mads = [t for t in terms if not isinstance(t, Val) and t[0] != "-"]
        parts = []
        if mads:
            n = max(-(-len(mads) // chain), 1)
            for i in range(n):
                acc = plus.pop(0) if plus else self.zero()
                for t in mads[i * len(mads) // n:(i + 1) * len(mads) // n]:
                    acc = self.mad(t[0], acc, *t[1:])
                parts.append(acc)
        parts += plus
        if not parts:
            parts = [self.zero()]
        while len(parts) > 1:
            parts = [self.add(*parts[i:i + 2]) if i + 1 < len(parts) else parts[i] for i in range(0, len(parts), 2)]
        acc = parts[0]
        for m in minus:
            acc = self.sub(acc, m)
        return acc

    def hoist(self, fixed):
        """What is made of the inputs in fixed (constants of the curve) alone is made before the loop: it becomes an input. before: the steps that make it."""
        still, live = set(fixed), self.live()
        for op in live:
            if op.src and all(s.id in still or s.op.name == "const" for s in op.src) and any(s.id in still for s in op.src):
                still.add(op.dst.id)
        self.before = [Op(op.name, op.dst, op.src, op.imm, op.mask) for op in self.ops if op.dst.id in still or op.name == "const"]
        for op in live:
            for s in op.src if op.dst.id not in still or op.name in ("bcast", "dup") else ():
                if s.id in still and s.op.name not in ("input", "bcast", "dup"):
                    s.op.name, s.op.src, s.op.imm, s.op.mask = "input", (), len(self.inputs), None
                    self.inputs.append((s.op.dst, ("made", s.id)))
                if s.id in still and s.op.name == "input":
                    s.home = s.op.dst.home = ("in", s.op.imm)

    # ---- what is left after the unused is dropped
    def live(self):
        seen, todo = set(), [out for _, out, _ in self.carried if out is not None]
        carried = {v.id: out for v, out, _ in self.carried}
        while todo:
            v = todo.pop()
            if v.id not in seen:
                seen.add(v.id)
                todo.extend(v.op.src)
        return [op for op in self.ops if op.dst.id in seen]


def run(g, state, inputs, turns=1, ops=None, every=False):
    """The graph on numbers: state and inputs are lists of vectors (lists of words). Lanes are checked against their ranges."""
    ops = ops or g.live()
    n = g.lanes
    s64 = lambda x: x - 2**64 if x >> 63 else x
    s32 = lambda x: (x + 2**31) % 2**32 - 2**31
    for _ in range(turns):
        val = {}
        for op in ops:
            a = [val[s.id] for s in op.src]
            name, imm = op.name, op.imm
            if name == "const": r = list(op.dst.const)
            elif name == "state": r = state[imm]
            elif name == "input": r = inputs[imm]
            elif name == "store": r = a[0]
            elif name == "add": r = [x + y & M64 for x, y in zip(a[0], a[1])]
            elif name == "sub": r = [x - y & M64 for x, y in zip(a[0], a[1])]
            elif name == "addd": r = [(x + y) % 2**32 | ((x >> 32) + (y >> 32)) % 2**32 << 32 for x, y in zip(a[0], a[1])]
            elif name == "subd": r = [(x - y) % 2**32 | ((x >> 32) - (y >> 32)) % 2**32 << 32 for x, y in zip(a[0], a[1])]
            elif name == "slld": r = [(x << imm) % 2**32 | (x >> 32 << imm) % 2**32 << 32 for x in a[0]]
            elif name == "slldv": r = [(x << c % 2**32) % 2**32 | (x >> 32 << (c >> 32)) % 2**32 << 32 for x, c in zip(a[0], a[1])]
            elif name == "srad": r = [(s32(x) >> imm) % 2**32 | (s32(x >> 32) >> imm) % 2**32 << 32 for x in a[0]]
            elif name == "sradv": r = [(s32(x) >> c % 2**32) % 2**32 | (s32(x >> 32) >> (c >> 32)) % 2**32 << 32 for x, c in zip(a[0], a[1])]
            elif name == "part": r = {**(a[1] if len(a) > 1 else {}), **{imm[2] + l: a[0][l] for l in range(imm[3])}}
            elif name == "window": r = [a[0].get(imm + l, 0) for l in range(n)]
            elif name == "muldq": r = [s32(x) * s32(y) & M64 for x, y in zip(a[0], a[1])]
            elif name == "muludq": r = [(x % 2**32) * (y % 2**32) for x, y in zip(a[0], a[1])]
            elif name in ("hdup", "hdupr", "load4"): r = [x >> 32 | x >> 32 << 32 for x in a[0]]
            elif name in ("ldup", "ldupr"): r = [x % 2**32 | x % 2**32 << 32 for x in a[0]]
            elif name == "blendd": r = [x % 2**32 | y >> 32 << 32 for x, y in zip(a[0], a[1])]
            elif name == "madlo": r = [s + ((x & M52) * (y & M52) & M52) & M64 for s, x, y in zip(*a)]
            elif name == "madhi": r = [s + ((x & M52) * (y & M52) >> 52) & M64 for s, x, y in zip(*a)]
            elif name == "sll": r = [x << imm & M64 for x in a[0]]
            elif name == "srl": r = [x >> imm for x in a[0]]
            elif name == "sra": r = [s64(x) >> imm & M64 for x in a[0]]
            elif name == "sllv": r = [x << c & M64 if c < 64 else 0 for x, c in zip(a[0], a[1])]
            elif name == "srlv": r = [x >> c for x, c in zip(a[0], a[1])]
            elif name == "srav": r = [s64(x) >> c & M64 for x, c in zip(a[0], a[1])]
            elif name == "shrd": r = [(t << 64 | x) >> imm & M64 for x, t in zip(a[0], a[1])]
            elif name == "shrdv": r = [(t << 64 | x) >> c & M64 for x, t, c in zip(*a)]
            elif name == "and": r = [x & y for x, y in zip(a[0], a[1])]
            elif name == "andor": r = [x & y | z for x, y, z in zip(*a)]
            elif name == "shufbm": r = [x % 2**(8 * imm[0]) | y % 2**(8 * imm[1]) << 8 * imm[0] for x, y in zip(a[0], a[1])]
            elif name == "perm": r = [a[0][l if i is None else i] for l, i in enumerate(imm)]
            elif name == "perm2": r = [(a[0] + a[1])[l if i is None else i] for l, i in enumerate(imm)]
            elif name == "blend": r = a[0]
            elif name == "bcast": r = [a[0][imm[0] + l % imm[1]] for l in range(n)]
            elif name == "dup": r = [a[0][l & ~1] for l in range(n)]
            else: r = EXTRA[name](op, a)
            if isinstance(op.mask, int):
                old = a[0] if name[:3] == "mad" else a[-1] if len(a) > ARITY.get(name, 9) else [0] * n
                r = [x if op.mask >> l & 1 else old[l] for l, x in enumerate(r)]
            val[op.dst.id] = r
            if name not in UNCHECKED:
                for x, q in zip(r, op.dst.r):
                    if q is not ANY and not q.holds(x, op.dst.m52):
                        raise Refused(f"{name} v{op.dst.id}: {hex(x)} is outside {q}")
        if every:
            return val
        state = [val[out.id] if out is not None else old for (v, out, _), old in zip(g.carried, state)]
    return state


ARITY = dict(add=2, sub=2, addd=2, subd=2, slld=1, slldv=2, sll=1, srl=1, sra=1, sllv=2, srlv=2, srav=2, perm=1, perm2=2, blend=1)   # a further source is what a mask leaves
EXTRA, UNCHECKED = {}, {"state", "input", "part"}
