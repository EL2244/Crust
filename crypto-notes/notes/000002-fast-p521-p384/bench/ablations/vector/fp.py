"""Doubles in graphs (ssa.py). A lane that holds a double has a range of real values and a grid, a power of two that divides the value.
A result is exact if it lies within 2^53 steps of its grid; where rounding is meant, the exact result has to stay in one binade.
In one binade the bit pattern of a double is an affine function of its value, so patterns can be summed as integers."""
import math
import struct
from fractions import Fraction
import emit
import ssa
from ssa import ANY, ONE, Refused, Rng, Val, comb

S = 2**128                                          # values are kept times S
NONE = 2000                                         # the grid of 0


def pattern(x):
    f = float(x)
    assert Fraction(f) == x, "not a double"
    return struct.unpack("<Q", struct.pack("<d", f))[0]


def real(w): return struct.unpack("<d", struct.pack("<Q", w))[0]
def scaled(x): return int(Fraction(x) * S)
def grid_of(v): return (v & -v).bit_length() - 129 if v else NONE
def two(e): return S << e if e >= 0 else S >> -e


class FR(Rng):
    __slots__ = ("grid",)

    def __init__(self, lo, hi, grid, k=None, e=None):
        Rng.__init__(self, lo, hi, k, e)
        self.grid = grid

    def sum(self, o, c=1):
        r = Rng.plus(self, o, c)
        return FR(r.lo, r.hi, min(self.grid, o.grid), r.k, r.e)

    def join(self, o):
        o = fr(o)
        return FR(min(self.lo, o.lo), max(self.hi, o.hi), min(self.grid, o.grid), self.k, self.e)

    def fixed(self, known):
        v = int(sum(Fraction(c) * known.get(s, 0) for s, c in self.k.items()))
        return FR(self.lo + v, self.hi + v + bool(self.k), self.grid)

    def bare(self): return FR(self.lo, self.hi, self.grid, self.k)
    def inside(self, o): return o.lo <= self.lo and self.hi <= o.hi and self.grid >= fr(o).grid

    def holds(self, w, m52=False):
        x = real(w)
        if x == 0:
            return self.lo <= 0 <= self.hi
        if not 2.0**-300 < abs(x) < 2.0**400:
            return False
        v = scaled(x)
        return self.lo <= v <= self.hi and grid_of(v) >= self.grid

    def __repr__(self):
        f = lambda x: f"{x / S:.6g}" if abs(x) < S * 1024 else f"{'-' * (x < 0)}2^{math.log2(abs(x) / S):.4f}"
        return f"[{f(self.lo)},{f(self.hi)}]/2^{self.grid}" + (f"+{len(self.k)}k" if self.k else "")


def fr(x):
    if isinstance(x, FR):
        return x
    if x is ANY or x.lo or x.hi or x.k:
        raise TypeError("an integer or an open lane is read as a double")
    return FR(0, 0, NONE)


def is_fp(v): return any(isinstance(x, FR) for x in v.r)


def const(g, values):
    values = list(values) * (g.lanes // len(values))
    if any(Fraction(float(Fraction(x))) != x for x in values):
        if not g.lenient:
            raise Refused("a constant is not a double")
        values = [Fraction(float(Fraction(x))) for x in values]
    v = g.const([pattern(Fraction(x)) for x in values])
    return g.narrow_to(v, [FR(s, s, grid_of(s), None, {1: s * ONE} if s and g.known is None else None) for s in map(scaled, values)])


def unknown(g, names, base, step):
    """base + x step, lane by lane, with free integers x (None: 0); step: exponents."""
    names = [s and g.name(s) for s in names]
    for s in names:
        if s:
            g.unknowns[s] = (1, None, None)
    if g.known is not None or not any(names):
        return const(g, [Fraction(b) + (g.known or {}).get(s, 0) * Fraction(2)**e for s, b, e in zip(names, base, step)])
    r = [FR(scaled(b), scaled(b), e, s and {s: float(two(e))}, comb({1: scaled(b) * ONE}, s and {s: two(e) * ONE}, 1)) for s, b, e in zip(names, base, step)]
    v = g.new("const", r, ())
    v.const = tuple(("fp", s, b) for s, b in zip(names, base))
    for x in r:
        exact(g, x, "constant")
    return v


def exact(g, x, why):
    if x.grid < NONE:
        g.need(x, -two(53 + x.grid), two(53 + x.grid), why)
    return x


def product(x, y):
    x, y = fr(x), fr(y)
    if x.k and y.lo == y.hi > 0 and not y.k:
        c = Fraction(y.lo, S)
        return FR(math.floor(x.lo * c), math.ceil(x.hi * c), x.grid + y.grid, {s: v * float(c) for s, v in x.k.items()}, {s: int(v * c) for s, v in x.e.items()})
    assert not (x.k or y.k), "a factor with open constants"
    c = [a * b // S for a in (x.lo, x.hi) for b in (y.lo, y.hi)]
    e = comb({}, x.e, Fraction(y.lo, S)) if y.lo == y.hi and x.lo != x.hi else comb({}, y.e, Fraction(x.lo, S)) if x.lo == x.hi else {}
    return FR(min(c), max(c) + (max(c) != min(c)), min(x.grid + y.grid, NONE), None, {s: int(v) for s, v in e.items()})


def add(g, a, b, sign=1, mask=None, old=None):
    return g.binary("fadd" if sign > 0 else "fsub", lambda l, x, y: exact(g, fr(x).sum(fr(y), sign), "sum of doubles"), a, b, mask, old)


def twice(g, a):
    if ("ftwice", a.id) not in g.memo:
        g.memo["ftwice", a.id] = g.new("fadd", g.each(lambda l, x: FR(2 * x.lo, 2 * x.hi, fr(x).grid + 1, comb({}, x.k, 2), comb({}, x.e, 2)), (a,), None, None), (a, a))
    return g.memo["ftwice", a.id]


def mul(g, a, b):
    return g.binary("fmul", lambda l, x, y: exact(g, product(x, y), "product of doubles"), a, b, None, None)


def fused(g, r, a, b, c, sp, sc): return g.new("fma", r, (a, b, c), imm=(sp, sc))


def fma(g, a, b, c, sp=1, sc=1):
    """sp a b + sc c, exact"""
    return fused(g, g.each(lambda l, x, y, z: exact(g, FR(0, 0, NONE).sum(fr(z), sc).sum(product(x, y), sp), "fused"), (a, b, c), None, None), a, b, c, sp, sc)


def binade(g, x, m, why, room=0):
    """x lies in the binade of 2^|m|, negative for m < 0, by a margin of room at the top."""
    lo, hi = two(abs(m)), two(abs(m) + 1) - two(abs(m) - 52) - room
    g.need(x, *((lo, hi) if m > 0 else (-hi, -lo)), why)


def rounded(g, a, b, c, m, sp=1):
    """sp a b + c, rounded in the binade m[l]"""
    def f(l, x, y, z):
        t = fr(z).sum(product(x, y), sp)
        binade(g, t, m[l], "wide binade")
        half = two(abs(m[l]) - 53)
        return FR(t.lo - half, t.hi + half, abs(m[l]) - 52, t.k, t.e)
    return fused(g, g.each(f, (a, b, c), None, None), a, b, c, sp, 1)


def rest(g, a, b, c, m, base, sp, sc):
    """sp a b + sc c, where this is base plus the error of a rounding in the binade m"""
    def f(l, x, y, z):
        half, p = two(abs(m[l]) - 53), product(x, y)
        return exact(g, FR(z.lo - half, z.hi + half, min(z.grid, p.grid), z.k, z.e), "low part")
    return fused(g, g.each(f, (a, b, base), None, None), a, b, c, sp, sc)


def split_offset(g, a, b, c, m):
    """h, l with a b = h - l, where a b pins its own binade and the constant c that of l"""
    h = rounded(g, a, b, c, m)
    return h, rest(g, a, b, h, m, c, -1, 1)


def split_on(g, a, b, h, m, more=None, sp=1):
    """h', l with h + sp a b + (more - h) = h' + l; h pins the binade m. more: a constant near the constant h; the difference pins the binade of l."""
    new = rounded(g, a, b, h, m, sp)
    diff = [x if x is ANY or y is ANY else fr(x).sum(fr(y), -1) for x, y in zip(more.r, h.r)] if more else [FR(0, 0, NONE)] * g.lanes
    d = g.new("fsub", [x if x is ANY else FR(-two(abs(m[l]) + 1), two(abs(m[l]) + 1), abs(m[l]) - 52) for l, x in enumerate(new.r)], (new, more) if more else (h, new))
    return new, rest(g, a, b, d, m, g.narrow_to(h, diff), sp, -1 if more else 1)


def split_wide(g, a, b, h, m, before, sp=1):
    """h', l with h + sp a b = h' + l, where the sum lies in before[l], within two binades from 2^m[l] on, of either sign."""
    for t, k in zip(before, m):
        if t is not ANY:
            g.need(t, *((two(k), two(k + 2)) if t.hi > 0 else (-two(k + 2), -two(k))), "two binades")
    err = [0 if t is ANY else two(k - 53 + (max(t.hi, -t.lo) > two(k + 1))) for t, k in zip(before, m)]
    new = fused(g, [t if t is ANY else FR(t.lo - e, t.hi + e, k - 52) for t, e, k in zip(before, err, m)], a, b, h, sp, 1)
    both = lambda f: [t if t is ANY else f(product(x, y), e, k) for t, e, x, y, k in zip(before, err, a.r, b.r, m)]
    d = g.new("fsub", both(lambda p, e, k: exact(g, FR(-max(-p.lo, p.hi) - e, max(-p.lo, p.hi) + e, k - 52), "step")), (h, new))
    return new, fused(g, both(lambda p, e, k: exact(g, FR(-e, e, p.grid), "low part")), a, b, d, sp, 1)


def reduce(g, a, m):
    """a less the nearest multiple of 2^-m (vreducepd)"""
    return g.new("freduce", g.each(lambda l, x: FR(-two(-m - 1), two(-m - 1), x.grid), (a,), None, None), (a,), imm=m)


def nearest(g, a, e, times=1):
    """The multiple of 2^e nearest to a, or to a multiple of it, by two additions."""
    big = const(g, [3 * Fraction(2)**(e + 51)])
    def f(l, x):
        g.need(x.times(times), -two(e + 51), two(e + 51) - two(e), "rounding")
        return FR(x.lo * times - two(e - 1), x.hi * times + two(e - 1), e)
    r = g.each(f, (a,), None, None)
    up = [x if x is ANY else x.sum(y.bare()) for x, y in zip(r, big.r)]
    return g.new("fsub", r, (g.new("fadd", up, (a, big)) if times == 1 else fused(g, up, a, const(g, [times]), big, 1, 1), big))


def less(g, a, b, r):
    """a - b, known to lie in r"""
    return g.new("fsub", [x if x is ANY or y is ANY else exact(g, y, "difference") for x, y in zip(a.r, r)], (a, b))


def bias(m): return (abs(m) + 1022 << 52) + (2**63 if m < 0 else 0)


def as_int(g, v, m, why="wide pattern"):
    """The bit patterns of doubles in the binades m."""
    def f(l, x):
        x = fr(x)
        binade(g, x, m[l], why, -two(abs(m[l]) - 52))       # the map is affine up to the next power of two itself
        u, s = two(abs(m[l]) - 52), 1 if m[l] > 0 else -1
        lo, hi = sorted((s * x.lo, s * x.hi))
        assert all(c % u == 0 for c in x.e.values())
        e = comb({t: s * c // u for t, c in x.e.items()}, {1: bias(m[l]) * ONE}, 1) if g.known is None else None
        return Rng(bias(m[l]) - (-lo // u), bias(m[l]) + hi // u, {t: s * c / u for t, c in x.k.items()}, e)
    return g.narrow_to(v, g.each(f, (v,), None, None))


def as_fp(g, w, m):
    def f(l, x):
        g.need(x, bias(m[l]) + 2**52, bias(m[l]) + 2**53 - 1, "wide double")
        u = two(m[l] - 52)
        e = comb({t: c * u for t, c in x.e.items()}, {1: bias(m[l]) * ONE * u}, -1) if g.known is None else None
        return FR((x.lo - bias(m[l])) * u, (x.hi - bias(m[l])) * u, m[l] - 52, {t: c * u for t, c in x.k.items()}, e)
    return g.narrow_to(w, g.each(f, (w,), None, None))


# ---- running and printing
def _run(f): return lambda op, a: [struct.unpack("<Q", struct.pack("<d", f(op, *map(real, w))))[0] for w in zip(*a[:ssa.ARITY.get(op.name, 3)])]


ssa.EXTRA.update(fadd=_run(lambda op, x, y: x + y), fsub=_run(lambda op, x, y: x - y), fmul=_run(lambda op, x, y: x * y),
                 freduce=_run(lambda op, x: x - round(Fraction(x) * 2**op.imm) / 2**op.imm),
                 fma=_run(lambda op, x, y, z: float(op.imm[0] * Fraction(x) * Fraction(y) + op.imm[1] * Fraction(z))))
ssa.ARITY.update(fadd=2, fsub=2, fmul=2)
emit.CLASS.update(freduce="fadd", fadd="fadd", fsub="fadd", fmul="fma", fma="fma")


def _two(name):
    def put(w, op, i):
        a, b = op.src[:2]
        if name != "vsubpd" and a.id not in w.reg and b.id in w.reg:
            a, b = b, a
        a, b = w.get(a), w.get(b, True)
        d, t = w.dest(op, i, 2)
        w.put(f"{name} {b}, {a}, {t}")
        return d
    return put


def _fma(w, op, i):
    a, b, c = op.src
    name = {(1, 1): "vfmadd", (1, -1): "vfmsub", (-1, 1): "vfnmadd", (-1, -1): "vfnmsub"}[op.imm]
    dead = lambda v: v.id in w.reg and w.last[v.id] == i and v.op.name != "state" and sum(s.id == v.id for s in op.src) == 1
    if not dead(c) and (dead(a) or dead(b)):
        a, b = (a, b) if dead(a) else (b, a)
        x, z = w.get(b), w.get(c, True)
        d = w.reg[a.id]
        w.put(f"{name}213pd {z}, {x}, {d}")
        return d
    if a.id not in w.reg and b.id in w.reg:
        a, b = b, a
    x, y = w.get(a), w.get(b, True)
    d = w.over(c, i)
    w.put(f"{name}231pd {y}, {x}, {d}")
    return d


def _reduce(w, op, i):
    a, d = w.get(op.src[0], True), w.r()
    w.put(f"vreducepd ${op.imm << 4}, {a}, {d}")
    return d


emit.PRINT.update(freduce=_reduce, fadd=_two("vaddpd"), fsub=_two("vsubpd"), fmul=_two("vmulpd"), fma=_fma)
