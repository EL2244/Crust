"""P-521 in AVX2 with an element across lanes: nine words at bits 58 i, the even ones in a register, the odd ones in another, word 8 in the lowest lane of a third.

A word is a0 + 2^29 a1, and a column needs a0 b0, a1 b1 and (a0 - a1)(b0 - b1), or the same with sums. The second factor lies on tapes (words below 0 are twice
word i + 9), from which windows are cut; the words of the first are spread by loads: 54 multiplications, and nine scalar ones for column 8. A square pairs windows
of one tape: 30 and five. Factors may be negative. A wide vector: low parts of the even columns, low parts of the odd ones with the high parts of the even ones, column 8
below 2^57, cross terms of the even and of the odd columns, high parts of the odd columns, the rest of column 8.
windows: by "shuffle" in registers, or by "load" across two stores, which the processor can't forward."""
import emit
import ssa
from engine import Engine, P521
from ssa import ANY, Rng, Two, M64

U, M29 = 2**58, 2**29 - 1


def times(x, y, same=False):
    c = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi]
    return Rng(0 if same and x.lo <= 0 <= x.hi else min(c), max(c))


def _value(op, a):
    s = lambda x: x - 2**64 if x >> 63 else x
    return sum(c * s(a[i][k]) * s(a[j][l]) for i, k, j, l, c in op.imm)


def _dot(w, op, i):
    at = lambda k, l: f"{w.place(op.src[k]) + 8 * l}(%rdi)"
    for n, (a, k, b, l, c) in enumerate(op.imm):
        if n and c < op.imm[n - 1][4]:
            w.put("addq %r8, %r8"), w.put("adcq %r9, %r9")
        w.put(f"movq {at(a, k)}, %rax"), w.put(f"imulq {at(b, l)}")
        w.put(f"{'addq' if n else 'movq'} %rax, %r8"), w.put(f"{'adcq' if n else 'movq'} %rdx, %r9")
    w.put("shldq $7, %r8, %r9"), w.put(f"andq {w.constant((2**57 - 1,) * w.n)[0]}, %r8")
    d = w.r()
    w.put(f"vmovq %r8, {d.replace('ymm', 'xmm')}")
    return d


def _top(w, op, i):
    d = w.r()
    w.put(f"vmovq %r9, {d.replace('ymm', 'xmm')}")
    return d


class Both(list):
    top = 0


def _run(op, a):
    v = _value(op, a)
    r = Both([v % 2**57, 0, 0, 0])
    r.top = v >> 57 & M64
    return r


ssa.EXTRA.update(dot=_run, dottop=lambda op, a: [a[0].top, 0, 0, 0])
emit.PRINT.update(dot=_dot, dottop=_top)
emit.MANY.update(dot=lambda op: (dict(smul=len(op.imm) + 1, smulh=len(op.imm), salu=2 * len(op.imm) - 1 + 2 * (op.imm[0][4] > op.imm[-1][4]), load=2 * len(op.imm), tovec=1), 16 + len(op.imm)),
                 dottop=lambda op: (dict(tovec=1), 1))


class Halves58(Engine):
    p, lanes, slots, isa, signed, passes, tight, mad, cheap_narrow = P521, 4, 1, "avx2", True, True, True, False, True
    mul_class, room, slack = "mulu", 0, 2.0**-22

    def __init__(self, windows="shuffle"):
        self.windows = windows
        self.pos = [[116 * l for l in range(4)], [58 + 116 * l for l in range(4)], [464, None, None, None]]
        self.width = [[58] * 4, [58] * 4, [57, None, None, None]]
        w = lambda e: [2**(e + 116 * l) for l in range(4)]
        self.wpos = [w(0), w(58), [2**464, None, None, None], w(29), w(87), w(116), [1, None, None, None]]
        self.name = "p521-int256-halves58-" + windows

    def most(self, role): return [[4 * 2**(w or 0) for w in row] for row in self.width]
    def first_range(self, r, l, wide): return ANY if (self.wpos if wide else self.pos)[r][l] is None else Rng(0, 2**56) if wide else Rng(0, 2**self.width[r][l])
    def input_range(self, g, key, r): return [self.first_range(r, l, False) for l in range(4)]

    def judge(self, ops, sc, planner):
        """Factors lie between -neg and pos units of 2^58. The first of a product may reach from -2 to 3, the second is doubled."""
        size, span, bad = {}, {}, 0
        for r, side, j, f, role in ops:
            neg, pos = sum(-c for _, c in f if c < 0), sum(c for _, c in f if c > 0)
            size[r, side, j], span[r, side, j] = max(neg, pos), (neg, pos)
            if role == "s":
                size[r, 1, j], span[r, 1, j] = size[r, 0, j], span[r, 0, j]
        for (r, side, j), (neg, pos) in span.items():
            other = span[r, 1 - side, j]
            square = any(o[0] == r and o[4] == "s" for o in ops)
            if square:
                bad += max(0, pos - 1, neg - 1) if neg else max(0, pos - 2)
            elif side:
                bad += neg * pos + max(0, pos - 1, neg - 1) if neg or other[0] else max(0, pos - 2)
            else:
                bad += max(0, pos - 3, neg - 2)
        own = lambda a, b, square: max(16 + 15 * (max(a[1] * b[1], a[0] * b[0]) + max(a[0] * b[1], a[1] * b[0])), (12 if square and a[0] and a[1] else 16) * (sum(a) + sum(b))) if a and b else 0
        return size, bad + sum(max(0, x / 63.5 - 1) for x in self.wide_sizes(span, sc, planner, own, 1))

    # ---- the three forms of a register of words
    def split(self, g, w, how):
        """low halves, high halves, and their differences ("d"), sums ("s"), or differences of halves around 0 ("c")"""
        v = g.add(w, g.const([2**28])) if how == "c" else w
        hi = g.made(("hi29", v.id), "srl", [x if x is ANY else Two(x.down(29).bare(), None) for x in v.r], (v,), imm=29)
        lo = g.made(("lo29", v.id), "and", [x if x is ANY else Two(Rng(0, M29), None) for x in v.r], (v, g.const([M29])))
        lo = g.sub(lo, g.const2(2**28, 0)) if how == "c" else lo
        return lo, hi, g.add(lo, hi) if how == "s" else g.sub(lo, hi)

    @staticmethod
    def fits(a, how, twice):
        lo, hi = {"d": (-2**29 * (2**31 // twice // 2**29 - 1), 2**60 // twice - 1), "s": (0, 2**29 * (2**32 // twice - 2**29) - 1),
                  "c": (-2**29 * (2**31 // twice - 2**28), 2**29 * (2**31 // twice - 2**28 - 1))}[how]
        lo = -2**29 * (2**31 // twice - 2**29) if how == "d" else lo
        return all(x is ANY or (lo <= x.lo and x.hi <= hi) for v in a for x in v.r)

    def dot(self, g, regs, terms):
        """The sum of c x y over words x, y of stored registers, below 2^57 and above."""
        if any(regs[i].r[k] is ANY or regs[j].r[l] is ANY for i, k, j, l, _ in terms):
            v = None
        else:
            v = Rng(0, 0)
            for i, k, j, l, c in terms:
                v = v.plus(times(regs[i].r[k], regs[j].r[l], (regs[i].id, k) == (regs[j].id, l)), c)
        g.gprs = {"rax", "rdx", "r8", "r9"}
        zero = [Rng(0, 0)] * 3
        low = g.new("dot", [v and Rng(0, 2**57 - 1)] + zero, [g.stored(x) for x in regs], imm=tuple(terms))
        return low, g.new("dottop", [v and v.down(57)] + zero, (low,))

    @staticmethod
    def across(g, x, y, at):
        """Four words from at on of x and y side by side, by shuffles."""
        mid = g.perm2(x, y, [2, 3, 4, 5]) if at % 4 else None
        return (x, None, mid, None, y)[at] or (g.perm2(x, mid, [1, 4, 3, 6]) if at == 1 else g.perm2(mid, y, [1, 4, 3, 6]))

    def terms(self, g, a, b, tag):
        """For each parity the pairs of registers in the three forms; the form; and column 8."""
        word = lambda i, base: (base + 2, 0) if i == 8 else (base + i % 2, i // 2)
        if a is b:
            how = g.choose(tag, lambda: next((h for h in "dsc" if self.fits(a, h, 2)), "c"))
            lo, hi = g.perm2(a[0], a[1], [0, 4, 2, 6]), g.perm2(a[0], a[1], [1, 5, 3, 7])
            n0, n1 = g.perm2(lo, hi, [0, 1, 4, 5]), g.perm2(lo, hi, [2, 3, 6, 7])
            column8 = list(a), [word(i, 0) + word(8 - i, 0) + (2,) for i in range(4)] + [word(4, 0) + word(4, 0) + (1,)]
            if self.windows != "load":
                f = list(zip(*(self.split(g, x, how) for x in (n0, n1, self.across(g, n1, a[2], 1)))))
                up = lambda d: [lambda x=x, y=y, z=z: g.twice(z) if d == 5 else self.across(g, g.twice(x), g.twice(y), d) for x, y, z in f]
                down = lambda d: [lambda x=x, z=z: self.across(g, g.twice(z), x, 4 - d) for x, y, z in f]
                return [[(down(0), down(0))] + [(up(d), down(d)) for d in range(1, 5)], [(up(5), [lambda z=z: z for x, y, z in f])] + [(up(d + 1), down(d)) for d in range(4)]], how, column8
            f = [self.split(g, x, how) for x in (n0, n1, a[2])]
            tapes = [g.tape([(g.twice(x), 0, 4), (g.twice(y), 4, 4), (g.twice(z), 8, 1), (x, 9, 4), (y, 13, 4), (z, 17, 1)]) for x, y, z in zip(*f)]
            win = lambda at: [lambda t=t: g.window(t, at) for t in tapes]
            pairs = [[(win(9), win(9))] + [(win(d), win(9 - d)) for d in range(1, 5)], [(win(5), win(14))] + [(win(d + 1), win(9 - d)) for d in range(4)]]
            return pairs, how, column8
        how = g.choose(tag, lambda: next((h for h in "dsc" if self.fits(a, h, 1) and self.fits(b, h, 2)), "c"))
        mixed = lambda x: g.blend(x[0], x[2], 1)    # word 8 in place of word 0
        e, o, x = (self.split(g, v, how) for v in (b[0], b[1], mixed(b)))
        even = [g.tape([(g.twice(v), 0, 4), (u, 4, 4)]) for u, v in zip(e, o)]
        odd = [g.tape([(g.twice(u), 0, 4), (g.twice(u), 4, 1), (v, 5, 4)]) for u, v in zip(x, o)]
        shared = ("blend", a[0].id, a[2].id, 1) in g.memo
        forms = [self.split(g, v, how) for v in (a[0], a[1], mixed(a) if shared else a[2])]
        spread = lambda j: [lambda v=v: g.bcast(v, word(j, 0)[1]) for v in forms[word(j, 0)[0]]]
        win = lambda w: [lambda t=t: g.window(t, (w + 8 + w % 2) // 2) for t in (odd if w % 2 else even)]
        if self.windows != "load":
            win = lambda w: [lambda u=u, v=v, z=z: self.across(g, g.perm(g.twice(z), [1, 2, 3, 0]), v, (w + 7) // 2) if w % 2 else self.across(g, g.twice(v), u, (w + 8) // 2) for u, v, z in zip(e, o, x)]
        pairs = [[(win(parity - j), spread(j)) for j in range(9)] for parity in (0, 1)]
        return pairs, how, (list(a) + list(b), [word(i, 0) + word(8 - i, 3) + (1,) for i in range(9)])

    @staticmethod
    def total(g, terms):
        while len(terms) > 1:
            terms = [g.add(*terms[i:i + 2]) if i + 1 < len(terms) else terms[i] for i in range(0, len(terms), 2)]
        return terms[0]

    def product(self, g, terms, start, tag):
        sums, regs, dots, cross = {}, [], [], [[Rng(0, 0)] * 4, [Rng(0, 0)] * 4]
        half = lambda v, l: v.r[l] and v.r[l].a
        for n, (a, b, _, _) in enumerate(terms):
            pairs, how, (r, d) = self.terms(g, a, b, (tag, n))
            for step in zip(*pairs):
                for k in range(3):
                    for parity, (x, y) in enumerate(step):
                        key, m = (how == "s", parity, k), g.muld(x[k](), y[k](), how != "s")
                        sums[key] = g.add(sums[key], m) if key in sums else m
                for parity, (x, y) in enumerate(step):
                    x, y = ([f() for f in z[:2]] for z in (x, y))
                    cross[parity] = [ANY if c is ANY or x[0].r[l] is ANY or y[0].r[l] is ANY else c.plus(times(half(x[0], l), half(y[1], l))).plus(times(half(x[1], l), half(y[0], l)))
                                     for l, c in enumerate(cross[parity])]
            dots.append([(i + len(regs), k, j + len(regs), l, c) for i, k, j, l, c in d])
            regs += r
        L, H, C = [], [], []
        for parity in (0, 1):
            parts = [[sums[s, parity, k] for k in range(3)] + [s] for s in (False, True) if (s, parity, 0) in sums]         # products by differences and by sums
            parts = [(low, high, g.sub(g.sub(mid, low), high) if s else g.sub(g.add(low, high), mid)) for low, high, mid, s in parts]
            low, high, mid = (self.total(g, list(x)) for x in zip(*parts))
            mid = g.narrow_to(mid, cross[parity])
            mid.op.dst.r = mid.r
            L.append(low), H.append(high), C.append(mid)
        twice = [t for d in dots for t in d if t[4] == 2]
        low8, top8 = self.dot(g, regs, twice + [t for d in dots for t in d if t[4] == 1])
        w = [L[0], g.add(L[1], H[0]), low8, C[0], C[1], H[1], top8]
        for sign, s in start:
            w = [self.plus(g, x, y, sign, None) for x, y in zip(w, s)]
        return w

    # ---- carries
    def lifted(self, g, w, tag, cross):
        """Constants where a sum may be negative."""
        below = lambda v: v is not None and any(x is not ANY and (x.lo < 0 or x.k) for x in v.r)
        need = g.choose((tag, "lift"), lambda: [r for r in range(len(w)) if (below(w[r]) if r in cross else r < 3 and (tag in g.helped or any(map(below, w))))] if not g.lenient else [])
        out, g.reach = list(w), 4090
        for r in need:
            k, v = g.unknown([(tag, r, l) if self.wpos[r][l] else None for l in range(4)]), w[r]
            out[r] = k if v is None else g.sub(k, v.op.src[1]) if v.op.name == "sub" and g.is_zero(v.op.src[0]) else g.add(v, k)
        return [x or g.zero() for x in out]

    @staticmethod
    def firm(g, v, n): return g.narrow_to(v, [x if x is ANY or not x.k else Rng(0, 2**(64 - n) - 1, None, x.e) for x in v.r])
    @staticmethod
    def first(g, v): return g.narrow_to(v, [v.r[0], ANY, ANY, ANY])

    def top(self, g, v):
        """Lane 0 beyond 57 bits; 0 in the other lanes."""
        g.need(v.r[0], 0, M64, "wide") if v.r[0] is not ANY else None
        return self.firm(g, g.new("srlv", [v.r[0] and v.r[0].down(57)] + [Rng(0, 0)] * 3, (v, g.const([57, 64, 64, 64]))), 57)

    def carry(self, g, w, tag):
        e, o, t, ce, co, ho, u = self.lifted(g, w, tag, (3, 4))
        up = lambda low, cross: g.srl(g.add(g.srl(low, 29, "wide"), cross), 29, "wide")
        turn = g.perm(g.add(up(o, co), ho), [3, 0, 1, 2])
        t, e = self.first(g, g.add(t, turn)), g.add(e, g.blend(turn, u, 1))
        odd = g.add(g.low(g.add(o, g.sll(co, 29)), 58), self.firm(g, up(e, ce), 29))
        return [g.add(g.low(g.add(e, g.sll(ce, 29)), 58), self.top(g, t)), odd, self.first(g, g.low(t, 57))]

    def carry_narrow(self, g, a, tag):
        e, o, t = self.lifted(g, a, tag, ())
        turn = g.perm(self.firm(g, g.srl(o, 58, "wide"), 58), [3, 0, 1, 2])
        return [g.add(g.low(e, 58), g.blend(turn, self.top(g, t), 1)), g.add(g.low(o, 58), self.firm(g, g.srl(e, 58, "wide"), 58)), self.first(g, g.add(g.low(t, 57), turn))]
