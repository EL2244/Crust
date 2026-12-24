"""P-521 by signed 32-bit multiplications, two lanes an element: register i holds limbs i and i + 9 (at bits 29 i). With u = x^9, u^2 = 2, a register is a number
a0 + a1 u, and a product of two such takes two multiplications: (a0, a1) b0 + (2 a1, a0) b1. cut: Karatsuba over i modulo 3 (108 multiplications a field multiplication
in place of 162; squarings take 90). The carries ripple along both lanes. spread: limbs of the second factor by "load" or "shuffle"."""
from engine import Engine, P521
from int29 import H, PARTS, W, Int29Lanes
from ssa import ANY, Rng


class Int29Pairs(Engine):
    p, signed, passes, tight, mad, packed = P521, True, True, True, False, False
    mul_class, room = "mulu", 0
    total, sums, judge = staticmethod(Int29Lanes.total), staticmethod(Int29Lanes.sums), Int29Lanes.judge

    def __init__(self, lanes=4, cut=True, exact=True, spread="load"):
        self.lanes, self.slots, self.cut, self.exact, self.by = lanes, lanes // 2, cut, exact, spread
        self.isa = "avx2" if lanes == 4 else "avx512f"
        self.pos = [[W * (i + 9 * (l % 2)) for l in range(lanes)] for i in range(9)]
        self.width = [[W] * lanes for _ in range(9)]
        self.wpos = [[2**x for x in row] for row in self.pos]
        self.slack, self.bcast_class = 2.0**-30 if exact else 2.0**-21, "loadw"
        self.name = f"p521-int{64 * lanes}-pairs18-cut{int(cut)}{'x' * exact}-{spread}"
        if self.isa == "avx2":
            from emit import perm2_form
            self.perm2_ok = lambda idx: perm2_form(lanes, "avx2", self.move(idx)) is not None

    def bcast(self, g, v, s): return g.bcast(v, 2 * s, 2)
    def most(self, role): return [[2**31 // dict(a=1 + self.cut, b=2 + 2 * self.cut, s=2)[role] + 2**10] * self.lanes for _ in range(9)]
    def first_range(self, r, l, wide): return Rng(0, 2**56) if wide else Rng(-H, H - 1)
    def input_range(self, g, key, r): return [self.first_range(r, l, False) for l in range(self.lanes)]
    def swap(self, g, v): return g.perm(v, [l ^ 1 for l in range(self.lanes)])
    def times_u(self, g, v): return g.sll(self.swap(g, v), [1, 0])
    def both(self, g, v): return (g.dup(v) if self.by == "load" else g.perm(v, [l & ~1 for l in range(self.lanes)])), g.perm(v, [l | 1 for l in range(self.lanes)])

    def ring(self, g, x, y, square):
        """Terms of x y modulo w^n = u, by columns; y gives the windows and x the limbs that are spread."""
        n, out = len(x), [[] for _ in x]
        for i in range(n):
            for j in range(i if square else 0, n):
                x0, x1 = self.both(g, g.twice(x[i]) if square and i != j else x[i])
                a, b = (y[j], self.times_u(g, y[j])) if i + j < n else (self.times_u(g, y[j]), g.twice(y[j]))
                out[(i + j) % n] += [(0, a, x0), (0, b, x1)]
        return out

    def product(self, g, terms, start, tag):
        L, g.reach = range(self.lanes), 4090
        K = F = None
        if tag not in g.idle:
            K, F = g.unknown([(tag, "K", l & ~1) for l in L]), g.unknown([None if l % 2 else (tag, "F", l) for l in L])
            for x in F.r:
                g.need(x, -2**40, 2**40, "wide")
            K, F = (None if g.is_zero(x) else x for x in (K, F))
        plain, cut = [t for t in terms if not self.cut or t[0] is t[1]], [t for t in terms if self.cut and t[0] is not t[1]]
        cols = [None] * 9
        if cut:
            def parts(a):
                A = [a[T::3] for T in range(3)]
                return A + [[g.sub(u, v) for u, v in zip(A[s], A[t])] for s, t in PARTS[3:]]
            P = [[[] for _ in range(3)] for _ in range(6)]
            for a, b, _, _ in cut:
                for n, (x, y) in enumerate(zip(parts(a), parts(b))):
                    P[n] = [s + t for s, t in zip(P[n], self.ring(g, x, y, False))]
            P = [[self.total(g, [self.sums(g, c)[0]] + [K] * (n == 0)) for c in row] for n, row in enumerate(P)]
            cross = lambda s, t: [g.sub(g.add(x, y), z) for x, y, z in zip(P[s], P[t], P[PARTS.index((s, t))])]
            up = lambda x: [self.times_u(g, g.narrow_to(x[2], [r and Rng(r.lo, r.hi) for r in x[2].r]))] + x[:2]
            C = [list(map(g.add, P[0], up(cross(1, 2)))), list(map(g.add, cross(0, 1), up(P[2]))), list(map(g.add, cross(0, 2), P[1]))]
            cols = [C[i % 3][i // 3] for i in range(9)]
        if plain:
            rings = [self.ring(g, a, b, a is b) for a, b, _, _ in plain]
            cols = [self.total(g, [self.sums(g, [t for r in rings for t in r[k]])[0], cols[k] or K]) for k in range(9)]
        out = []
        for k, c in enumerate(cols):
            r = []
            for l in L:
                limb = lambda a, i: a[i % 9].r[l & ~1 | i // 9]
                x, col = Rng(0, 0), k + 9 * (l % 2)
                for a, b, _, _ in terms:
                    for i in range(18):
                        u, v = limb(a, i), limb(b, (col - i) % 18)
                        if x is ANY or u is ANY or v is ANY:
                            x = ANY
                        else:
                            e = [u.lo * v.lo, u.lo * v.hi, u.hi * v.lo, u.hi * v.hi]
                            x = x.plus(Rng(min(e), max(e)), 1 + (i > col))
                r.append(x if x is ANY or K is None else x.plus(K.r[l]))
            c = g.narrow_to(c, r)
            c.op.dst.r = r
            c = self.total(g, [c, F if k == 0 else None] + [w[k] for s, w in start if s > 0 and not g.is_zero(w[k])])
            for s, w in start:
                c = g.sub(c, w[k]) if s < 0 and not g.is_zero(w[k]) else c
            out.append(c)
        return out

    def carry(self, g, w, tag):
        L, c = range(self.lanes), [x or g.zero() for x in w]
        firm = lambda v, n: g.narrow_to(v, [x if x is ANY or not x.k else Rng(0, 2**(64 - n) - 1, None, x.e) for x in v.r])
        bare = lambda: [l for l in L if c[1].r[l] is not ANY and (tag in g.helped or not c[1].r[l].k)]
        bare = g.choose((tag, "bare"), bare) if not g.lenient or g.known is not None else []
        if bare:
            K, F = g.unknown([(tag, "K", l & ~1) if l in bare else None for l in L]), g.unknown([(tag, "F", l) if l in bare and not l % 2 else None for l in L])
            for x in F.r:
                g.need(x, -2**40, 2**40, "wide")
            c = [g.add(v, K) for v in [g.add(c[0], F)] + c[1:]]
        top = [W, W - 1]                            # limb 17 has 28 bits
        over = lambda: self.swap(g, firm(g.srl(c[8], top, "wide"), W - 1))
        if self.exact:
            c[0], c[8] = g.add(c[0], over()), g.low(c[8], top)
        for i in range(8):
            up = g.srl(c[i], W, "wide")
            c[i + 1] = g.add(c[i + 1], firm(up, W) if self.exact and i == 7 else up)
        c[0] = g.add(g.low(c[0], W), over())
        c[1] = g.add(g.low(c[1], W), g.srl(c[0], W, "wide"))
        c = [g.sub(v if i == 1 else g.low(v, top if i == 8 else W), g.const([H])) for i, v in enumerate(c)]
        return c
