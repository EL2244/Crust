"""P-384 on IFMA, one element a lane: eight limbs of 48 bits, folded as in code/small/gen/ifma384.go.

vpmadd52 gives the low 52 bits of a product of limbs (L) and the bits above (H), which count 16 times in the next column. With x = 2^48, h_j the
column at x^(8 + j), and 2^384 = (1 - 2^32) + (1 + 2^32) x^2, the result has c_j = column j + h_j + h_(j-2) at x^j and d_j = h_(j-2) - h_j at
2^32 x^j, after h_6 and h_7 have been taken into h_0 .. h_2. With v = (c >> 32) + d a limb is 32 bits of c and 16 of v, and v >> 16 goes to the next.
A wide vector: c_0 .. c_7 (c_2 without h_0), h_0, h_1, h_2, d_3 .. d_7.

Options. kara: one level of Karatsuba in multiplications; ksq: in squarings too. merge: how 16 H joins L where the multiplier can't or shan't do it
("add": shift and add; "chain": the sum of the L starts from the shifted H, one operation less on a longer path). m16: let the multiplier do it
where H < 2^48. raise_by: "shrd", "bytes" (a byte shuffle onto a constant) or "add". bytes: shifts by whole bytes as byte shuffles.
early: the carry out of limb 7 enters before the last products (one operation less, a longer path; only where carry follows product at once)."""
import ssa, emit
from ssa import ANY, Rng, M52, M64
from engine import Engine, P384

X, U = 2**48, 2**48


def srlb(g, a, n, top=None, why="srlb"):
    """a >> 8n by a byte shuffle; with top, onto a constant whose upper n bytes stay."""
    idx = g.const([sum((8 * (l % 2) + b + n if b + n < 8 else 0x80) << 8 * b for b in range(8)) for l in range(g.lanes)])
    def f(l, x, t=None):
        g.need(x, 0, M64, why)
        return x.down(8 * n) if t is None else x.down(8 * n).plus(t)
    if top is None:
        return g.new("srlb", g.each(f, (a,), None, None), (a, idx), imm=n)
    return g.new("srlbm", g.each(f, (a, top), None, None), (top, a, idx), imm=n, mask=("bytes", 2**(8 - n) - 1))


def _srlb(w, op, i):
    a, b, d = w.get(op.src[0]), w.get(op.src[1], True), w.r()
    w.put(f"vpshufb {b}, {a}, {d}")
    return d


def _srlbm(w, op, i):
    a, b = w.get(op.src[1]), w.get(op.src[2], True)
    d = w.over(op.src[0], i)
    w.put(f"vpshufb {b}, {a}, {d}{w.mask(op.mask)}")
    return d


ssa.EXTRA["srlb"] = lambda op, a: [x >> 8 * op.imm for x in a[0]]
ssa.EXTRA["srlbm"] = lambda op, a: [t >> 64 - 8 * op.imm << 64 - 8 * op.imm | x >> 8 * op.imm for t, x in zip(a[0], a[1])]
emit.PRINT.update(srlb=_srlb, srlbm=_srlbm)
emit.CLASS.update(srlb="shuf", srlbm="shuf")


def wrap(g, a, name, most=(0, 2**64)):
    """The same register, read as a number from 0 to 2^64 - 1: 2^64 is added in the lanes where it is negative."""
    r = []
    for l, x in enumerate(a.r):
        s = g.name(name + (l,))
        g.unknowns[s] = (2**64,) + most
        r.append(x if x is ANY else x.plus(Rng(0, 0, {s: 1.0}, {s: ssa.ONE}) if g.known is None else g.word(g.known.get(s, 0))))
    return g.narrow_to(a, r)


class Ifma384Lanes(Engine):
    p, slack, passes, room = P384, 2.0**-5, True, 2**40

    masks, halved_when_joined = 2, True

    wide_limit = 0.3

    def carry_room(self, r, l): return 0, 2**47

    def __init__(self, lanes=4, vertical=False, kara=True, ksq=False, merge="add", m16=True, raise_by="shrd", bytes=True, early=False, chain=(), extra="t0 t1 t2 c1 c2 c3 c4 c5 c6 c7"):
        self.lanes = self.slots = lanes
        if vertical:
            self.slots, self.copies = 1, lanes
        self.kara, self.ksq, self.merge, self.m16, self.raise_by, self.bytes, self.early, self.chained = kara, ksq, merge, m16, raise_by, bytes, early, set(chain)
        self.extra = set(extra.split())
        self.name = f"p384-ifma{64 * lanes}-{'vertical' if vertical else 'lanes'}-k{int(kara)}{int(ksq)}-{merge}{16 * m16}-{raise_by}-b{int(bytes)}"
        self.pos = [[48 * r] * lanes for r in range(8)]
        self.width = [[48] * lanes for r in range(8)]
        w = [X**j for j in range(8)] + [2**384 - 1, -2**32 * X, -2**32 * X**2] + [2**32 * X**j for j in range(3, 8)]
        self.wpos = [[x] * lanes for x in w]

    def most(self, role):
        cut = self.ksq if role == "s" else self.kara
        return [[2**(52 - cut - (role == "s")) - 1] * self.lanes for _ in range(8)]

    def shifted(self, terms):
        load = sum(a * b / 16 for a, b, _ in terms)
        cut = self.kara and (self.ksq or not all(s for _, _, s in terms))
        return sum(n * load >= 1 or not self.m16 for n in ((1, 2, 3, 4, 3, 2, 2, 3, 4, 4) if cut else (1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5)))

    # ---- sums of limb products
    def pairs(self, g, terms, cut):
        """parts[k][m]: the factors of column m of the lower (0), upper (2) and middle (1) half products; without a cut, parts[0] has all."""
        parts = [[[] for _ in range(15)] for _ in range(3)]
        for a, b, ca, cb in terms:
            plus = lambda c, d: [x + y for x, y in zip(c, d)]
            halves = [(a, b, ca, cb)]
            if cut:
                sa = [g.add(a[i], a[i + 4]) for i in range(4)]
                sb = sa if a is b else [g.add(b[i], b[i + 4]) for i in range(4)]
                halves = [(a[:4], b[:4], ca[:4], cb[:4]), (sa, sb, [plus(ca[i], ca[i + 4]) for i in range(4)], [plus(cb[i], cb[i + 4]) for i in range(4)]),
                          (a[4:], b[4:], ca[4:], cb[4:])]
            for k, (u, v, cu, cv) in enumerate(halves):
                for i in range(len(u)):
                    for j in range(len(u)):
                        if a is not b or i == j:
                            parts[k][i + j].append((u[i], v[j], (cu[i], cv[j])))
                        elif i < j:
                            parts[k][i + j].append((u[i], g.twice(u[j]), (cu[i], plus(cu[j], cu[j]))))
        return parts

    def product(self, g, terms, start, tag, q=None):
        n = [0]
        def K():
            n[0] += 1
            return g.unknown([(tag, "k%d" % n[0], l) for l in range(self.lanes)])
        def on(half, acc, group):
            for u, v, caps in group:
                acc = g.mad(half, acc, u, v, caps)
            return acc
        Z = g.zero()
        asked = [0]
        def choose(make):
            asked[0] += 1
            return g.choose((tag, asked[0]), make)
        small = lambda h: choose(lambda: self.m16 and all(x is ANY or (not x.k and x.lo >= 0 and x.hi < 2**48) for x in h.r))

        def join(acc, low, high, site):
            """acc + L + 16 H; acc None: a free constant"""
            if not high:
                return on("lo", acc or K(), low)
            h = on("hi", Z, high)
            if site in self.extra:
                h = on("hi", K(), high) if not small(h) or choose(lambda: min([2**48 - x.hi for x in h.r if x is not ANY], default=0) > 2**44) else h
                if small(on("hi", Z, high)):
                    return g.scaled(on("lo", acc or K(), low), h, 16)
            if small(h):
                return g.scaled(on("lo", acc or K(), low), h, 16)
            if acc is None and (not low or self.merge == "chain" or site in self.chained):
                return on("lo", g.sll(on("hi", K(), high), 4), low)
            return g.add(on("lo", acc or K(), low), g.sll(h, 4))
        down20 = lambda h, s: g.srl(wrap(g, h, (tag, s)), 20)

        def down20k(h, s):
            """h >> 20 with a small free constant above it"""
            top, h = g.unknown([(tag, s + "top", l) for l in range(self.lanes)], 1, -2**12, 2**12), wrap(g, h, (tag, s))
            def f(l, x, t):
                g.need(x, 0, M64, s)
                return x.down(20).plus(t.times(2**44))
            return g.new("shrd", g.each(f, (h, top), None, None), (h, top), imm=20)
        cut = self.kara and (self.ksq or any(a is not b for a, b, _, _ in terms))
        P = self.pairs(g, terms, cut)
        if cut:
            P0, P1, P2 = P
            h7, h6, h5, h4 = (join(None, P2[m] if m < 7 else [], P2[m - 1], "h%d" % m) for m in (7, 6, 5, 4))
            d7, d6 = g.sub(h5, h7), g.sub(h4, h6)
            G3 = on("hi", K(), P1[6])
            h37 = on("lo", g.sll(g.sub(on("hi", G3, P2[2]), on("hi", Z, P0[6])), 4), P2[3])                  # h3 + h7
            h3 = g.sub(h37, h7)
            f3 = join(h3, P0[3], P0[2], "f3")
            c7 = g.sub(on("lo", g.add(g.sll(on("hi", G3, P1[2]), 4), h5), P1[3]), f3)
            G2, L2 = on("hi", down20(h7, "w7"), P1[5]), on("lo", K(), P1[6])
            h26 = g.sub(on("lo", L2, P2[2]), on("lo", g.sll(g.sub(on("hi", K() if "t2" in self.extra else Z, P0[5]), on("hi", G2, P2[1])), 4), P0[6]))   # h2 + h6
            h2 = g.sub(h26, h6)
            f2 = join(h2, P0[2], P0[1], "f2")
            c6 = g.sub(on("lo", g.add(g.add(on("lo", L2, P1[2][:1]), g.sll(on("hi", G2, P1[1]), 4)), h4), P1[2][1:]), f2)
            G1 = g.times_low(on("lo", g.sll(on("hi", down20(h6, "w6"), P1[4]), 4), P1[5]), h7, 32)             # less h7
            h1 = g.sub(join(G1, P2[1], P2[0], "g1"), join(d7, P0[5], P0[4], "t1"))
            c1 = join(h1, P0[1], P0[0], "f1")
            c5 = g.sub(join(g.add(G1, h37), P1[1], P1[0], "c5"), c1)
            G0 = on("lo", g.times_low(g.sll(on("hi", K(), P1[3]), 4), h6, 32), P1[4])                       # less h6
            if q:
                G0 = g.add(G0, q(c7, d7))
            h0 = g.sub(on("lo", G0, P2[0]), join(d6, P0[4], P0[3], "t0"))
            c0 = on("lo", h0, P0[0])
            c4 = g.sub(g.add(G0, on("lo", h26, P1[0])), c0)
            w = [c0, c1, f2, g.add(h1, f3), c4, c5, c6, c7, h0, h1, h2, g.sub(h1, h3), g.sub(h2, h4), g.sub(h3, h5), d6, d7]
        else:
            S = P[0] + [[]]
            h = [None] * 8
            for j in (7, 6, 5, 4, 3):
                h[j] = join(None, S[8 + j], S[7 + j], "h%d" % j)
            top = g.sll(on("hi", down20k(h[7], "w7") if self.merge == "chain" or "h2" in self.chained else down20(h[7], "w7"), S[9]), 4)
            h[2] = on("lo", top, S[10]) if self.merge == "chain" or "h2" in self.chained else g.add(on("lo", K(), S[10]), top)
            h[1] = g.add(on("lo", g.times_low(h[7], h[7], 32), S[9]), g.sll(on("hi", down20k(h[6], "w6"), S[8]), 4))
            h[0] = g.add(on("lo", g.times_low(h[6], h[6], 32), S[8]), g.sll(on("hi", K(), S[7]), 4))
            c = [None] * 8
            def column(j, first, second):
                c = join(first, S[j], S[j - 1], "c%d" % j)
                return c if second is None else g.add(c, second)
            for j in range(7, 2, -1):
                c[j] = column(j, h[j], h[j - 2])
            d = {j: g.sub(h[j - 2], h[j]) for j in range(3, 8)}
            if q:
                h[0] = g.add(h[0], q(c[7], d[7]))
            c[2], c[1], c[0] = column(2, h[2], None), column(1, h[1], None), on("lo", h[0], S[0])
            w = c + h[:3] + [d[j] for j in range(3, 8)]
        for sign, s in start:
            w = [x if y is None else g.add(x, y) if sign > 0 else g.sub(x, y) for x, y in zip(w, s)]
        return w

    # ---- carries
    def v(self, g, c, tag, j, plus=None, minus=None):
        v = srlb(g, wrap(g, c, (tag, "c%d" % j)), 4) if self.bytes else g.sra(c, 32)
        if plus is not None:
            v = g.add(v, plus)
        return v if minus is None else g.sub(v, minus)

    def out(self, g, v, tag, j, raised):
        """v >> 16, which goes to limb j + 1, raised by a multiple of 2^48 in the lanes named."""
        v = wrap(g, v, (tag, "v%d" % j))
        if raised and g.is_zero(self.lift(g, tag, j + 1, raised, U if self.raise_by != "shrd" else 1)):
            raised = None
        if not raised or self.raise_by == "add":
            o = srlb(g, v, 2) if self.bytes else g.srl(v, 16)
            return o if not raised else g.add(o, self.lift(g, tag, j + 1, raised, U))
        if self.raise_by == "shrd":
            if raised is not True and None not in raised and min(raised) < 0:       # the top 16 bits count modulo 2^64
                o = g.shrd(v, g.const([r % 2**16 for r in raised]), 16)
                return g.narrow_to(o, [x if x is ANY or r >= 0 else x.plus(g.word(-2**64)) for x, r in zip(o.r, raised)])
            return g.shrd(v, self.lift(g, tag, j + 1, raised, 1), 16)
        return srlb(g, v, 2, self.lift(g, tag, j + 1, raised, U))

    def lift(self, g, tag, j, raised, unit):
        """raised: True (unknowns in all lanes), or for each lane a number of units, None for an unknown; negative numbers count modulo 2^64."""
        raised = [None] * self.lanes if raised is True else raised
        if all(r is not None for r in raised):
            return g.const([r * unit for r in raised])
        return g.unknown([(tag, "raise%d" % j, l) for l in range(self.lanes)], unit, 0, 15 * unit, True)

    def nothing(self, g, tag, slots):
        """A multiple of p with all limbs positive."""
        pl = [U + 2**32 - 1, U - 1, U - 2**32 - 2] + [U - 1] * 5
        return [g.linear([{(tag, "m", l): pl[f]} if l in slots else {} for l in range(self.lanes)], (0, 15)) for f in range(8)]

    def carry(self, g, w, tag, raised=True, done=None, settle=False):
        c, (h0, h1, h2), d = list(w[:8]), w[8:11], [None] * 3 + list(w[11:])
        v = [None] * 8
        if done is None:
            v[7] = self.v(g, c[7], tag, 7, d[7])
            q = self.out(g, v[7], tag, 7, None)
            c[0], h0 = g.add(c[0], q), q if h0 is None else g.add(h0, q)
        else:
            v[7] = done
        c[2] = g.add(c[2], h0)
        v[0], v[1], v[2] = self.v(g, c[0], tag, 0, None, h0), self.v(g, c[1], tag, 1, None, h1), self.v(g, c[2], tag, 2, h0, h2)
        for j in range(3, 7):
            v[j] = self.v(g, c[j], tag, j, d[j])
        limbs = [g.bytes2(c[j], v[j], 4, 2) for j in range(8)]
        first = self.lift(g, tag, 0, raised, U) if raised else None
        out = [limbs[0] if g.is_zero(first) else g.add(limbs[0], first)]
        out += [g.add(limbs[j], self.out(g, v[j - 1], tag, j - 1, raised)) for j in range(1, 8)]
        return g.settle(out, self.weights(), tag) if settle else out

    def round(self, g, terms, tag, raised=None, start=()):
        """A product and its carry, one after the other."""
        if not self.early or start:
            return self.carry(g, self.product(g, terms, list(start), tag), tag, raised, None, True)
        keep = []
        def q(c7, d7):
            keep.append(self.v(g, c7, tag, 7, d7))
            return self.out(g, keep[0], tag, 7, None)
        return self.carry(g, self.product(g, terms, [], tag, q), tag, raised, keep[0], True)


class Ifma384Columns(Ifma384Lanes):
    """The same with wide vectors of eight columns, so that sums of uncarried values cost half: 2^32 d goes in by the multiplier, its low 20 bits to the
    column and d >> 20 to the high sum of the next, and a carry is a shift, a mask and an addition. A result that is only carried (alone) keeps the
    cut on byte borders, for the kinds named in cut: m products, s squares."""
    two_forms, masks = True, 1

    def __init__(self, lanes=4, vertical=False, cut="m", **options):
        super().__init__(lanes, vertical, **options)
        self.cut, self.wpos = cut, self.wpos[:8]
        self.name = self.name.replace("-k", f"8{cut}-k", 1)

    def product(self, g, terms, start, tag, alone=False):
        Y, squares = 2**32, all(a is b for a, b, _, _ in terms)
        more = lambda j: [w[j] if s > 0 else ("-", w[j]) for s, w in start if not g.is_zero(w[j])]
        if alone and "ms"[squares] in self.cut:
            w = super().product(g, terms, [(s, list(w) + [None] * 8) for s, w in start], tag)
            c = [g.narrow_to(x, x.r) for x in w[:8]]
            g.memo["sixteen", tuple(map(id, c))] = c, w
            return c
        K = lambda *name: g.unknown([(tag, name, l) for l in range(self.lanes)])
        if self.kara and (self.ksq or not squares):
            w = super().product(g, terms, [], tag, lambda c7, d7: g.sll(g.sra(d7, 20, "wide"), 4))
            c, h = w[:8], w[8:11]
            c[2] = g.add(c[2], h[0])
            d = [g.sub(K("d", 0), h[0]), g.sub(K("d", 1), h[1]), g.sub(h[0], h[2])] + w[11:]
            c = [g.times_low(g.total([x] + more(j)), d[j], 32) for j, x in enumerate(c)]
            return c[:1] + [g.scaled(c[j], g.srl(d[j - 1], 20, "wide"), 16) for j in range(1, 8)]
        S = self.pairs(g, terms, False)[0]
        lo, hi = ([[(half,) + t for t in col] for col in S] for half in ("lo", "hi"))

        def join(j, first, before):
            """column j from first, and 16 times the high halves of column j - 1 on top of before"""
            plain = g.total(hi[j - 1])
            small = g.choose((tag, "small", j), lambda: self.m16 and j != 8 and all(x is ANY or x.hi < 2**48 - 2**44 * bool(before) for x in plain.r))
            if not first and not before and not small and self.merge == "chain":
                return g.total([g.sll(g.total([K("hi", j)] + hi[j - 1]), 4)] + lo[j])
            h, low = g.total(before + hi[j - 1]) if before else plain, g.total((first or [K("lo", j)]) + lo[j])
            return g.scaled(low, h, 16) if small else g.add(low, g.sll(h, 4))
        h = {j: join(8 + j, [], []) for j in (6, 5, 4, 3)}
        x = g.total([K("hi", 15)] + hi[14])         # h_7 = 16 x
        if g.choose((tag, "top"), lambda: all(r is ANY or r.hi < 2**48 - 2**40 for r in x.r)):
            for r in x.r:
                if r is not ANY:
                    g.need(r, 1, 2**48 - 1, "wide")
            t = x, g.const([16 + 16 * Y]), (2**48, 16 + 16 * Y)
            lo[9].append(("lo",) + t), hi[9].append(("hi",) + t)
            c7 = g.scaled(h[5], x, 16)
            d7 = g.new("madlo", g.each(lambda l, a, b: a.plus(b, -16).plus(g.word(2**52)), (h[5], x), None, None), (h[5], x, g.const([2**52 - 16])))
            h[2], h[1] = join(10, [], []), join(9, [], [g.sra(h[6], 20, "wide")])
            h[2] = g.narrow_to(h[2], g.each(lambda l, a, b: a.plus(Rng(0, 0, None, {s: c * (16 + 16 * Y) >> 48 for s, c in b.e.items()})), (h[2], x), None, None))   # the constant in x
        else:
            h7 = g.sll(x, 4)
            c7, d7 = g.add(h[5], h7), g.sub(h[5], h7)
            h[2], h[1] = join(10, [], [g.sra(h7, 20, "wide")]), join(9, [g.times_low(h7, h7, 32)], [g.sra(h[6], 20, "wide")])
        top = g.unknown([(tag, "top", l) for l in range(self.lanes)], 1, 0, 2**14)
        h[0] = join(8, [g.times_low(h[6], h[6], 32)], [g.shrd(d7, top, 20, "wide")])
        d = [g.sub(K("d", 0), h[0]), g.sub(K("d", 1), h[1])] + [g.sub(h[j - 2], h[j]) for j in range(2, 7)] + [d7]
        first = [h[0], h[1]] + [g.add(h[j - 2], h[j]) for j in range(2, 7)] + [c7]
        first = [g.times_low(g.total([x] + more(j)), d[j], 32) for j, x in enumerate(first)]
        return [g.total([first[0]] + lo[0])] + [join(j, [first[j]], [g.sra(d[j - 1], 20, "wide")]) for j in range(1, 8)]

    def carry(self, g, w, tag):
        both = g.memo.get(("sixteen", tuple(map(id, w))))
        if both:
            return super().carry(g, both[1], tag)
        g.rooms[tag] = 2**13, (0, 2**16)
        if g.choose((tag, "bare"), lambda: all(r is ANY or (r.hi < 2**52 and set(r.k) <= g.outer) for x in w if x for r in x.r)):     # a sum of carried values has no constants yet
            w = [g.add(x, g.unknown([(tag, ("k", j), l) for l in range(self.lanes)])) for j, x in enumerate(w)]
        c = [wrap(g, x or g.zero(), (tag, "c%d" % j), (-2**65, 2**66)) for j, x in enumerate(w)]
        c[0], c[2] = self.top(g, c)
        up = [self.lift(g, tag, j, True, U) for j in range(8)]
        low = [g.low(x, 48, None if g.is_zero(t) else t) for x, t in zip(c, up)]
        return low[:1] + [g.add(low[j], self.over(g, c[j - 1])) for j in range(1, 8)]

    def top(self, g, c):
        """The columns 0 and 2 with what leaves column 7"""
        u, Y = self.over(g, c[7]), 2**32            # at least 1, so that 2^52 - (y - 1) u is what the multiplier gives
        for r in u.r:
            if r is not ANY:
                g.need(r, 1, 2**19, "wide")
        return g.new("madlo", g.each(lambda l, a, b: a.plus(b, 1 - Y).plus(g.word(2**52)), (c[0], u), None, None), (c[0], u, g.const([2**52 - Y + 1]))), g.scaled(c[2], u, Y + 1)

    def over(self, g, c): return srlb(g, c, 6, why="wide") if self.bytes else g.srl(c, 48, "wide")
