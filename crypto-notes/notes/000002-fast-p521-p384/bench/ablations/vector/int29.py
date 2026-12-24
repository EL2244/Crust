"""P-521 by signed 32-bit multiplications, one element a lane: eighteen limbs at bits 29 i, x = 2^29, x^18 = 2. A wide vector has a column a register.

mult: "tower" (i = T + 3z + 6w: Karatsuba over T, its transpose over z, leaves of 3 by 3; 162 multiplications), "blocks" (three blocks of six; 216) or
"school" (324). Squarings split into even and odd limbs (135). packed: two limbs a lane, so that sums and moves take nine registers; the upper limb comes by a
load or a shuffle (upper: "dup", "load", "shuffle", "shift"). Carries ripple along chains side by side; exact adds a step, after which a limb is at most 1
beyond its 29 bits, and the tower takes sums of two elements. pack: the upper limb moves up by a shift ("sll"), a shuffle ("dup") or a store and a load ("mem"). double: wrapped terms of a leaf take a doubled factor where it has room. evex: 32 registers and masks."""
from engine import Engine, P521
from ssa import ANY, Rng, Two, M64

N, W, H = 18, 29, 2**28
PARTS = [(0,), (1,), (2,), (0, 2), (1, 2), (0, 1)]


class Int29Lanes(Engine):
    p, signed, passes, tight, mad_in = P521, True, True, True, ("wide",)
    mul_class, room = "mulu", 0

    def __init__(self, lanes=4, vertical=False, mult="tower", packed=True, upper="dup", chains=2, exact=True, double=False, evex=False, pack="sll"):
        self.lanes = self.slots = lanes
        if vertical:
            self.slots, self.copies = 1, lanes
        self.isa = "avx2" if lanes == 4 and not evex else "avx512f"
        self.mult, self.packed, self.upper, self.chains, self.exact, self.double, self.how_pack = mult, packed, upper, chains, exact, double, pack
        self.near = "dup" if upper in ("dup", "load") else "shuffle"
        self.pairs = ([(i, None) for i in range(N)] if not packed else [(2 * v, 2 * v + 1) for v in range(9)] if mult != "tower" else
                      [(3 * m, 3 * m + 1) for m in range(6)] + [(2 + 6 * w, 5 + 6 * w) for w in range(3)])
        self.pos, self.width = [[W * a] * lanes for a, _ in self.pairs], [[W] * lanes for _ in self.pairs]
        self.wpos = [[2**(W * i)] * lanes for i in range(N)]
        self.slack = 2.0**-30 if exact else 2.0**-21
        self.mad, self.cheap_narrow, self.masks = packed, packed, int(packed and self.isa != "avx2")
        self.into_wide = self.unpacking()
        self.name = (f"p521-int{64 * lanes}{'e' * evex}-{'vertical' if vertical else 'lanes'}18-{mult}{'-packed-' + upper if packed else ''}-c{chains}{'x' * exact}{'d' * double}"
                     + ("" if pack == "sll" else "-" + pack))
        if self.isa == "avx2":
            from emit import perm2_form
            self.perm2_ok = lambda idx: perm2_form(lanes, "avx2", self.move(idx)) is not None

    def unpacking(self): return dict(mulu=self.nwide, alu=self.nreg, **{dict(dup="loadw", load="load", shuffle="shufd", shift="shift")[self.upper]: self.nreg}) if self.packed else {}

    def most(self, role):
        m = {"tower": dict(a=4, b=6, s=4), "blocks": dict(a=2, b=6, s=4), "school": dict(a=1, b=2, s=4)}[self.mult][role]
        return [[2**31 // m + 2**10] * self.lanes for _ in self.pairs]

    def judge(self, ops, sc, planner):
        """Sizes of the factors in units of 2^29, and how far they are too large."""
        rough = {planner.ageless(u) for s in sc["steps"] if s[0] == "carry" and not sc["vecs"][s[2]].wide and self.packed for u in sc["have"][s[3]] if u is not None}
        size, bad = {}, 0
        for r, side, j, f, role in ops:
            size[r, side, j] = x = sum(abs(c) * (0.5 + 2.0**-16 * (u in rough or not self.exact)) for u, c in f)
            if role == "s":
                size[r, 1, j] = x
            over = x / planner.most[role] - 1
            bad += max(over, 0.1) if over > 0 else 0
        return size, bad + sum(max(0, x / 31.8 - 1) for x in self.wide_sizes(size, sc, planner, lambda a, b, square: 34.6 * a * b))

    # ---- limbs in registers
    def first_range(self, r, l, wide): return Rng(0, 2**56) if wide else Two(Rng(-H, H - 1), Rng(-H, H - 1)) if self.packed else Rng(-H, H - 1)
    def input_range(self, g, key, r): return [self.first_range(r, l, False) for l in range(self.lanes)]
    def is_limb(self, place): return True
    def within(self, x, q): return q.holds(x) if isinstance(q, Two) else Engine.within(self, x, q)
    def hi(self, g, v): return g.upper(v, self.upper)

    def limbs(self, g, a):
        """Each limb in the low halves of a register."""
        out = [None] * self.nwide
        for v, (i, j) in zip(a, self.pairs):
            out[i] = v
            if j is not None:
                out[j] = self.hi(g, v)
        return out

    def apart(self, ranges):
        out = [None] * self.nwide
        for q, (i, j) in zip(ranges, self.pairs):
            out[i] = [x.a if isinstance(x, Two) else x for x in q]
            if j is not None:
                out[j] = [x.b if isinstance(x, Two) else x for x in q]
        return out

    def plain(self): return type(self)(self.lanes, self.copies > 1, packed=False)

    def decode(self, regs, ranges, wide=False):
        if wide or not self.packed:
            return Engine.decode(self, regs, ranges, wide)
        words, q = [None] * self.nwide, self.apart(ranges)
        for v, (i, j) in zip(regs, self.pairs):
            for k, s in ((i, 0), (j, 32)):
                words[k] = [0 if r is ANY else r.lo + ((x >> s) - r.lo) % 2**32 for x, r in zip(v, q[k])]
        return self.plain().decode(words, q)

    def encode(self, values, ranges, wide=False, edge=0.0):
        if wide or not self.packed:
            return Engine.encode(self, values, ranges, wide, edge)
        w = self.plain().encode(values, self.apart(ranges), False, edge)
        return [[x % 2**32 | y % 2**32 << 32 for x, y in zip(w[i], w[j])] for i, j in self.pairs]

    def widen(self, a, g=None): return list(a) if not self.packed else self.times_into(g, [None] * self.nwide, a, [1] * self.lanes)

    def times_into(self, g, acc, b, c):
        b = [x or g.zero() for x in b]
        k = g.const(c)
        return [x if g.is_zero(y) else self.plus(g, x, g.muld(y, k), 1, None) for x, y in zip(acc, self.limbs(g, b) if not all(map(g.is_zero, b)) else [None] * self.nwide)]

    # ---- products
    def columns(self, a, b, square):
        """The ranges of the columns of the plain product, which all the splits compute."""
        a, b = self.apart([v.r for v in a]), self.apart([v.r for v in b])
        out = [[ANY] * self.lanes for _ in range(N)]
        for l in range(self.lanes):
            if not any(x[l] is ANY for x in a + b):
                for k in range(N):
                    lo = hi = 0
                    for i in range(N):
                        x, y, f = a[i][l], b[(k - i) % N][l], 1 + (i > k)
                        c = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi]
                        lo, hi = lo + f * (0 if square and (2 * i - k) % N == 0 and x.lo <= 0 <= x.hi else min(c)), hi + f * max(c)
                    out[k][l] = Rng(lo, hi)
        return out

    @staticmethod
    def total(g, terms):
        terms = [t for t in terms if t is not None]
        while len(terms) > 1:
            terms = [g.add(*terms[i:i + 2]) if i + 1 < len(terms) else terms[i] for i in range(0, len(terms), 2)]
        return terms[0]

    @staticmethod
    def sums(g, terms, signed=True):
        """Sums of products, (key, x, y) in the order in which they are to be made."""
        out = {}
        for k, x, y in terms:
            m = g.muld(x, y, signed)
            out[k] = g.add(out[k], m) if k in out else m
        return out

    def forms(self, g, a, make):
        """make(X0, X1): three lists of three registers. Gives them for each part: A0, A1, A2 and their differences, each in low halves,
        with a function that doubles one."""
        flat = lambda f: [x for row in f for x in row]
        if not self.packed:
            F = [flat(make(*([a[T + 3 * z + 6 * w] for w in range(3)] for z in (0, 1)))) for T in range(3)]
            F += [[g.sub(x, y) for x, y in zip(F[s], F[t])] for s, t in PARTS[3:]]
            return [[(x, lambda x=x: g.twice(x)) for x in f] for f in F]
        U = flat(make(*([a[z + 2 * w] for w in range(3)] for z in (0, 1))))
        V = flat(make([g.lower(a[6 + w], self.near) for w in range(3)], [g.upper(a[6 + w], self.near) for w in range(3)]))
        D = [g.sub(x, y) for x, y in zip(U, V)]
        low = lambda f: [(x, lambda x=x: g.twice(x)) for x in f]
        high = lambda f: [(self.hi(g, x), lambda x=x: self.hi(g, g.twice(x))) for x in f]
        return [low(U), high(U), low(V), low(D), high(D), low([g.sub(x, self.hi(g, x)) for x in U])]

    def tower(self, g, pairs, K, tag):
        fits = lambda v: all(x is ANY or max(-q.lo, q.hi + 1) <= 2**30 for x in v.r for q in ([y for y in (x.a, x.b) if y is not ANY] if isinstance(x, Two) else [x]))
        leaves = [[] for _ in range(18)]
        for t, (a, b) in enumerate(pairs):
            X = self.forms(g, a, lambda x0, x1: [[g.sub(u, v) for u, v in zip(x0, x1)], x0, x1])
            Y = self.forms(g, b, lambda y0, y1: [y0, [g.add(u, v) for u, v in zip(y0, y1)], [g.add(u, v) for u, v in zip(y0, [g.twice(y1[2])] + y1[:2])]])
            for n in range(18):
                x, y = X[n // 3][3 * (n % 3):][:3], Y[n // 3][3 * (n % 3):][:3]
                side = g.choose((tag, t, n), lambda: self.double and n // 3 not in (2, 5) and next((s for s, f in ((2, y), (1, x)) if fits(f[1][0]) and fits(f[2][0])), 0))
                for i in range(3):
                    for j in range(3):
                        wrap = i + j >= 3 and side
                        leaves[n].append((i + j - 3 * bool(wrap), x[i][1]() if wrap == 1 else x[i][0], y[j][1]() if wrap == 2 else y[j][0]))

        def leaf(n):
            s = self.sums(g, leaves[n])
            return [g.add(s[k], g.twice(s[k + 3])) if k + 3 in s else s[k] for k in range(3)]
        P = []
        for n in range(6):
            d, f, e = map(leaf, range(3 * n, 3 * n + 3))            # c0 = (X0 - X1) Y0 + X1 (Y0 + w Y1), c1 = X0 (Y0 + Y1) - (X0 - X1) Y0
            P.append([c for k in range(3) for c in (g.add(d[k], e[k]), g.sub(f[k], d[k]))])
        if K:
            P[0] = [g.add(x, K) for x in P[0]]
        cross = lambda s, t: [g.sub(g.add(x, y), z) for x, y, z in zip(P[s], P[t], P[PARTS.index((s, t))])]
        times_z = lambda x: [g.twice(x[5])] + x[:5]
        C = [list(map(g.add, P[0], times_z(cross(1, 2)))), list(map(g.add, cross(0, 1), times_z(P[2]))), list(map(g.add, cross(0, 2), P[1]))]
        return [C[i % 3][i // 3] for i in range(N)]

    def toeplitz(self, g, pairs, K):
        step = 2 if self.packed else 1
        sums = [[[] for _ in range(6)] for _ in range(6)]
        cols = [[] for _ in range(N)]
        for a, b in pairs:
            reg = lambda l: b[l // step] if l >= 0 else g.twice(b[(l + N) // step])
            half = lambda v, l: self.hi(g, v) if l % step else v
            t = lambda l: half(reg(l), l)
            if self.mult == "school":
                x = self.limbs(g, a)
                for k in range(N):
                    cols[k] += [(0, t(k - j), x[j]) for j in range(N)]
                continue
            two = lambda l: g.add(reg(l), reg(l + 6))
            three = lambda l: half(g.add(two(l - 6), reg(l + 6)) if l < 0 else g.add(reg(l - 6), two(l)), l)
            x = lambda s, j: half(a[(6 * s + j) // step], j)
            d = lambda s, u, j: half(g.sub(a[(6 * s + j) // step], a[(6 * u + j) // step]), j)
            for n, (m, e, v) in enumerate(((t, 0, lambda j: d(0, 2, j)), (t, -1, lambda j: d(1, 2, j)), (t, 1, lambda j: d(0, 1, j)),
                                           (three, -1, lambda j: x(2, j)), (three, 0, lambda j: x(1, j)), (three, 1, lambda j: x(0, j)))):
                for i in range(6):
                    sums[n][i] += [(0, m(6 * e + i - j), v(j)) for j in range(6)]
        if self.mult == "school":
            return [self.total(g, [self.sums(g, c)[0], K]) for c in cols]
        u, v, w, c0, c1, c2 = ([self.total(g, [self.sums(g, s)[0]] + [K] * (n > 2)) for s in row] for n, row in enumerate(sums))
        return ([g.add(g.add(x, y), z) for x, y, z in zip(c0, u, v)] + [g.sub(g.add(x, y), z) for x, y, z in zip(c1, w, v)] + [g.sub(g.sub(x, y), z) for x, y, z in zip(c2, w, u)])

    def squares(self, g, As, K):
        """a = e + x o, y = x^2: a^2 = e^2 + y o^2 + x (e^2 + o^2 - (e - o)^2)"""
        part = [[([], []) for _ in range(9)] for _ in range(3)]
        for a in As:
            x, x2 = self.limbs(g, a), self.limbs(g, [g.twice(v) for v in a])
            turned = self.packed and self.mult == "tower"
            if turned:                              # (2,5) - (3,4) = (2 - 3, 5 - 4): every third difference has the other sign
                s, s2 = [None] * 9, [None] * 9
                for w in range(3):
                    s[3 * w], m = g.sub(x[6 * w], x[6 * w + 1]), g.sub(a[6 + w], a[2 * w + 1])
                    s2[3 * w], s[3 * w + 1], s[3 * w + 2], s2[3 * w + 1], s2[3 * w + 2] = g.twice(s[3 * w]), m, self.hi(g, m), g.twice(m), self.hi(g, g.twice(m))
            else:
                s = [g.sub(x[2 * k], x[2 * k + 1]) for k in range(9)]
                s2 = [g.twice(v) for v in s]
            for n, (u, u2) in enumerate(((x[0::2], x2[0::2]), (x[1::2], x2[1::2]), (s, s2))):
                for i in range(9):
                    for j in range(i, 9):
                        part[n][(i + j) % 9][n == 2 and turned and (i % 3 == 2) != (j % 3 == 2)].append((0, u[i] if i == j else u2[i], u2[j] if i + j >= 9 else u[j]))
        ee, oo = ([self.total(g, [self.sums(g, c[0])[0], k]) for c in row] for row, k in zip(part, (K, None)))
        c = [None] * N
        c[1::2] = [g.sub(self.total(g, [x, y, self.sums(g, d[1]).get(0)]), self.sums(g, d[0])[0]) for x, y, d in zip(ee, oo, part[2])]
        c[0::2] = map(g.add, ee, [g.twice(oo[8])] + oo[:8])
        return c

    def product(self, g, terms, start, tag):
        L, g.reach = range(self.lanes), 4090
        K = F = None
        if tag not in g.idle:                       # one constant for all columns, and a small one that makes their sum vanish
            K, F = (g.unknown([(tag, s, l) for l in L]) for s in "KF")
            for x in F.r:
                g.need(x, -2**40, 2**40, "wide")
            K, F = (None if g.is_zero(x) else x for x in (K, F))
        pairs, As = [(a, b) for a, b, _, _ in terms if a is not b], [a for a, b, _, _ in terms if a is b]
        parts = [self.tower(g, pairs, K, tag) if self.mult == "tower" else self.toeplitz(g, pairs, K)] if pairs else []
        parts += [self.squares(g, As, None if pairs else K)] if As else []
        true = [self.columns(a, b, a is b) for a, b, _, _ in terms]
        out = []
        for k in range(N):
            c = self.total(g, [p[k] for p in parts])
            r = []
            for l in L:
                x = ANY if any(t[k][l] is ANY for t in true) else Rng(sum(t[k][l].lo for t in true), sum(t[k][l].hi for t in true))
                r.append(x if x is ANY or K is None else x.plus(K.r[l]))
            c = g.narrow_to(c, r)
            c.op.dst.r = r
            c = self.total(g, [c, F if k == 0 else None] + [w[k] for s, w in start if s > 0 and not g.is_zero(w[k])])
            for s, w in start:
                c = g.sub(c, w[k]) if s < 0 and not g.is_zero(w[k]) else c
            out.append(c)
        return out

    def carry_narrow(self, g, a, tag):
        """Each limb gives what it has beyond 29 bits to the next, all at once."""
        if not self.packed:
            return self.carry(g, a, tag)
        bits = lambda i: W - (i == N - 1)
        a = [g.add(v, g.const2(H, H)) for v in a]
        over = [g.srad(v, bits(i), bits(j)) for v, (i, j) in zip(a, self.pairs)]
        at = {k: (r, h) for r, pair in enumerate(self.pairs) for h, k in enumerate(pair)}
        out = []
        for v, (i, j) in zip(a, self.pairs):
            (r, h), (s, k) = at[(i - 1) % N], at[j - 1]
            lo = self.hi(g, over[r]) if h else over[r]
            up = g.pack(lo, over[s], self.how_pack) if not k else g.new("blendd", [ANY if x is ANY or y is ANY else Two(x.a, y.b) for x, y in zip(lo.r, over[s].r)], (lo, over[s]))
            out.append(g.add(g.sub(g.low2(v, bits(i), bits(j)), g.const2(H, H)), up))
        return out

    def carry(self, g, w, tag):
        c, bits = [x or g.zero() for x in w], [W] * 17 + [W - 1]
        firm = lambda v, n: g.narrow_to(v, [x if x is ANY or not x.k else Rng(0, 2**(64 - n) - 1, None, x.e) for x in v.r])
        bare = lambda: [l for l in range(self.lanes) if c[1].r[l] is not ANY and (tag in g.helped or not c[1].r[l].k)]
        bare = g.choose((tag, "bare"), bare) if not g.lenient or g.known is not None else []
        if bare:                                    # slots that no product has entered get their constants here
            K, F = (g.unknown([(tag, s, l) if l in bare else None for l in range(self.lanes)]) for s in "KF")
            for x in F.r:
                g.need(x, -2**40, 2**40, "wide")
            c = [g.add(v, K) for v in [g.add(c[0], F)] + c[1:]]
        n = N // self.chains
        ends = [(s - 1) % N for s in range(0, N, n)]
        if self.exact:                              # the ends of the chains give first what they have by themselves
            over = {i: firm(g.srl(c[i], bits[i], "wide"), bits[i]) for i in ends}
            for i in ends:
                c[i] = g.low(c[i], bits[i])
            for i in ends:
                c[(i + 1) % N] = g.add(c[(i + 1) % N], over[i])
        for i in range(N):
            if i not in ends:
                up = g.srl(c[i], bits[i], "wide")
                c[i + 1] = g.add(c[i + 1], firm(up, bits[i]) if self.exact and i + 1 in ends else up)
        cut = set(range(N))                         # limbs that are still to be masked
        for i in ends:
            s = (i + 1) % N
            c[s] = g.add(g.low(c[s], W), firm(g.srl(c[i], bits[i], "wide"), bits[i]))
            c[s + 1] = g.add(g.low(c[s + 1], W), g.srl(c[s], W, "wide"))
            cut.discard(s + 1)
        g.settle([g.narrow_to(v, [x if x is ANY else (Rng(0, 0) if i in cut else x).plus(g.word(-H)) for x in v.r]) for i, v in enumerate(c)],
                 [[(i, l, 2**(W * i)) for i in range(N)] for l in range(self.lanes)], tag)
        c = [g.narrow_to(v, [x if x is ANY else Rng(x.lo, x.hi, x.k) for x in v.r]) for v in c]
        if not self.packed:
            out = [g.sub(g.low(v, bits[i]) if i in cut else v, g.const([H])) for i, v in enumerate(c)]
            return [g.narrow_to(v, [x if x is ANY else Rng(x.lo, x.hi) for x in v.r]) for v in out]
        out = []
        for i, j in self.pairs:
            v = g.pack(c[i], c[j], self.how_pack)
            v = g.low2(v, *(bits[k] if k in cut else 32 for k in (i, j))) if cut & {i, j} else v
            out.append(g.sub(v, g.const2(H, H)))
        return out
