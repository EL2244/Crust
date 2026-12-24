"""Double-precision floating point with two lanes an element, for chains of dependent multiplications: four elements at 512 bits.

P-384: register m holds limb 2m and 2^48 times limb 2m + 1. A register of a times a limb of b gives two neighbouring columns. Those that begin at an odd column
come first: their low parts have the unit of the high parts of the columns below, and start those sums; their high parts join the low parts above by a
fused product with 2^-96. One level of Karatsuba, as (1 - x^4)(P - x^4 R) + x^4 M; then integers, and the fold on byte borders of ifma384.py, with the
moves across lanes by vpalignr. Larger factors round in a higher binade and pay for shifts.

P-521: an element is a0 + a1 y with y = 2^261, y^2 = 2, a half in each lane; six limbs at bits 0, 44, 87, 131, 174, 218, in blocks of two, the second limb of a block
times 2^44. Three half products (Karatsuba): two side by side, the third spread over both lanes; each from six products of blocks. raw: see fma384.py."""
from fractions import Fraction
import circuit
import emit
import fp
import ssa
from doubles import C52, Doubles, down, placed, unsigned, up32, wrap
from engine import P384, P521
from fma384 import plus
from ssa import ANY, M64, Rng

X, F2 = 2**48, Fraction(2)


def across(g, low, high, top=None):
    """(odd lane of low, even lane of high) >> 16, under the top 16 bits of the constant top; None: 0"""
    def f(l):
        v = (high, low)[l % 2 == 0]
        x = Rng(0, 0) if v is None else v.r[l ^ 1]
        if x is not ANY:
            g.need(x, 0, M64, "wide carry")
        return x if x is ANY else x.down(16).plus(top.r[l]) if top else x.down(16)
    return g.new("alignr", [f(l) for l in range(g.lanes)], (low or g.zero(), high or g.zero()) + (top,) * bool(top), mask=("bytes", 0x3f))


def _alignr(w, op, i):
    low, high = w.get(op.src[0], True), w.get(op.src[1])
    d = w.over(op.src[2], i) if len(op.src) > 2 else w.r()
    w.put(f"vpalignr $10, {low}, {high}, {d}{w.mask(op.mask)}" + "{z}" * (len(op.src) < 3))
    return d


ssa.EXTRA["alignr"] = lambda op, a: [a[l % 2][l ^ 1] >> 16 | (a[2][l] >> 48 << 48 if len(a) > 2 else 0) for l in range(len(a[0]))]
emit.PRINT["alignr"], emit.CLASS["alignr"] = _alignr, "shuf"


class Pairs(Doubles):
    signed, biases, passes, bcast_class = True, False, True, "loadw"

    def lay(self, lanes, right):
        self.lanes, self.slots, self.isa, self.right = lanes, lanes // 2, "avx512f", right

    def bcast(self, g, v, s): return g.bcast(v, 2 * s, 2)

    def both(self, g, v, odd):
        """The even or the odd lane of each pair, twice."""
        idx = [l & ~1 | odd for l in range(self.lanes)]
        if v.op.name == "perm" and v.op.mask is None and None not in v.op.imm:
            return g.narrow_to(g.perm(v.op.src[0], [v.op.imm[i] for i in idx]), [v.r[i] for i in idx])
        return g.dup(v) if self.right == "load" and not odd else g.perm(v, idx)

    def start(self, g, tag, name, m, low=None):
        """The constant that a sum of high parts starts from, and with low a second one, whose distance from it pins the binade of the low part."""
        names, step = [(tag, name, l) for l in range(self.lanes)], [x - 52 for x in m]
        first = fp.unknown(g, names, [3 * F2**(x - 1) for x in m], step)
        return first, low and fp.unknown(g, names, [3 * F2**(x - 1) + C52 * F2**u for x, u in zip(m, low)], step)

    def runs(self, pairs, m, first=0):
        """The products cut into runs whose sums stay in the binades m."""
        out, used = [[]], [first * fp.two(x - 5) for x in m]
        for t in pairs:
            size = [0] * self.lanes if t is None else [0 if x is ANY or y is ANY else max(-p.lo, p.hi) for x, y in zip(t[0].r, t[1].r) for p in [x is ANY or y is ANY or fp.product(x, y)]]
            if out[-1] and (len(out[-1]) == max(self.chain, 2 * (out[-1][0] is None)) or any((u + s) * 33 > 32 * fp.two(x - 1) for u, s, x in zip(used, size, m))):
                out.append([])
                used = [0] * self.lanes
            out[-1].append(t)
            used = [u + s for u, s in zip(used, size)]
        return [len(r) for r in out]


class Fma384Pairs(Pairs):
    p, masks = P384, 5

    def __init__(self, lanes=8, raw=True, right="perm", chain=4, tol=39, weight=0.05):
        self.lay(lanes, right)
        self.raw, self.chain, self.tol, self.weight, h = raw, chain, 2**tol, weight, lanes // 2
        self.pos, self.width, self.unit = [[96 * r, 96 * r + 48] * h for r in range(4)], [[48] * lanes] * 4, [[0, 48] * h] * 4
        two = lambda w: [w, w * X] * h
        self.wpos = [two(X**(2 * t)) for t in range(4)] + [two(X**8), two(X**10), two(2**32 * X**4), two(2**32 * X**6), two(2**32 * X**8)]
        self.slack, self.size, self.level = 2.0**-6, dict(a=4, b=4, s=4), [[0] * lanes] * 4
        self.name = f"p384-fma{64 * lanes}-pairs" + "-raw" * raw + f"-{right}-c{chain}"

    def base(self, r, l): return C52 + 2**47 + (self.falls(r, l) >> 24 << 24)
    def excess(self, size, plan, sc, planner): return sum(max(0, a * size.get((r, 1, j), a) / 5 - 1) for (r, s, j), a in size.items() if s == 0)

    def block(self, g, tag, cols, n):
        """Words 0 .. n of two columns each. cols[c]: the products (x, y, sign) that begin at column c."""
        L = range(self.lanes)
        big = lambda c: [100 + 48 * (c % 2) + 48 * (l % 2) for l in L]
        worst = lambda: max(max([0] + [max(-p.lo, p.hi) * 5 // 4 // fp.two(m - 1) for x, y, m in zip(t[0].r, t[1].r, big(c)) if x is not ANY and y is not ANY for p in [fp.product(x, y)]])
                            for c, ts in cols.items() for t in ts).bit_length()
        up = g.choose((tag, "up"), worst)
        W, V, high = [[] for _ in range(n + 1)], [[] for _ in range(n)], {}     # integers at even and at odd columns
        word = lambda v, m, s=0: g.sll(fp.as_int(g, v, m), s)

        def chain(c, i, ts, h, more):
            lows = []
            for x, y, sp in ts:
                h, l = fp.split_on(g, x, y, h, [m + up for m in big(c)], more, sp)
                lows.append(l)
                more = None
            return h, lows
        for t in range(n):
            odd, m, unit = cols.get(2 * t + 1, []), [x + up for x in big(1)], [48 + 48 * (l % 2) for l in L]
            lows, at, above = [], 0, len(cols.get(2 * t + 2, ()))
            joins = odd and above and not up and g.choose((tag, "joins", t), lambda: self.runs([None, odd[0]], m, above) == [2])
            for i, k in enumerate(g.choose((tag, "odd", t), lambda: self.runs(odd, m, above * bool(joins))) if odd else ()):
                h, ls = chain(1, i, odd[at:at + k], *self.start(g, tag[0], (tag[1], "o", t, i), m, unit if i == 0 else None))
                lows += ls
                at += k
                if i == 0 and joins:
                    high[t + 1] = h
                else:
                    W[t + 1].append((h, m, up))
            even, m, unit = cols.get(2 * t, []), [x + up for x in big(0)], [48 * (l % 2) for l in L]
            ride, low, at = t in high and lows and g.choose((tag, "ride", t), lambda: self.runs([None, even[0]], m, len(lows)) == [2]), [], 0
            for i, k in enumerate(g.choose((tag, "even", t), lambda: self.runs(even, m, len(lows) * bool(ride))) if even else ()):
                h, ls = chain(0, i, even[at:at + k], *((lows.pop(0), None) if ride and i == 0 else self.start(g, tag[0], (tag[1], "e", t, i), m, unit if i == 0 and t not in high else None)))
                low += ls
                at += k
                if ride and i == 0:
                    lows.insert(0, h)
                else:
                    V[t].append((h, m, up))
            if t in high:
                low[0] = fp.fma(g, high[t], fp.const(g, [F2**-96]), low[0])
            for sums, out, m in ((lows, V[t], big(0)), (low, W[t], [52 + u for u in unit])):
                if sums:
                    acc = sums[0]
                    for x in sums[1:]:
                        acc = fp.add(g, acc, x)
                    out.append((acc, m, 0))

        def total(parts):
            late = [fp.as_int(g, v, m) for v, m, s in parts if s]
            return g.total([g.sll(g.total(late), up)] * bool(late) + [fp.as_int(g, v, m) for v, m, s in parts if not s])
        W, V = [total(x) for x in W], [total(x) for x in V]
        turn = lambda a, b: g.perm2(a, b, [l + 1 if l % 2 == 0 else self.lanes + l - 1 for l in L])
        ends, even = turn(V[-1], V[0]), sum(1 << l for l in L if l % 2 == 0)
        return [g.add(W[0], ends, even << 1, W[0])] + [g.add(W[t], turn(V[t - 1], V[t])) for t in range(1, n)] + [g.add(W[n], ends, even, W[n])]

    def product(self, g, terms, start, tag):
        Q, M = {}, {}
        for a, b, _, _ in self.factors(g, terms):
            y = [self.both(g, b[j // 2], j % 2) for j in range(8)]
            s, t = [fp.add(g, a[m], a[m + 2]) for m in (0, 1)], [fp.add(g, y[j], y[j + 4]) for j in range(4)]
            for m in (0, 1):
                for j in range(4):
                    if a is b and m == 0 and j > 1:     # a square makes these once, twice as large
                        continue
                    x = (lambda v: fp.twice(g, v)) if a is b and m == 1 and j < 2 else lambda v: v
                    Q.setdefault(2 * m + j, []).append((x(a[m]), y[j], -1))
                    Q.setdefault(2 * m + j + 4, []).append((x(a[m + 2]), y[j + 4], 1))
                    M.setdefault(2 * m + j, []).append((x(s[m]), t[j], 1))
        value = {("q", t): v for t, v in enumerate(self.block(g, (tag, "q"), Q, 5))}
        value.update({("m", t): v for t, v in enumerate(self.block(g, (tag, "m"), M, 3))})
        r = [plus(*[(c, {k: 1}) for c, k in ((-1, ("q", t)), (1, ("q", t - 2)), (1, ("m", t - 2))) if k in value]) for t in range(8)]
        targets = [(8, r[7]), (7, plus((1, r[6]), (-1, r[7]))), (6, plus((-1, r[6]))), (5, r[5]), (4, plus((1, r[4]), (1, r[7]))),
                   (3, plus((1, r[3]), (1, r[7]), (1, r[6]))), (2, plus((1, r[2]), (1, r[6]))), (1, r[1]), (0, r[0])]
        made = circuit.apply(g, targets, {a: 0 for a in value}, {}, value, None, None, weight=self.weight)
        w = [made[j] for j in range(9)]
        for sign, s in start:
            w = [self.plus(g, x, y, sign, None) for x, y in zip(w, s)]
        return w

    def carry(self, g, w, tag, fall=False):
        c0, c1, c2, c3, h0, h1, d2, d3, h3 = [None if g.is_zero(x) else self.integer(g, x) for x in w]
        add = lambda a, *more: [a := self.plus(g, a, x, s, None) for s, x in more][-1]
        c, v = [c0, c1, c2, c3], [None] * 4

        def up(t, *more):
            c[t], x = down(g, c[t] or g.zero(), 32, (tag, "c", t))
            x = add(x, *more)
            if self.raw:                            # the carry out of it has to fall where that of a plain product does
                x = placed(g, x, [self.falls(t + l % 2, l ^ 1) << 16 if t + l % 2 < 4 else None for l in range(self.lanes)], (tag, t), 2**51)
            v[t] = unsigned(g, x, (tag, "v", t))
        if h3:
            h3 = unsigned(g, h3, (tag, "h"))
            h0, h1 = add(h0, (1, up32(g, h3))), add(h1, (1, across(g, h3, None)))
        up(3, (1, d3))
        h0 = add(h0, (1, across(g, v[3], h3)))
        c[0], c[1], c[2] = add(c0, (1, h0)), add(c1, (1, h1), (1, h0)), add(c2, (1, h1))
        up(0, (-1, h0)), up(1, (-1, h1), (1, h0)), up(2, (1, d2), (1, h1))
        top = g.const([fp.pattern(C52 * F2**u) for u in self.unit[0]])
        ins = [across(g, v[t - 1] if t else None, v[t], None if fall else top) for t in range(4)]
        if fall:
            return ins
        return self.finish(g, [g.add(g.bytes2(c[t], v[t], 4, 2), ins[t]) for t in range(4)], tag)


class Fma521Pairs(Pairs):
    p, masks = P521, 2

    def __init__(self, lanes=8, raw=True, chain=99, weight=0.05):
        self.lay(lanes, "perm")
        self.raw, self.chain, self.tol, self.weight, h = raw, chain, 2**12, weight, lanes // 2
        self.bit = [0, 44, 87, 131, 174, 218]
        self.w = [44, 43, 44, 43, 44, 43]
        self.pos, self.width, self.unit = [[b, b + 261] * h for b in self.bit], [[w] * lanes for w in self.w], [[44 * (r % 2)] * lanes for r in range(6)]
        self.width[5] = [43, 42] * h                # 521 = 261 + 260
        self.wpos = [[2**b for b in row] for row in self.pos]
        self.slack, self.size, self.level = 2.0**-20, dict(a=8, b=8, s=8), [[0] * lanes] * 6
        self.name = f"p521-fma{64 * lanes}-pairs" + "-raw" * raw

    def skew(self, r, l): return 2**43 * (r % 2 == 0)     # no constant reaches these columns
    def base(self, r, l): return C52 + 2**(self.width[r][l] - 1) - self.skew(r, l) + (self.falls(r, l) >> 4 << 4)
    def unit_of(self, v): return [44 * any(x is not ANY and 44 <= fp.fr(x).grid < fp.NONE for x in v.r)] * self.lanes
    def excess(self, size, plan, sc, planner): return sum(max(0, x / 3.4 - 1) for x in self.loads_on(size, sc).values())

    def block(self, g, tag, terms):
        """Four columns, at bits 0, 44, 87 and 131, of the sum of products of blocks (x, y, square, sign)."""
        n = self.lanes

        def chain(ts, m, h, more):
            low = None
            for x, y, sp in ts:
                h, l = fp.split_on(g, x, y, h, [m] * n, more, sp)
                low, more = l if low is None else fp.add(g, low, l), None
            return h, low
        h3, l2 = chain([(x[1], y[1], s) for x, y, q, s in terms], 183, *self.start(g, tag[0], tag[1:] + (2,), [183] * n, [87] * n))
        h2, l1 = chain([t for x, y, q, s in terms for t in ([(self.times_two(g, x[0], [1] * n), x[1], s)] if q else [(x[0], y[1], s), (x[1], y[0], s)])], 139, l2, None)
        h1, l0 = chain([(x[0], y[0], s) for x, y, q, s in terms], 96, *self.start(g, tag[0], tag[1:] + (0,), [96] * n, [0] * n))
        return [fp.as_int(g, v, [m] * n) for v, m in ((l0, 52), (fp.add(g, h1, l1), 96), (h2, 139), (h3, 183))]

    def product(self, g, terms, start, tag):
        L, n = range(self.lanes), self.lanes
        even = sum(1 << l for l in L if l % 2 == 0)
        odd = even << 1
        sub = lambda x, y, *m: fp.add(g, x, y, -1, *m)
        mix = lambda a, i, b, j: g.perm2(a, b, [l + i if l % 2 == 0 else n + l - 1 + j for l in L])       # (lane i of a, lane j of b)
        swap = lambda a: g.perm(a, [l ^ 1 for l in L])

        def side(a):
            """blocks and their differences, of both halves"""
            b = [a[0:2], a[2:4], a[4:6]]
            return b + [[sub(u, v) for u, v in zip(b[i], b[j])] for i, j in ((0, 1), (1, 2), (0, 2))]

        def spread(a):
            """of d = a0 - a1: (d2 | d0), (d1 - d2 | d0 - d1), (d1 | d0 - d2)"""
            out = [[], [], []]
            for i in (0, 1):
                x, y = sub(mix(a[4 + i], 0, a[i], 0), mix(a[4 + i], 1, a[i], 1)), sub(a[2 + i], swap(a[2 + i]))
                for k, v in enumerate((x, fp.fma(g, x, fp.const(g, [-1, 1]), y), sub(x, swap(x), odd, y))):
                    out[k].append(v)
            return out
        ts = [(side(a), side(b), spread(a), spread(b), a is b) for a, b, _, _ in self.factors(g, terms)]
        value = {(k, c): v for k in range(6) for c, v in enumerate(self.block(g, (tag, "s", k), [(t[0][k], t[1][k], t[4], 1) for t in ts]))}
        # cross terms of blocks i, j: P_i + P_j - D_ij
        col = [{} for _ in range(12)]
        for at, parts in enumerate((((1, 0),), ((1, 0), (1, 1), (-1, 3)), ((1, 0), (1, 1), (1, 2), (-1, 5)), ((1, 1), (1, 2), (-1, 4)), ((1, 2),))):
            for s, k in parts:
                for c in range(4):
                    col[2 * at + c] = plus((1, col[2 * at + c]), (s, {(k, c): 1}))
        targets = [(("l", j), col[j]) for j in range(6)] + [(("h", j), col[6 + j]) for j in range(6)] + [(("t", j), plus((1, col[j]), (1, col[6 + j]))) for j in range(6)]
        made = circuit.apply(g, targets, {a: 0 for a in value}, {}, value, None, None, weight=self.weight)
        # the product m of the differences, in blocks (C | A), (E | D), (B | F), as (upper half | lower half)
        x0, x1, x2 = (self.block(g, (tag, "m", k), [(t[2][k], t[3][k], t[4], 1) for t in ts]) for k in range(3))
        m = [None] * 6
        for c in (0, 1):
            lo, hi = c, c + 2
            ends = g.add(x0[lo], x0[hi])
            m[2 + c] = g.add(g.sub(ends, g.blend(x1[hi], x1[lo], odd)), mix(x2[hi], 0, x2[lo], 0))
            b = g.perm(g.add(x2[lo], x2[hi]), [l & ~1 for l in L])
            # (B | F): the odd lane of the sum is not used
            z = g.add(g.add(ends, mix(x0[hi], 1, x0[lo], 0)), g.sub(g.sub(b, g.blend(x1[lo], x1[hi], odd)), mix(x2[hi], 1, x2[lo], 1)))
            m[c], m[4 + c] = g.blend(z, x0[lo], odd), g.blend(x0[hi], z, odd)
        w = []
        for j in range(6):
            t = made["t", j]
            u = g.sll(g.sub(g.add(t, swap(t)), m[j]), [1, 0])
            u = g.sub(u, made["l", j], even, u)
            w.append(g.add(u, made["h", j], odd, u))
        for sign, s in start:
            w = [self.plus(g, x, y, sign, None) for x, y in zip(w, s)]
        return w

    def carry(self, g, w, tag, fall=False):
        w = [self.integer(g, x) or g.zero() for x in w]
        far = lambda: any(x is not ANY and abs(((x.lo + x.hi) // 2 - (self.falls((r + 1) % 6, l ^ (r == 5)) << self.width[r][l]) + 2**63) % 2**64 - 2**63) > 2**50
                          for r in (1, 3, 5) for l, x in enumerate(w[r].r))
        if not fall and tag not in g.shared and g.choose((tag, "far"), far):            # other constants than in a plain product: the even columns need free ones
            w[::2] = [g.add(w[r], g.unknown([(tag, ("k", r), l) for l in range(self.lanes)])) for r in (0, 2, 4)]
        t, up = zip(*(down(g, x, self.width[r], (tag, "t", r)) for r, x in enumerate(w)))
        ins = [g.perm(up[5], [l ^ 1 for l in range(self.lanes)])] + list(up[:5])
        if fall:
            return ins
        return self.finish(g, [g.add(g.low(t[r], self.width[r], g.const([fp.pattern(C52 * F2**self.unit[r][0])])), ins[r]) for r in range(6)], tag)
