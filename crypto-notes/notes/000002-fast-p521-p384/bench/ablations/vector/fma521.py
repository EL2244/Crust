"""P-521 in double-precision floating point, one element a lane: eleven signed limbs in ring order (ifma521.py), integers times 2^-48, and all sums in doubles.

A product x y is rounded onto a sum H between 8 and 64 in size, whose steps are 2^-49 to 2^-47, and x y - (H' - H) is its low part. The high part of a row is then
in the unit of the limb above. cuts: levels of the transposed Karatsuba split, in the form for signed limbs (sums of the vector, differences of blocks), in which
a product that serves two rows starts the sums of both. Each row is the sum of two runs that start from a constant and from its negative, so no constant is left.
Rows 4 .. 14 are made in place of 0 .. 10, so that the middle block needs no doubled limbs and all high parts count twice; sums of products are kept at half
their value, and the carry, of four operations, doubles them for nothing. fused = k: every k-th low part is added by the multiplier, where additions have pipes of their own."""
from fractions import Fraction
import fp
from doubles import Doubles
from engine import Engine, P521
from fma384 import plus
from fp import FR
from ifma521 import ring
from ssa import ANY

F2 = Fraction(2)


class Run:
    """A sum of products on top of a constant: high part, low part (whose range is that of the errors of rounding), and the products as a polynomial in limbs."""

    def __init__(self, h, l=None, q={}, start=None): self.h, self.l, self.q, self.start = h, l, q, start or h


class Fma521Lanes(Doubles):
    p, passes, signed, biases = P521, True, True, False

    def __init__(self, lanes=8, vertical=False, cuts=2, fused=0, isa=None):
        self.lay(lanes, isa, vertical)
        self.cuts, self.fused, n = cuts, fused, 11
        self.bit, self.w, self.above = ring(n)
        self.below = [self.above.index(f) for f in range(n)]
        self.pos, self.width, self.unit = [[x] * lanes for x in self.bit], [[x] * lanes for x in self.w], [[-48] * lanes] * n
        self.wpos = [[2**x] * lanes for x in self.bit]
        self.slack, self.size = 2.0**-30, dict(a=4, b=4, s=4)
        self.name = f"p521-fma{64 * lanes}-{self.isa}-{'vertical' if vertical else 'lanes'}-cut{cuts}" + f"-f{fused}" * bool(fused)

    def weights(self, wide=False): return [[(r, l, w * (1 + wide) % self.p) for r, l, w in place] for place in Doubles.weights(self)]
    def decode(self, regs, ranges, wide=False): return [x and x * (1 + wide) % self.p for x in Doubles.decode(self, regs, ranges)]

    def encode(self, values, ranges, wide=False, edge=0.0):
        self.unit = [[-48 - wide] * self.lanes] * 11
        out = Doubles.encode(self, values, ranges, False, edge)
        self.unit = [[-48] * self.lanes] * 11
        return out

    def halved(self, g, v):
        """Whether a register belongs to a sum of products."""
        op = v.op
        return (("half", v.id) in g.memo or (op.name == "state" and str(g.carried[op.imm][2]).startswith("(('W'")) or
                (op.name in ("perm", "perm2", "blend", "bcast", "store", "and") and self.halved(g, op.src[0])))

    def mark(self, g, v, *src):
        if v is not None and any(not g.is_zero(x) and self.halved(g, x) for x in src):
            g.memo["half", v.id] = True
        return v

    def alike(self, g, *vs):
        if not any(not g.is_zero(v) and self.halved(g, v) for v in vs):
            return vs
        out = [v if g.is_zero(v) or self.halved(g, v) else fp.mul(g, v, fp.const(g, [Fraction(1, 2)])) for v in vs]
        return [self.mark(g, v, *vs) if not g.is_zero(v) else v for v in out]

    def plus(self, g, a, b, sign, k):
        if not (g.is_zero(a) or g.is_zero(b)) and self.halved(g, a) != self.halved(g, b) and (k is None or self.halved(g, a)):
            return self.times_small(g, a, b, [sign * (k is None or k >> l & 1) for l in range(self.lanes)])
        return self.mark(g, Doubles.plus(self, g, a, b, sign, k), a, b)

    def put(self, g, a, b, k): return self.mark(g, Doubles.put(self, g, a, b, k), a, b)
    def anew(self, g, a, x, y, sign, k): return self.mark(g, Doubles.anew(self, g, a, x, y, sign, k), a, x, y)
    def times_two(self, g, a, e): return self.mark(g, Doubles.times_two(self, g, a, e), a)

    def times_small(self, g, a, b, c):
        if g.is_zero(a) or g.is_zero(b) or self.halved(g, a) == self.halved(g, b):
            return self.mark(g, Doubles.times_small(self, g, a, b, c), a, b)
        if self.halved(g, a):
            return self.mark(g, Doubles.times_small(self, g, a, b, [Fraction(x, 2) for x in c]), a)
        if set(c) <= {1} or set(c) <= {-1}:
            return self.mark(g, fp.fma(g, a, fp.const(g, [Fraction(1, 2)]), b, 1, c[0]), b)
        return self.times_small(g, self.alike(g, a, b)[0], b, c)

    def base(self, r, l): return 0
    def start_range(self, g, r, wide, tag): return [FR(-fp.two(2), fp.two(2), -49)] * self.lanes if wide else Doubles.start_range(self, g, r, wide, tag)

    def excess(self, size, plan, sc, planner):
        return sum(max(0, x / (1.55, 1.05, 1.05)[self.cuts] - 1) for x in self.loads_on(size, sc).values()) + max(0, self.widest(size, sc, planner, 14.2, (0.43, 0.22), 0.55 if self.cuts else 1.05) / 31.5 - 1)

    def product(self, g, terms, start, tag):
        n, lanes = 11, range(1 if g.same else self.lanes)
        form, base, mono = {}, {}, {}
        add, sub, twice = (lambda x, y: fp.add(g, x, y)), (lambda x, y: fp.add(g, x, y, -1)), (lambda x: fp.twice(g, x))

        def value(q, l):
            lo = hi = 0
            for k, c in q.items():
                if (k, l) not in mono:
                    p = fp.product(base[k[0]].r[l], base[k[1]].r[l])
                    mono[k, l] = (max(p.lo, 0) if k[0] == k[1] else p.lo, p.hi)
                a, b = mono[k, l]
                lo, hi = lo + min(a * c, b * c), hi + max(a * c, b * c)
            return lo, hi

        def within(q, runs, like):
            """The polynomial q, the starts of the runs and their errors of rounding."""
            out = [ANY if any(v.r[l] is ANY for v in like) else FR(int(value(q, l)[0]) + c - e - 1, int(value(q, l)[1]) + c + e + 1, -49)
                   for l in lanes for c, e in [(sum(r.start.r[l].lo for r in runs), sum(r.l.r[l].hi for r in runs if r.l and r.l.r[l] is not ANY))]]
            return out * (self.lanes // len(out))

        def on(run, x, y, s):
            q = plus((1, run.q), (s, plus(*[(c * d, {(min(a, b), max(a, b)): 1}) for a, c in form[x.id].items() for b, d in form[y.id].items()])))
            if run.h is None:                       # a dry run, for the size
                far[:] = [max(far[l], *map(abs, value(q, l))) if x.r[l] is not ANY and y.r[l] is not ANY else far[l] for l in lanes]
                return Run(None, None, q)
            h, l = fp.split_wide(g, x, y, run.h, [3 + (m > 20) for m in middle] * (self.lanes // len(middle)), within(q, [run], (x, y, run.h)), s)
            turn[0] += 1
            fuse = self.fused and turn[0] % self.fused == 0
            return Run(h, l if run.l is None else fp.fma(g, l, fp.const(g, [1]), run.l) if fuse else add(run.l, l), q, run.start)
        far, middle, turn = [0 for l in lanes], [], [0]
        fresh = lambda sign: Run(fp.const(g, [m * sign for m in middle]) if middle else None)
        window = lambda j: {j + 15: 2} if j < -4 else {j + 4: 1} if j < 7 else {j - 7: Fraction(1, 2)}     # row i stands for row i + 4
        matrix = lambda o, j: plus(*[(s, window(j + d)) for d, s in o])

        def blocks(o, vec, rows, depth):
            if depth == 0:
                return [(o, vec, rows)]
            h = (max(len(vec), rows) + 1) // 2
            return (blocks(o, [plus((1, vec[i]), *[(1, x) for x in vec[h + i:h + i + 1]]) for i in range(h)], h, depth - 1) +
                    blocks([(d - h, s) for d, s in o] + [(d, -s) for d, s in o], vec[h:], h, depth - 1) + blocks([(d + h, s) for d, s in o] + [(d, -s) for d, s in o], vec[:h], rows - h, depth - 1))

        def sums(regs, wanted):
            """Registers for sums of limbs, up to sign, each by one operation from two at hand: x + y, x + 2 y or x + y / 2, with signs."""
            key = lambda f: tuple(sorted(f.items()))
            up = lambda f: (key(f), 1) if f[min(f)] > 0 else (key(plus((-1, f))), -1)
            made = {((i, 1),): r for i, r in enumerate(regs)}

            def make(k):
                if k in made:
                    return
                f = dict(k)
                if len(k) == 1:
                    made[k] = twice(regs[k[0][0]]) if k[0][1] == 2 else fp.mul(g, regs[k[0][0]], fp.const(g, [k[0][1]]))
                    return
                ways = [(x, sx, rest, c) for x in made for sx in (1, -1) if all(f.get(i) == sx * v for i, v in x)
                        for c in (1, 2, Fraction(1, 2)) for rest in [{i: v / c for i, v in k if i not in dict(x)}] if rest]
                if not ways:                        # all limbs have factors
                    make(((k[0][0], abs(k[0][1])),))
                    return make(k)
                x, sx, rest, c = max(ways, key=lambda w: (up(w[2])[0] in made, up(w[2])[0] in aims, len(w[0]), w[3] == 1))
                y, sy = up(rest)
                make(y)
                made[k] = (fp.fma(g, made[y], fp.const(g, [c]), made[x], sy, sx) if c != 1 else add(made[x], made[y]) if sx == sy else
                           sub(made[x], made[y]) if sx > 0 else sub(made[y], made[x]))
            aims = sorted({up(f)[0] for f in wanted}, key=lambda k: (len(k), k))
            for k in aims:
                make(k)
            for k, r in made.items():
                form[r.id] = {regs[i].id: c for i, c in k}
            return lambda f: (made[up(f)[0]], up(f)[1])
        cut, square = [], [[] for _ in range(n)]
        unit = [{i: 1} for i in range(n)]
        for a, b, _, _ in terms:
            for v in a + b:
                base[v.id] = v
            if a is b:
                for f in range(n):                  # twice the cross products, twice again past the wrap, and half in rows 11 .. 14
                    for k in range(f, n):
                        e = (f != k) + (f + k >= n) - ((f + k) % n < 4)
                        square[(f + k - 4) % n].append((a, k, f, e))
            else:
                bl = blocks([(0, 1)], unit, n, self.cuts)
                cut.append((sums(a, [matrix(o, j) for o, v, r in bl for j in range(1 - len(v), r)]), sums(b, [f for o, v, r in bl for f in v])))

        scaled = lambda v, e: v if e == 0 else twice(v) if e > 0 else fp.mul(g, v, fp.const(g, [Fraction(1, 2)]))
        for row in square:
            for i, (a, k, f, e) in enumerate(row):
                x, y = scaled(a[k], min(e, 1)), scaled(a[f], max(e - 1, 0))
                form[x.id], form[y.id], row[i] = {a[k].id: F2**min(e, 1)}, {a[f].id: F2**max(e - 1, 0)}, (x, y, 1)

        def more(run, ts):
            for x, y, s in ts:
                run = on(run, x, y, s)
            return run

        def block(o, vec, rows, depth, acc, sign):
            """acc: for each row the runs that it has so far; the last goes on."""
            if depth == 0:
                ts = lambda i: [(m, y, s) for ma, ve in cut for j, v in enumerate(vec) for (m, s), (y, _) in [(ma(matrix(o, i - j)), ve(v))]]
                return [acc[i][:-1] + [more(acc[i][-1] if acc[i] else fresh(sign), ts(i))] for i in range(rows)]
            h = (max(len(vec), rows) + 1) // 2
            s = block(o, [plus((1, vec[i]), *[(1, x) for x in vec[h + i:h + i + 1]]) for i in range(h)], h, depth - 1, [[]] * h, -sign if acc[0] else sign)
            return (block([(d - h, c) for d, c in o] + [(d, -c) for d, c in o], vec[h:], h, depth - 1, [acc[i] + s[i] for i in range(h)], sign) +
                    block([(d + h, c) for d, c in o] + [(d, -c) for d, c in o], vec[:h], rows - h, depth - 1, [acc[h + i] + s[i] for i in range(rows - h)], sign))

        def runs():
            if cut and self.cuts:
                rows = block([(0, 1)], unit, n, self.cuts, [[]] * n, 1)
                return [[more(r[0], t[::2]), more(r[1], t[1::2])] if len(r) > 1 else [r[0], more(fresh(-1), t)] for r, t in zip(rows, square)]
            ts = [[(m, ve({j: 1})[0], s) for ma, ve in cut for j in range(n) for m, s in [ma(window(r - j))]] + square[r] for r in range(n)]
            return [[more(fresh(1), t[::2]), more(fresh(-1), t[1::2])] for t in ts]
        middle += g.choose((tag, "middle"), lambda: runs() and [8 + x if x <= 12 else min(40, 16 + x) for x in (Fraction(int(y) * 8 // fp.S + 2, 8) for y in far)])
        rows = runs()
        high = [g.new("fadd", [x if x is ANY else fp.exact(g, x, "row") for x in within(plus((1, a.q), (1, b.q)), (a, b), (a.h, b.h))], (a.h, b.h)) for a, b in rows]
        low = [a.l if b.l is None else add(a.l, b.l) for a, b in rows]
        out = []
        for f in range(n):
            x = fp.fma(g, low[(f - 4) % n], fp.const(g, [2**(47 + (f < 4))]), high[(self.below[f] - 4) % n])
            g.memo["half", x.id] = True
            for s, w in start:
                x = self.plus(g, x, w[f], s, None)
            out.append(x)
        return out

    def carry(self, g, w, tag):
        w, lo, hi = [x or g.zero() for x in w], [], []
        for x, bits in zip(w, self.w):
            half = [y if y is ANY else FR(-fp.two(bits - 49), fp.two(bits - 49), -48) for y in x.r]
            if self.halved(g, x):
                hi.append(fp.nearest(g, x, bits - 48, 2))
                lo.append(fp.fused(g, half, x, fp.const(g, [2]), hi[-1], 1, -1))
            elif self.isa == "avx2":
                hi.append(fp.nearest(g, x, bits - 48))
                lo.append(fp.less(g, x, hi[-1], half))
            else:
                lo.append(fp.reduce(g, x, 48 - bits))
                hi.append(fp.less(g, x, lo[-1], [y if y is ANY else FR(y.lo + z.lo, y.hi + z.hi, bits - 48) for y, z in zip(x.r, half)]))
        return [fp.fma(g, hi[r], fp.const(g, [F2**-self.w[r]]), lo[f]) for f, r in enumerate(self.below)]
