"""P-384 in 14 limbs of 28 bits.  A product gives a b / 2^196: seven low columns are removed by Montgomery's method, seven high ones folded.
Pairs works on two elements in NEON: register i < 7 holds, as four signed 32-bit lanes, limb i of either element and limb i + 7 of either.
Single works on one element in general registers.  Every lane and word carries the range of its integer; ranges that don't fit stop the generator."""
from emit import V

p, B, R = 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**28, 2**196
plus = lambda a, b: [x + y for x, y in zip(a, b)]
minus = lambda a, b: [x - y for x, y in zip(a, b)]
RANK = [6, 0, 1, 2, 3, 4, 5]      # the order in which the carries finish the registers


class Lanes:
    """A register with the ranges of its lanes, four of 32 bits or two of 64, or a word.  mem: where it lies in the state, if it does."""
    def __init__(self, v, lo, hi, mem=None):
        self.v, self.lo, self.hi, self.mem = v, [0] * len(lo), [0] * len(lo), mem
        self.grow(lo, hi)

    def grow(self, lo, hi):
        self.lo, self.hi, most = plus(self.lo, lo), plus(self.hi, hi), 2**31 if len(lo) == 4 else 2**63
        assert all(-most <= a <= b < most for a, b in zip(self.lo, self.hi)), "a lane overflows"


class Pairs:
    """shifts: the terms of the reduction that are shifted and added in place of multiplied; sat: the blocks of a squaring (ends, middle) that double by sqdmlal."""
    def __init__(self, f, shifts): self.f, self.shifts, self.sat, self.known, self.span = f, shifts, (), {}, {}

    def const(self, *w):
        w, pool = tuple(x % 2**32 for x in w), self.f.pool
        if w not in pool:
            pool.append(w)
        return self.known.setdefault(w, V("v", ("x1", 16 * pool.index(w), None)))

    def op(self, name, form, *args): return self.f.op(name, *[getattr(a, form) if isinstance(a, V) else a for a in args], cls="v", form=form)
    def power(self, k): return (self.const(2**4, 2**8, 2**12, 2**16) if k <= 16 else self.const(2**20, 2**24, 0, 0)).lane((k // 4 - 1) % 4)

    # -- limbs
    def load(self, at, lo, hi):
        """lo, hi: for each element 14 bounds"""
        return [Lanes(self.f.at(at + 16 * i, "v"), *([b[0][i], b[1][i], b[0][i + 7], b[1][i + 7]] for b in (lo, hi)), at + 16 * i) for i in range(7)]

    def store(self, a, at):
        self.f.store([x.v for x in a], at)
        return [Lanes(x.v, x.lo, x.hi, at + 16 * i) for i, x in enumerate(a)]

    def add(self, a, b, form="s4"): return [Lanes(self.op("add", form, x.v, y.v), plus(x.lo, y.lo), plus(x.hi, y.hi)) for x, y in zip(a, b)]
    def sub(self, a, b, form="s4"): return [Lanes(self.op("sub", form, x.v, y.v), minus(x.lo, y.hi), minus(x.hi, y.lo)) for x, y in zip(a, b)]

    def shl(self, a, *n): return [Lanes(self.op("ushl", "s4", x.v, self.const(*n * 2)), *([t << k for t, k in zip(b, n * 2)] for b in (x.lo, x.hi))) for x in a]

    def pick(self, a, b, i):
        """(element i of a | element i of b), of limbs or of columns; None stands for 0."""
        out = []
        for k in range(len(a or b)):
            n = len((a or b)[k].lo)
            x, y = (z[k] if z else Lanes(self.const(0, 0, 0, 0), [0] * n, [0] * n) for z in (a, b))
            v = self.op(f"zip{i + 1}", "d2", x.v, y.v) if n == 2 else self.op(f"trn{i + 1}", "s4", x.v, y.v) if b or i else self.op("and", "b16", x.v, self.const(-1, 0, -1, 0))
            out.append(Lanes(v, *([t for h in range(i, n, 2) for t in (s[h], u[h])] for s, u in ((x.lo, y.lo), (x.hi, y.hi)))))
        return out

    def halves(self, a):
        """low half less high half, in the low half of the register"""
        out = []
        for x in a:
            high = self.f.at(x.mem + 8, "v", ("ldr", "d"), 8) if x.mem is not None else self.op("ext", "b16", x.v, x.v, 8)
            out.append(Lanes(self.op("sub", "s2", x.v, high), minus(x.lo[:2], x.hi[2:]) + [0, 0], minus(x.hi[:2], x.lo[2:]) + [0, 0]))
        return out

    # -- columns
    def mac(self, acc, x, y, two, half, sign=1):
        """acc +- the products of one half, twice if two.  Sums may wrap, but not where the doubling form, which saturates, is used."""
        form, name = "s4" if half else "s2", ("sqd" if two else "s") + ("mull" if acc is None else "mlal" if sign > 0 else "mlsl") + "2" * half
        before = self.span.get(acc, (0, 0))
        acc = acc or V("v")
        e = [sign * (1 + two) * s * t for l in (2 * half, 2 * half + 1) for s in (x.lo[l], x.hi[l]) for t in (y.lo[l], y.hi[l])]
        self.span[acc] = after = before[0] + min(e + [0]), before[1] + max(e + [0])       # whatever the order of the terms
        assert not two or -2**63 <= min(before + after) and max(before + after + tuple(e)) < 2**63, "a sum saturates"
        self.f(name, acc.d2, getattr(x.v, form), getattr(y.v, form))
        return acc

    def terms(self, a, b, sat):
        """for each column of a block the pairs of registers, and whether the product counts twice"""
        soon = lambda k: sorted(range(max(0, k - 6), min(k, 6) + 1), key=lambda i: max(RANK[i], RANK[k - i]))
        if a is not b:
            return [[(a[i], b[k - i], 0) for i in soon(k)] for k in range(13)]
        d = a if sat else self.add(a[:-1], a[:-1])
        return [[(a[i] if 2 * i == k else d[i], a[k - i], int(sat and 2 * i != k)) for i in soon(k) if 2 * i <= k] for k in range(13)]

    def chain(self, acc, t, half):
        for x, y, two in t:
            acc = self.mac(acc, x, y, two, half)
        return acc

    def columns(self, a, b):
        """The 27 columns of the product by one level of Karatsuba, and the steps that finish the middle ones, for the reduction to place.
        With P the columns of the low halves and R those of the high halves, column 7 + j starts from P_j and column 14 + j from R_(7 + j) - P_j."""
        def add(x, y):
            v = self.op("add", "d2", x, y)
            self.span[v] = tuple(plus(self.span[x], self.span[y]))
            return v
        T, c, later = self.terms(a, b, "ends" in self.sat), [None] * 27, []
        for k in range(7):
            c[k] = self.chain(None, T[k], 0)
        for j in range(6):
            c[21 + j] = self.chain(None, T[7 + j], 1)
        c[20] = self.chain(None, T[6], 1)
        c[13] = add(c[20], c[6])
        c[19] = self.chain(self.chain(None, T[5], 1), T[12], 0)
        c[12], c[19] = add(c[19], c[5]), add(c[19], c[26])
        for j in range(5):
            c[7 + j], c[14 + j] = self.op("mov", "b16", c[j]), self.op("sub", "d2", c[21 + j], c[j])
            lo, hi = self.span[c[7 + j]] = self.span[c[j]]
            self.span[c[14 + j]] = self.span[c[21 + j]]
            later += [lambda j=j, t=t: self.mac(c[7 + j], *t, 1) for t in T[j]] + [lambda j=j, t=t: self.mac(c[7 + j], *t, 0) for t in T[7 + j]]

            def join(j=j, lo=lo, hi=hi):
                self.f("add", c[14 + j], c[14 + j], c[7 + j])
                s, t = self.span[c[7 + j]], self.span[c[14 + j]]
                self.span[c[14 + j]] = s[0] - lo + t[0], s[1] - hi + t[1]
            later.append(join)
        x, y = self.halves(a[6:]) * 2 if a is b else self.halves(a[6:]) + self.halves(b[6:])
        self.mac(c[19], x, y, 0, 0, -1)
        d = self.halves(a[:6]) + [x]
        M = self.terms(d, d if a is b else self.halves(b[:6]) + [y], "middle" in self.sat)
        later += [lambda k=k, t=t: self.mac(c[7 + k], *t, 0, -1) for ks in ((0, 7, 1, 8), (2, 9, 3, 10), (4, 11, 5, 6)) for n in range(7) for k in ks for t in M[k][n:n + 1]]
        limb = lambda a, i, l: (a[i % 7].lo[2 * (i // 7) + l], a[i % 7].hi[2 * (i // 7) + l])
        ends = lambda k, l: [[x * y for x in limb(a, i, l) for y in limb(b, k - i, l)] + [0] * (a is b and 2 * i == k) for i in range(max(0, k - 13), min(k, 13) + 1)]
        least = lambda k, l: sum(0 if len(e) > 4 else min(e) for e in ends(k, l))
        return [Lanes(c[k], [least(k, l) for l in (0, 1)], [sum(map(max, ends(k, l))) for l in (0, 1)]) for k in range(27)], later

    def sra(self, acc, a, n=28):
        lo, hi = [x >> n for x in a.lo], [x >> n for x in a.hi]
        if acc is None:
            return Lanes(self.op("sshr", "d2", a.v, n), lo, hi)
        self.f("ssra", acc.v, a.v, n)
        acc.grow(lo, hi)
        return acc

    def mask(self, a, n=28): return Lanes(self.op("and", "b16", a.v, self.const(2**n - 1, 0, 2**n - 1, 0)), [0, 0], [2**n - 1] * 2)

    def term(self, c, t, half, k, sign, shifted, most=2**32 - 16):
        """c +- 2^k t, t unsigned"""
        two, t = "2" * half, t.s4 if half else t.s2
        if k == 0:
            self.f(("uaddw" if sign > 0 else "usubw") + two, c.v, c.v, t)
        elif shifted:
            self.f("add" if sign > 0 else "sub", c.v, c.v, self.op("ushll" + two, "d2", t, k))
        else:
            self.f(("umlal" if sign > 0 else "umlsl") + two, c.v, t, self.power(k))
        c.grow([min(0, sign * most << k)] * 2, [max(0, sign * most << k)] * 2)

    def mul(self, a, b):
        """14 columns that stand for the 27 over 2^196.  With x = 2^28, p + 1 = 2^4 x - 2^12 x^3 - 2^16 x^4 + 2^20 x^13 and x^14 = 2^8 - 2^12 x + 2^20 x^3 + 2^24 x^4."""
        c, later = self.columns(a, b)
        c, share = c + [None], -(-len(later) // 7)
        self.sra(c[20], c[19]); self.sra(c[21], c[20])
        y = self.op("ushr", "s2", self.op("shl", "s2", self.op("xtn", "s2", c[20].v.d2), 4), 24)          # what lies above bit 384 is folded too
        rest = [(7 + at, y, 0, k, s, False, 255) for at, k, s in ((0, 0, 1), (1, 4, -1), (3, 12, 1), (4, 16, 1))]
        c[19], c[20] = self.mask(c[19]), self.mask(c[20], 20)
        for i in range(7):
            n = self.op("uzp1", "s4", c[i].v, c[21 + i].v)
            t = self.op("shl", "s4", n, 4)
            todo = [(i + at, t, 0, k, s, m - 1 in self.shifts) for m, (at, k, s) in enumerate(((1, 0, 1), (3, 8, -1), (4, 12, -1), (13, 16, 1)))]
            if i < 6:
                self.sra(c[i + 1], c[i])
                c[22 + i] = self.sra(c[22 + i], c[21 + i])
                todo += [(i + at, t, 1, k, s, 3 + m in self.shifts) for m, (at, k, s) in enumerate(((7, 4, 1), (8, 8, -1), (10, 16, 1), (11, 20, 1)))]
            for x in todo:
                rest.append(x) if x[0] >= 7 else self.term(c[x[0]], *x[1:])
            for step in later[share * i:share * (i + 1)]:
                step()
        self.sra(c[7], c[6])
        for x in sorted(rest, key=lambda x: (x[0] % 7, x[0])):
            self.term(c[x[0]], *x[1:])
        h = c[27]
        for at, k, s in ((13, 8, 1), (14, 12, -1), (16, 20, 1), (17, 24, 1)):
            if min(h.lo) >= -2**31 and max(h.hi) < 2**31:
                self.f("smlal2" if s > 0 else "smlsl2", c[at].v, n.s4, self.power(k))
            else:
                self.f("add" if s > 0 else "sub", c[at].v, c[at].v, self.op("shl", "d2", h.v, k))
            c[at].grow(*zip(*[sorted((s * a << k, s * b << k)) for a, b in zip(h.lo, h.hi)]))
        return c[7:21]

    def carry(self, c):
        """Limbs below 2^28, but for limbs 7 and 13, by two chains side by side."""
        c, out = [Lanes(x.v, x.lo, x.hi) for x in c], [None] * 7

        def narrow(i, high=True):
            n = self.op("uzp1", "s4", c[i].v, c[i + 7].v)
            n = self.f.op("bic", "#0xf0", "lsl #24", cls="v", form="s4", tied=n) if high else self.op("and", "b16", n, self.const(B - 1, B - 1, -1, -1))
            out[i] = Lanes(n, [0, 0] + ([0, 0] if high else c[i + 7].lo), [B - 1] * 2 + ([B - 1] * 2 if high else c[i + 7].hi))
        self.sra(c[7], c[6]); c[6] = self.mask(c[6])
        for i in range(6):
            self.sra(c[i + 1], c[i]); self.sra(c[i + 8], c[i + 7])
            if i:
                narrow(i)
        c[7] = self.sra(self.mask(c[7]), c[6])
        narrow(6, False); narrow(0, False)
        return out

    def wide(self, c, a, sign=1):
        """columns +- limbs"""
        out = []
        for k, x in enumerate(c):
            y, h = a[k % 7], k // 7
            v = self.op(("saddw" if sign > 0 else "ssubw") + "2" * h, "d2", x.v, y.v.s4 if h else y.v.s2)
            lo, hi = y.lo[2 * h:2 * h + 2], y.hi[2 * h:2 * h + 2]
            out.append(Lanes(v, plus(x.lo, lo) if sign > 0 else minus(x.lo, hi), plus(x.hi, hi) if sign > 0 else minus(x.hi, lo)))
        return out


class Single:
    """The same products by 32-bit multiply-adds."""
    def __init__(self, f): self.f = f

    def element(self, a, l, shift=0):
        """The limbs of element l of a pair that lies in memory, shifted down (exactly)."""
        out = []
        for i in range(14):
            x, k = a[i % 7], 2 * (i // 7) + l
            v = self.f.at(x.mem + 4 * k, "x", ("ldrsw", "x"), 4)
            out.append(Lanes(self.f.op("asr", v, shift) if shift else v, [x.lo[k] >> shift], [x.hi[k] >> shift]))
        return out

    def add(self, a, b, by=0, sign=1):
        """a +- b 2^by"""
        lo, hi = sorted(sign * (x[0] << by if by >= 0 else x[0] >> -by) for x in (b.lo, b.hi))
        name = "lsl" if by > 0 else "asr"
        if a is None:
            return Lanes(self.f.op(name, b.v, abs(by)), [lo], [hi])
        return Lanes(self.f.op("add" if sign > 0 else "sub", a.v, b.v, *[f"{name} #{abs(by)}"] * bool(by)), [a.lo[0] + lo], [a.hi[0] + hi])

    def total(self, acc, terms, sign=1):
        for x, y in terms:
            assert max(map(abs, x.lo + x.hi + y.lo + y.hi)) < 2**31
            acc = self.f.op("smull", x.v.w, y.v.w) if acc is None else self.f.op("smaddl" if sign > 0 else "smsubl", x.v.w, y.v.w, acc)
        return acc

    def columns(self, a, b):
        """A function that gives column k when it is wanted: of a square directly, of a product by one level of Karatsuba."""
        def bound(k):
            e = [[x * y for x in a[i].lo + a[i].hi for y in b[k - i].lo + b[k - i].hi] for i in range(14) if 0 <= k - i < 14]
            return [sum(map(min, e))], [sum(map(max, e))]
        if a is b:
            def column(k):
                cross = self.total(None, [(a[i], a[k - i]) for i in range(14) if i < k - i < 14])
                return Lanes(self.total(cross and self.f.op("add", cross, cross), [(a[k // 2],) * 2] * (k % 2 == 0)), *bound(k))
            return column
        terms = lambda a, b: lambda k: [(a[i], b[k - i]) for i in range(7) if 0 <= k - i < 7]
        P, Q, c = terms(a[:7], b[:7]), terms(a[7:], b[7:]), {}
        for j in range(7):
            U = self.total(self.total(None, Q(j)), P(7 + j))
            c[j] = self.total(None, P(j))
            c[7 + j] = self.f.op("add", U, c[j])
            if j < 6:
                c[21 + j] = self.total(None, Q(7 + j))
            c[14 + j] = self.f.op("add", U, c[21 + j]) if j < 6 else U
        M = terms(*([self.add(x, y, sign=-1) for x, y in zip(e[:7], e[7:])] for e in (a, b)))
        return lambda k: Lanes(self.total(c[k], M(k - 7), -1) if 7 <= k < 20 else c[k], *bound(k))

    def mask(self, a, n=28): return Lanes(self.f.op("and", a.v, 2**n - 1), [0], [2**n - 1])

    def mul(self, a, b, up=0):
        """limbs of a b / 2^196, times 2^up"""
        column, c = self.columns(a, b), {}
        get = lambda k: c[k] if k in c else c.setdefault(k, column(k))
        for k in (19, 20):
            c[k + 1] = self.add(get(k + 1), get(k), -28)
        y = Lanes(self.f.op("ubfx", c[20].v, 20, 8), [0], [255])
        c[19], c[20] = self.mask(c[19]), self.mask(c[20], 20)
        for at, k, s in ((7, 0, 1), (8, 4, -1), (10, 12, 1), (11, 16, 1)):
            c[at] = self.add(get(at), y, k, s)
        for i in range(7):
            q = self.mask(get(i))
            c[i + 1] = self.add(self.add(get(i + 1), c[i], -28), q, 4)
            if i < 6:
                c[22 + i] = self.add(get(22 + i) if i < 5 else None, c[21 + i], -28)
            h = self.mask(c[21 + i]) if i < 6 else c[27]
            for at, t, k, s in ((3, q, 12, -1), (4, q, 16, -1), (13, q, 20, 1), (7, h, 8, 1), (8, h, 12, -1), (10, h, 20, 1), (11, h, 24, 1)):
                c[i + at] = self.add(get(i + at), t, k, s)
        out = []
        for i in range(7, 20):
            c[i + 1] = self.add(get(i + 1), get(i), -28)
            out.append(Lanes(self.f.op("ubfiz", c[i].v, up, 28), [0], [B - 1 << up]) if up else self.mask(c[i]))
        return out + [self.add(None, c[20], up) if up else c[20]]
