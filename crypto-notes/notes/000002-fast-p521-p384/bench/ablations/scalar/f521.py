"""p = 2^521 - 1 on nine limbs of 58 bits (the last: 57), in purely scalar code: multiplications of 81, 54, 45 and 36 word products, squarings of 45 and 36.

A limb is a word with a range, which may reach below zero; an element may carry a sign that has not been applied yet.  Factors of unsigned products are
biased by a multiple of p.  Columns are sums of 128 bits; every range is followed by intervals, and a sum that may not fit stops the generator."""
from dag import *
P = (1 << 521) - 1; WIDTH = [58] * 8 + [57]; UNIT = [(1 << w) + (1 << 16) for w in WIDTH]


class Mag(tuple):
    """(below, above): limb i lies in -below UNIT[i] .. above UNIT[i].  For columns: ('wide', bits)."""
    def __lt__(s, o): return s != o and s[0] != "wide" and o[0] != "wide" and s[0] <= o[0] and s[1] <= o[1]
    def __add__(s, k): return Mag((s[0], s[1] + k))


class W:
    """A word and its range."""
    def __init__(s, v, lo, hi):
        assert -(1 << 63) <= lo <= hi < (1 << 64 if lo >= 0 else 1 << 63), "a word out of range"
        s.v, s.lo, s.hi = v, lo, hi
        if v.kind == "t": v.top = min(v.top, hi) if lo >= 0 else M64


class El:
    def __init__(s, limbs, sign=1, wide=None):
        s.l, s.sign, s.wide, s.memo = limbs, sign, wide, {}
        s.w = [x.v for x in limbs] if not wide else limbs
        s.top = Mag(("wide", wide)) if wide else Mag((max(-(x.lo // u) for x, u in zip(limbs, UNIT)), max(-(-x.hi // u) for x, u in zip(limbs, UNIT))))


class Col:
    """A sum of 128 bits.  hi bounds its true value, which is not negative; partial sums may wrap if a term is subtracted."""
    alt = 0                                             # how the search first writes the two additions: 0 add, adc; 13 clc, adcx, adcx
    def __init__(s, b): s.b, s.g, s.hi, s.minus = b, b.group(), 0, False
    def put(s, lo, hi, sign=1):
        s.b.acc(s.g, lo, hi, sign); s.minus |= sign < 0; s.g["nodes"][-1].alt = Col.alt
    def product(s, x, y, sign=1):
        if x.lo >= 0 and y.lo >= 0: s.put(*s.b.mul(x.v, y.v), sign)
        else:
            assert x.hi < 1 << 63 and y.hi < 1 << 63; s.put(*s.b.mul(x.v, y.v, signed=True), sign); s.minus = True
    def take(s, o, sign=1): s.put(o.g["lo"], o.g["hi"], sign); s.minus |= o.minus
    def seal(s):
        assert s.hi < 1 << 128, "a column does not fit"
        for n in s.g["nodes"]: n.zout = int(not s.minus)
        return s.g["lo"], s.g["hi"]


def stairs(rng, forms):
    """The limbs s[i] 2^width - s[i - 1] of a multiple of p, as low as keeps every form (its leading limb, {limb: coefficient}) from being negative."""
    s = [0] * 9; K = lambda i: (s[i] << WIDTH[i]) - s[i - 1]
    while True:
        low = next((lead for lead, f in forms if sum(c * (K(i) + rng[i][c < 0]) for i, c in f.items()) < 0), None)
        if low is None: return [K(i) for i in range(9)]
        s[low] += 1; assert s[low] < 130, "stairs too high"
ONE_ = [(i, {i: 1}) for i in range(8, -1, -1)]
BLOCKS = ONE_ + [(i, {i: 1, j: -1}) for i in range(5, -1, -1) for j in range(i + 3, 9, 3)]
NEST = BLOCKS + [(i, {i: 1, j: -1}) for i in range(7, -1, -1) for j in range(i + 1, i - i % 3 + 3)] + [(i, {i: 1, j: -1, i + d: -1, j + d: 1}) for i in range(4, -1, -1) for j in range(i + 3, 9, 3) for d in range(1, 3 - i % 3)]
DOWN = ONE_ + [(i, {i: 1, j: -1}) for i in range(7, -1, -1) for j in range(i + 1, 9)]
UP = ONE_ + [(i, {i: 1, j: -1}) for i in range(1, 9) for j in range(i)]


class F521:
    W, p, T, L, scratch, unit, low = 9, P, Mag((0, 1)), Mag((0, 4)), 1280, 1, 0
    results = "r8 r9 r10 r11 r12 r13 r14 r15 rbx".split()
    def __init__(s, mul="s81", sqr="s45", close="blocks", shift="shrd", mask="and", lazy=1, share=0, loose=4, acc=0):
        Col.alt = acc
        s.mul, s.sqr, s.close, s.shift, s.mask, s.lazy, s.share = mul, sqr, close, shift, mask, lazy, share
        s.L = Mag((0, loose)); s.plans, s.widest = {}, {}
    calling = 0
    def sharing(s): return s.share and s.calling
    def words(s, v): return [v >> 58 * i & (1 << WIDTH[i]) - 1 for i in range(9)]
    def value(s, w): return sum((x - (x >> 63 << 64)) << 58 * i for i, x in enumerate(w))
    def within(s, w, top): return all(-top[0] * u <= x - (x >> 63 << 64) <= top[1] * u for x, u in zip(w, UNIT))
    def join(s, a, c): return a if a[0] == "wide" and c[0] != "wide" else c if c[0] == "wide" and a[0] != "wide" else Mag(("wide", max(a[1], c[1]))) if a[0] == "wide" else Mag((max(a[0], c[0]), max(a[1], c[1])))
    def sample(s, rng, top, hard):
        pick = lambda u: rng.randint(-top[0] * u, top[1] * u) if not hard else rng.choice([-top[0] * u, top[1] * u, top[1] * u, 0, 1, (1 << 57) - 1, rng.randint(-top[0] * u, top[1] * u)][:2 if hard > 1 else 7])
        return [pick(u) & M64 for u in UNIT]
    def load(s, b, at, top, base=None):
        if top[0] == "wide": return El([b.mem(at + 8 * i, base) for i in range(18)], wide=top[1])
        assert max(top) < 31
        return El([W(b.mem(at + 8 * i, base, top=M64 if top[0] else top[1] * u), -top[0] * u, top[1] * u) for i, u in enumerate(UNIT)])
    def store(s, b, e, at, base=None):
        if e.sign < 0: u = s.lifted(b, e); e.l, e.w, e.top, e.sign, e.memo = u.l, u.w, u.top, 1, u.memo
        for i, v in enumerate(e.w): b.store(v, at + 8 * i, base)
    def constant(s, b, v): return El([W(b.const(x), x, x) for x in s.words(v % P)])
    def fresh(s, w, top): return El([W(v, -top[0] * u, top[1] * u) for v, u in zip(w, UNIT)])
    def cls(s, e, linear): return s.L if s.sharing() and e.top < s.L else e.top
    def ready(s, b, pr, lin):
        """Operands as a routine takes them: without signs."""
        up = lambda e: e if e.wide else s.lifted(b, e)
        if s.sharing():                                     # one routine for each shape: factors go into operands, and large operands are carried
            fit = lambda e: e if e.top < s.L or e.top == s.L else e.memo.setdefault("tight", None) or e.memo.__setitem__("tight", s.tighten(b, e)) or e.memo["tight"]
            pr = [(k, fit(up(a)), fit(up(a))) if a is c else (1, fit(up(a)), fit(s.lifted(b, c, k=k))) for k, a, c in pr]
        return [(k, up(a), up(c)) for k, a, c in pr], [(k, up(a)) for k, a in lin]
    def arrange(s, pr, lin):
        negate = all(k < 0 for k, _, _ in pr) and (bool(pr) or max(lin.values()) < 0); out = []
        if negate: pr, lin = [(-k, a, c) for k, a, c in pr], {n: -k for n, k in lin.items()}
        for k, a, c in pr:
            if k < 0 and a != c:
                if min(a.values()) < 0 < min(c.values()): a = {n: -v for n, v in a.items()}
                else: c = {n: -v for n, v in c.items()}
                k = -k
            out.append((k, a, c))
        return out, lin, negate

    # -- words
    def add(s, b, x, y): return W(b.add(x.v, y.v), x.lo + y.lo, x.hi + y.hi)
    def sub(s, b, x, y): return W(b.sub(x.v, y.v), x.lo - y.hi, x.hi - y.lo)
    def addk(s, b, x, k, y):
        """x + k y"""
        return W(b.op("lea", x.v, y.v, scale=k), x.lo + k * y.lo, x.hi + k * y.hi) if k in (2, 4, 8) else s.add(b, x, s.times(b, y, k))
    def times(s, b, x, k):
        if k == 1: return x
        memo = b.__dict__.setdefault("multiples", {}); key = (x.v.id, k)
        if key not in memo:
            if k & k - 1 == 0: r = W(b.shl(x.v, k.bit_length() - 1), k * x.lo, k * x.hi)
            elif k in (3, 5, 9): r = s.addk(b, x, k - 1, x)
            elif k % 2 == 0: r = s.times(b, s.times(b, x, k // 2 if k % 4 else k // 4), 2 if k % 4 else 4)
            else: q = next(q for q in (9, 3, 5) if k % q == 0); r = s.times(b, s.times(b, x, k // q), q)
            memo[key] = r
        return memo[key]
    def plus(s, b, x, c): return x if c == 0 else W(b.add(x.v, c), x.lo + c, x.hi + c)

    # -- linear steps, limb by limb
    @piece
    def combine(s, b, terms, exact=False):
        """terms: (coefficient, element)"""
        terms = [(k * e.sign, e) for k, e in terms if k]; sign = 1 if max(k for k, _ in terms) > 0 else -1
        if len(terms) == 1 and abs(terms[0][0]) == 1 and not exact:
            e = terms[0][1]
            if terms[0][0] == e.sign: return e
            return e.memo.setdefault("minus", El(e.l, -e.sign))
        plus = sorted(((k * sign, e) for k, e in terms if k * sign > 0), key=lambda t: (t[0] in (2, 4, 8), t[0])); minus = sorted(((-k * sign, e) for k, e in terms if k * sign < 0), key=lambda t: (t[0] in (2, 4, 8), t[0]))
        def total(ts, i):
            acc = s.times(b, ts[0][1].l[i], ts[0][0])
            for k, e in ts[1:]: acc = s.addk(b, acc, k, e.l[i])
            return acc
        scaled = len(minus) > 1 and max(k for k, _ in minus) > 1; out = []
        for i in range(9):
            acc = total(plus, i)
            if scaled: acc = s.sub(b, acc, total(minus, i))
            else:
                for k, e in minus: acc = s.sub(b, acc, s.times(b, e.l[i], k))
            out.append(acc)
        r = El(out, sign)
        return s.tighten(b, r) if exact else r
    def linear(s, b, lf, env, exact=False): return s.combine(b, [(k, env[n]) for n, k in lf.items()], exact)
    @piece
    def lifted(s, b, e, shape=None, k=1):
        """k e plus a multiple of p, so that no limb is negative; shape lists differences of limbs that may not be negative either."""
        key = ("lift", shape and id(shape), k)
        if key in e.memo: return e.memo[key]
        rng = [(k * x.lo, k * x.hi) if e.sign > 0 else (-k * x.hi, -k * x.lo) for x in e.l]
        if shape is None and e.sign > 0 and min(lo for lo, _ in rng) >= 0: K = [0] * 9
        else:
            base = max(0, max(-((lo - 64) // (1 << w)) for (lo, _), w in zip(rng, WIDTH))) if min(lo for lo, _ in rng) < 0 else 0
            K = [base * ((1 << w) - 1) for w in WIDTH] if shape is None else stairs(rng, shape)
        if e.sign > 0 and k in (2, 4, 8) and len(set(K)) < 3 and K[0]: out = [s.addk(b, W(b.const(c), c, c), k, x) for x, c in zip(e.l, K)]
        elif e.sign > 0: out = [s.plus(b, s.times(b, x, k), c) for x, c in zip(e.l, K)]
        else: out = [s.sub(b, W(b.const(c), c, c), s.times(b, x, k)) for x, c in zip(e.l, K)]
        assert min(x.lo for x in out) >= 0
        r = e if out == e.l else El(out); e.memo[key] = r; return r
    def split(s, b, x, w):
        """the low w bits of a word that is not negative, and the rest"""
        up = W(b.op("shrx", x.v, w) if s.shift == "shx" else b.shr(x.v, w), 0, x.hi >> w)
        return s.low_bits(b, x.v, w), up
    def low_bits(s, b, v, w):
        m = (1 << w) - 1
        return W(b.op("bzhi", v, w) if s.mask == "bzhi" else b.op("andn", ~m, v) if s.mask == "andn" else b.op("and", v, m), 0, m)
    @piece
    def tighten(s, b, e):
        if e.sign > 0 and not e.top[0] and e.top[1] <= 1: return e
        parts = [s.split(b, x, w) for x, w in zip(s.lifted(b, e).l, WIDTH)]
        return El([s.add(b, parts[i][0], parts[i - 1][1]) for i in range(9)])
    @piece
    def half(s, b, e):
        e = s.lifted(b, e); bit = lambda x, n: W(b.shl(b.op("and", x.v, 1, top=1), n), 0, 1 << n)
        return El([s.add(b, W(b.shr(e.l[i].v, 1), 0, e.l[i].hi >> 1), bit(e.l[(i + 1) % 9], WIDTH[i] - 1)) for i in range(9)])
    def pick(s, b, bit, u, v):
        u, v = s.lifted(b, u), s.lifted(b, v); c = b.bit(bit)
        return El([W(b.op("cmovc", x.v, y.v, cin=c), 0, max(x.hi, y.hi)) for x, y in zip(u.l, v.l)])

    # -- products.  T[m] = a[m], or 2 a[m + 9] for m < 0; column k is the sum of T[k - j] b[j].
    @staticmethod
    def bound(cols, a, c, k=1):
        for i in range(9):
            for j in range(9): cols[(i + j) % 9].hi += k * a[i].hi * c[j].hi * (1 + (i + j > 8))
    def toeplitz(s, b, a):
        return lambda m: a.l[m] if m >= 0 else s.times(b, a.l[m + 9], 2)
    def schoolbook(s, b, cols, a, c, k, later):
        a, c = s.lifted(b, a), s.lifted(b, c, k=k); T = s.toeplitz(b, a); s.bound(cols, a.l, c.l)
        def part(ks):
            start = len(b.nodes)
            for j in range(9):
                for q in ks: cols[q].product(c.l[j], T(q - j))
            b.unit(start, 0)
        for g in range(3): later[g].append(lambda g=g: part(range(3 * g, 3 * g + 3)))
    @piece
    def block(s, b, M, v, out, sign=1):
        """out += M v for a Toeplitz matrix of three rows, M(-2) .. M(2): nine word products, or six"""
        if s.mul != "n36":
            for y in range(3):
                for x in range(3): out[x].product(v[y], M(x - y), sign)
            return
        mid = s.add(b, M(-1), M(0)); prod = lambda x, y: b.mul(x.v, y.v); d = lambda i, j: s.nonneg(b, v, i, j)
        out[0].product(v[2], s.add(b, mid, M(-2))); out[1].product(v[1], s.add(b, mid, M(1))); out[2].product(v[0], s.add(b, s.add(b, M(0), M(1)), M(2)))
        for (i, j), m, (p, sp), (q, sq) in (((1, 2), -1, (0, 1), (1, -1)), ((0, 2), 0, (0, 1), (2, -1)), ((0, 1), 1, (1, 1), (2, -1))):
            e = prod(d(i, j), M(m)); out[p].put(*e, sp); out[q].put(*e, sq); out[p].minus = out[q].minus = True
    def nonneg(s, b, v, i, j):
        r = s.sub(b, v[i], v[j])
        if hasattr(v[i], "form"): r = W(r.v, *s.span({n: v[i].form.get(n, 0) - v[j].form.get(n, 0) for n in range(9)}, v[i].of))
        assert r.lo >= 0 or s.mul == "t54i"; return r
    @staticmethod
    def span(form, l): return sum(k * (l[n].lo if k > 0 else l[n].hi) for n, k in form.items()), sum(k * (l[n].hi if k > 0 else l[n].lo) for n, k in form.items())
    def sides(s, b, a, c, k):
        a = s.lifted(b, a); T = s.toeplitz(b, a); c = s.lifted(b, c, {"t54": BLOCKS, "n36": NEST}.get(s.mul), k)
        def rows(m):                                    # T[m - 3] + T[m] + T[m + 3]; three places lower one more limb is doubled
            if ("rows", m) not in a.memo: a.memo["rows", m] = s.add(b, s.add(b, T(m - 3), T(m)), T(m + 3)) if m >= 3 else s.add(b, rows(m + 3), a.l[m + 6])
            return a.memo["rows", m]
        def diff(i, j):
            if ("diff", i, j) not in c.memo:
                c.memo["diff", i, j] = r = [s.nonneg(b, c.l, i + y, j + y) for y in range(3)]
                for y, x in enumerate(r): x.form, x.of = {i + y: 1, j + y: -1}, c.l
            return c.memo["diff", i, j]
        return a, c, T, rows, diff
    def three_ways(s, b, cols, muls, later):
        """columns 0-2 = E + F + S r, 3-5 = H - E + S q, 6-8 = S p - F - H, for b = (p, q, r)"""
        parts = [s.sides(b, a, c, k) for k, a, c in muls]; shared = []
        for a, c, T, rows, diff in parts: s.bound(cols, a.l, c.l)
        for at, i, j in ((-3, 3, 6), (0, 0, 6), (3, 0, 3)):
            e = [Col(b) for _ in range(3)]; shared.append(e)
            for a, c, T, rows, diff in parts: s.block(b, lambda m: T(at + m), diff(i, j), e)
            for x in e:
                if s.mul != "t54" or len(parts) > 2: x.minus = True
                x.seal()
        E, F, H = shared
        def own(g):
            for a, c, T, rows, diff in parts: s.block(b, lambda m: rows(3 * g - 3 + m), c.l[6 - 3 * g:9 - 3 * g], cols[3 * g:3 * g + 3])
        def rest(g):
            start = len(b.nodes)
            for x in range(3):
                for e, sign in (((E, 1), (F, 1)), ((H, 1), (E, -1)), ((F, -1), (H, -1)))[g]: cols[3 * g + x].take(e[x], sign)
            b.unit(start, 0)
        for g in range(3): later[g].append(lambda g=g: own(g)); later[g + 3].append(lambda g=g: rest(g))
    @piece
    def ring(s, b, x, y, out, shift=0, sign=1, k=1):
        """out += k u^shift x y in Z[u]/(u^3 - 2); six word products for a squaring"""
        for i in range(3):
            for j in range(3):
                if x is y and j < i: continue
                e = i + j + shift; w = k * (1 << e // 3) * (2 if x is y and i != j else 1); u = 2 if x is y and w % 4 == 0 else 1
                out[e % 3].product(s.times(b, x[i], u), s.times(b, y[j], w // u), sign)
    def turn(s, out, e, sign=1):
        """out += u e"""
        out[1].take(e[0], sign); out[2].take(e[1], sign); out[0].take(e[2], sign); out[0].take(e[2], sign)
    def tower(s, b, cols, muls, after):
        C = [cols[i::3] for i in range(3)]; Q = [[Col(b) for _ in range(3)] for _ in range(3)]; sums = lambda e, i, j: e.memo.setdefault(("pair", i, j), None) or e.memo.__setitem__(("pair", i, j), [s.add(b, e.l[i + 3 * y], e.l[j + 3 * y]) for y in range(3)]) or e.memo["pair", i, j]
        ops = [(s.lifted(b, a), s.lifted(b, c, k=k)) for k, a, c in muls]
        for a, c in ops: s.bound(cols, a.l, c.l)
        for i in range(3):
            for a, c in ops: s.ring(b, c.l[i::3], a.l[i::3], Q[i])
            for x in Q[i]: x.seal()
        for i, j, to, shift in ((0, 1, 1, 0), (0, 2, 2, 0), (1, 2, 0, 1)):
            for a, c in ops: s.ring(b, sums(c, i, j), sums(a, i, j), C[to], shift)
        def rest():
            for x in range(3):
                C[1][x].take(Q[0][x], -1); C[1][x].take(Q[1][x], -1); C[2][x].take(Q[1][x]); C[2][x].take(Q[0][x], -1); C[2][x].take(Q[2][x], -1); C[0][x].take(Q[0][x])
            s.turn(C[1], Q[2]); s.turn(C[0], Q[1], -1); s.turn(C[0], Q[2], -1)
        after.append(rest)
    def symmetric(s, b, cols, muls):
        """a_i b_j + a_j b_i = a_i b_i + a_j b_j - (a_i - a_j)(b_i - b_j); the differences have signs (g45i), or stairs that go opposite ways give them one."""
        signed = s.mul == "g45i"; ops = [(s.lifted(b, a, None if signed else UP), s.lifted(b, c, None if signed else DOWN, k)) for k, a, c in muls]; d = [Col(b) for _ in range(9)]
        for a, c in ops: s.bound(cols, a.l, c.l)
        for i in range(9):
            for a, c in ops: d[i].product(a.l[i], c.l[i])
            d[i].seal()
        Z = Col(b)
        for x in d: Z.take(x)
        Z.seal()
        def gap(e, i, j, w):
            if ("gap", i, j, w) not in e.memo: e.memo["gap", i, j, w] = s.sub(b, s.times(b, e.l[i], w), s.times(b, e.l[j], w))
            return e.memo["gap", i, j, w]
        for k in range(8, -1, -1):                      # the sum of d[i], twice for i > k
            if k < 8: Y = Col(b); Y.take(Z); Y.take(d[k + 1]); Y.seal(); Z = Y
            cols[k].take(Z)
            for i in range(9):
                j = (k - i) % 9
                if i > j:
                    for a, c in ops:
                        x, y = gap(a, i, j, 1 + (i > k)), gap(c, j, i, 1); assert signed or min(x.lo, y.lo) >= 0
                        if signed: cols[k].put(*b.mul(x.v, y.v, signed=True)); cols[k].minus = True
                        else: cols[k].product(x, y)
    def square(s, b, cols, a, k, later, after):
        a = s.lifted(b, a); s.bound(cols, a.l, a.l, k)
        if s.sqr == "s45":
            def part(g):
                start = len(b.nodes); left = {(min(i, (q - i) % 9), max(i, (q - i) % 9)) for i in range(9) for q in range(3 * g, 3 * g + 3)}
                while left:                             # the limb that serves most of the remaining word products is the next multiplier
                    i = max(range(9), key=lambda i: (sum(i in t for t in left), i)); mine = sorted(t for t in left if i in t); left -= set(mine)
                    for t in mine:
                        j = t[0] + t[1] - i; w = k * (1 + (i != j)) * (1 + (i + j > 8)); e = (w & -w).bit_length() - 1; x = w & -w if w & w - 1 else 1 << (e + 1) // 2
                        if w == 2 and i == 0 and j: cols[j].product(a.l[0], s.times(b, a.l[j], 2))
                        else: cols[(i + j) % 9].product(s.times(b, a.l[i], x), s.times(b, a.l[j], w // x))
                b.unit(start, 0)
            for g in range(3): later[g].append(lambda g=g: part(g))
            return
        A = [a.l[i::3] for i in range(3)]; C = [cols[i::3] for i in range(3)]; U, V, D = ([Col(b) for _ in range(3)] for _ in range(3))
        s.ring(b, A[2], [s.addk(b, x, 2, y) for x, y in zip(A[2], A[1])], U, k=k); s.ring(b, A[0], [s.addk(b, x, 2, y) for x, y in zip(A[0], A[1])], V, k=k)
        s.ring(b, A[0], A[0], D, k=k); s.ring(b, A[2], A[2], D, 1, -1, k)
        S = [s.add(b, s.add(b, x, y), z) for x, y, z in zip(*A)]; s.ring(b, S, S, C[2], k=k)
        for x in U + V + D: x.seal()
        def rest():
            s.turn(C[0], U)
            for x in range(3): C[1][x].take(V[x]); C[0][x].take(D[x]); C[1][x].take(D[x], -1); C[2][x].take(U[x], -1); C[2][x].take(V[x], -1)
        after.append(rest)

    # -- columns to limbs
    @piece
    def carry(s, b, col, w):
        lo, hi = col.seal(); top = col.hi >> w; more = W(b.shr(hi, w), 0, top >> 64) if top > M64 else None
        if s.shift == "shrd": c = b.op("shld", hi, lo, imm=64 - w)
        else: c = b.add(b.shl(hi, 64 - w), b.op("shrx", lo, w, top=M64 >> w) if s.shift == "shx" else b.shr(lo, w))
        return s.low_bits(b, lo, w), (W(c, 0, min(top, M64)), more, top)
    def closing(s, b, cols, t):
        """A generator: each step closes one column.  t: limbs that are added on the way."""
        starts = {"serial": [0], "blocks": [0, 3, 6], "par": range(9)}[s.close]; out, over = [None] * 9, [None] * 9
        def into(col, c, extra):
            own = None
            for k, x in extra:
                if c and not c[1] and c[0].hi + k * x.hi <= M64: c = (s.addk(b, c[0], k, x), None, c[2] + k * x.hi)
                else: own = s.addk(b, own, k, x) if own else s.times(b, x, k)
            if own: col.put(own.v, 0); col.hi += own.hi
            if c: col.put(c[0].v, c[1].v if c[1] else 0); col.hi += c[2]
        for k in range(9):
            if k not in starts: into(cols[k], over[k - 1], t[k])
            out[k], over[k] = s.carry(b, cols[k], WIDTH[k]); yield None
        up = {}
        for k in starts:
            c, more, top = over[k - 1]; extra = [(1, out[k])] + t[k]
            if not more and top + sum(q * x.hi for q, x in extra) <= M64:
                for q, x in extra: c = s.addk(b, c, q, x)
                out[k], up[k] = s.split(b, c, WIDTH[k])
            else: col = Col(b); into(col, over[k - 1], extra); out[k], (up[k], more, _) = s.carry(b, col, WIDTH[k]); assert not more
        for k in starts: out[(k + 1) % 9] = s.add(b, out[(k + 1) % 9], up[k])
        yield El(out)

    def wide(s, b, products): return s.fused(b, products, [], False, False, None, True)
    def fused(s, b, products, lin, negate, exact, tail=None, stop=False):
        cols = [Col(b) for _ in range(9)]; later = [[] for _ in range(6)]; after = []; sign = -1 if negate else 1
        wides = [(k, e) for k, e in lin if e.wide]; lin = [t for t in lin if not t[1].wide]; muls = []
        signs = {1 if a is c else a.sign * c.sign for k, a, c in products}
        if signs == {-1} and not wides and not stop:    # signs that have waited go to the result
            sign = -sign; lin = [(-k, e) for k, e in lin]; bare = lambda e: e if e.sign > 0 else e.memo.setdefault("minus", El(e.l))
            products = [(k, bare(a), bare(c)) for k, a, c in products]
        for k, a, c in products:
            assert k > 0
            if a.sign < 0 and c.sign < 0 or a is c and a.sign < 0: same = a is c; a = a.memo.setdefault("minus", El(a.l)); c = a if same else c.memo.setdefault("minus", El(c.l))
            if a is c and s.sqr != "mul": s.square(b, cols, a, k, later, after); continue
            has = lambda e: any(q[0] == "rows" for q in s.peek(e))
            if has(c) and not has(a): a, c = c, a
            muls.append((k, a, c))
        if muls:
            if s.mul == "s81":
                for k, a, c in muls: s.schoolbook(b, cols, a, c, k, later)
            elif s.mul == "k54": s.tower(b, cols, muls, after)
            elif s.mul[0] == "g": after.insert(0, lambda: s.symmetric(b, cols, muls))
            else: s.three_ways(b, cols, muls, later)
        def put_wides(ks):
            for k, e in sorted(wides, key=lambda t: -t[0]):
                for q in ks:
                    if k < 0:                           # a multiple of p keeps the column from going below zero
                        c = (-k << e.wide - 57) * ((1 << WIDTH[q]) - 1) * 2; cols[q].put(c & M64, c >> 64); cols[q].hi += c
                    else: cols[q].hi += k << e.wide
                    for _ in range(abs(k)): cols[q].put(e.w[2 * q], e.w[2 * q + 1], 1 if k > 0 else -1)
        if lin and all(k * e.sign in (1, 2, 4, 8) and not e.top[0] for k, e in lin): t = [[(abs(k), e.l[i]) for k, e in lin] for i in range(9)]
        else: t = [[(1, x)] for x in s.lifted(b, s.combine(b, lin)).l] if lin else [[]] * 9
        run = None if stop else s.closing(b, cols, t)
        if after:
            for f in later[0] + later[1] + later[2]: f()
            put_wides(range(9))
            for f in after + later[3] + later[4] + later[5]: f()
        for g in range(3):
            if not after:
                for f in later[g]: f()
                put_wides(range(3 * g, 3 * g + 3))
                for f in later[g + 3]: f()
            for _ in range(0 if stop else 3): next(run)
        if stop: assert not negate; return El([v for c in cols for v in c.seal()], wide=max(c.hi for c in cols).bit_length())
        r = next(run); r.sign = sign; return r
    def peek(s, e):
        u = e.memo.get(("lift", None, 1)); return u.memo if u else {}
    def line(s, b, products, lin, negate=False, exact=True, fused=None):
        """exact: linear terms are added during carry propagation; else limb by limb after carry propagation."""
        fused = fused or s.fused; inside = [t for t in lin if t[1].wide or exact and not s.sharing()]; rest = [t for t in lin if t not in inside]; k = 1
        if s.sharing() and len(products) == 1 and products[0][1] is products[0][2] and not inside: k, a, _ = products[0]; products = [(1, a, a)]
        products = s.fitted(b, products, inside); r = fused(b, products, inside, False, exact)
        r = s.combine(b, [(k, r)] + rest, exact and bool(rest or k > 1) and s.sharing())
        return r.memo.setdefault("minus", El(r.l, -r.sign)) if negate else r
    def fitted(s, b, products, lin):
        """Operands are carried, the largest first, until the columns fit."""
        while True:
            els = list({id(e): e for e in [x for _, a, c in products for x in (a, c)] + [a for _, a in lin]}.values()); ix = {id(e): i for i, e in enumerate(els)}
            key = (tuple((k, ix[id(a)], ix[id(c)]) for k, a, c in products), tuple((k, ix[id(a)]) for k, a in lin), tuple((e.top, e.sign) for e in els))
            if key not in s.plans:
                try:
                    t = Block("trial"); q = [s.load(t, 256 * i, e.top) for i, e in enumerate(els)]
                    for x, e in zip(q, els): x.sign = e.sign
                    s.fused(t, [(k, q[i], q[j]) for k, i, j in key[0]], [(k, q[i]) for k, i in key[1]], False, True); s.plans[key] = True
                except AssertionError: s.plans[key] = False
            if s.plans[key]: return products
            big = max((x for _, a, c in products for x in (a, c)), key=lambda e: sum(e.top)); assert big.top != s.T or big.sign < 0, "no way to build this line"
            if "tight" not in big.memo: big.memo["tight"] = s.tighten(b, big)
            products = [(k, *(big.memo["tight"] if x is big else x for x in (a, c))) for k, a, c in products]
