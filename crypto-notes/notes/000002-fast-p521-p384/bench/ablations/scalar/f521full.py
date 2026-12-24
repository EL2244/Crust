"""p = 2^521 - 1 on nine full words.  The top word has room, so sums are not reduced; a difference may be negative (two's complement) until it becomes a factor."""
from dag import *
from f384 import F384
from f521 import Mag, F521, P
U = (1 << 521) + 64


class El:
    def __init__(s, w, lo, hi, wide=None):
        s.w, s.lo, s.hi, s.wide, s.memo, s.sign = list(w), lo, hi, wide, {}, 1
        s.top = Mag(("wide", wide)) if wide else Mag((-(lo // U), -(-hi // U)))
        if not wide:
            assert -(1 << 560) < lo and hi < 1 << 560
            for i, v in enumerate(s.w):
                if v.kind == "t": v.top = min(M64, hi >> 64 * i) if lo >= 0 else M64


class Full521(F384):
    W, p, T, L, scratch, results = 9, P, Mag((0, 1)), Mag((0, 4)), 640, F521.results
    join, cls, arrange, sharing, calling = F521.join, F521.cls, F521.arrange, F521.sharing, 0
    def __init__(s, name="full", share=0, **o): F384.__init__(s, **o); s.share, s.low, s.unit, s.loose = share, 0, 1, 1
    def words(s, v): return [v >> 64 * i & M64 for i in range(9)]
    def value(s, w): v = sum(x << 64 * i for i, x in enumerate(w)); return v - (v >> 575 << 576)
    def within(s, w, top): return -top[0] * U <= s.value(w) <= top[1] * U
    def sample(s, rng, top, hard):
        lo, hi = -top[0] * U, top[1] * U; v = sum(rng.choice([0, 1, M64, M64, rng.getrandbits(64)]) << 64 * i for i in range(8)) + (rng.randrange(512 * top[1]) << 512)
        return s.words(rng.randint(lo, hi) if not hard else rng.choice([lo, hi, P, P - 1, v]) if hard > 1 else v)
    def load(s, b, at, top, base=None):
        if top[0] == "wide": return El([b.mem(at + 8 * i, base, top=min(M64, (1 << top[1]) >> 64 * i)) for i in range(17)], 0, 1 << top[1], top[1])
        return El([b.mem(at + 8 * i, base, top=M64 if top[0] else min(M64, top[1] * U >> 64 * i)) for i in range(9)], -top[0] * U, top[1] * U)
    def constant(s, b, v): return El([b.const(x) for x in s.words(v % P)], v % P, v % P)
    def fresh(s, w, top): return El(w, -top[0] * U, top[1] * U)
    def ready(s, b, pr, lin):
        if s.sharing():
            fit = lambda e: e if e.hi <= 4 * U else e.memo.setdefault("tight", None) or e.memo.__setitem__("tight", s.tighten(b, e)) or e.memo["tight"]
            return [(k, fit(s.lifted(b, a)), fit(s.lifted(b, a))) if a is c else (1, fit(s.lifted(b, a)), fit(s.times(b, s.lifted(b, c), k))) for k, a, c in pr], lin
        return [(k, s.lifted(b, a), s.lifted(b, c)) for k, a, c in pr], lin

    def shifted(s, b, w, n):
        """The words of w 2^n"""
        if s.shift == "shld": return [b.shl(w[0], n)] + [b.op("shld", w[i], w[i - 1], imm=n) for i in range(1, len(w))]
        return [b.shl(w[0], n)] + [b.add(b.shl(w[i], n), b.shr(w[i - 1], 64 - n)) for i in range(1, len(w))]
    @piece
    def times(s, b, e, k):
        if k > 1 and k not in e.memo:
            if k == 2: w = b.chain(e.w, e.w, end="drop")
            elif k & k - 1 == 0: w = s.shifted(b, e.w, k.bit_length() - 1)
            else: q = 1 << k.bit_length() - 1; w = b.chain(s.times(b, e, k - q).w, s.times(b, e, q).w, end="drop")
            e.memo[k] = El(w, k * e.lo, k * e.hi)
        return e.memo.get(k, e)
    @piece
    def add(s, b, u, v, exact=False): return El(b.chain(u.w, v.w, end="drop"), u.lo + v.lo, u.hi + v.hi)
    @piece
    def sub(s, b, u, v):
        if u.lo - v.hi < 0 <= u.lo - v.hi + P:          # plus p: a borrow at the start, and 2^521 at the end
            w = b.chain(u.w, v.w, ONE, sub=True, end="drop"); return El(w[:8] + [b.add(w[8], 512)], u.lo - v.hi + P, u.hi - v.lo + P)
        return El(b.chain(u.w, v.w, sub=True, end="drop"), u.lo - v.hi, u.hi - v.lo)
    @piece
    def lifted(s, b, e):
        if e.wide or e.lo >= 0: return e
        if "up" not in e.memo: c = -(e.lo // P); e.memo["up"] = El(b.chain(e.w, [c] + [0] * 7 + [-c * 512], sub=True, end="drop"), e.lo + c * P, e.hi + c * P)
        return e.memo["up"]
    @piece
    def tighten(s, b, e):
        e = s.lifted(b, e)
        if e.hi <= U: return e
        up = b.shr(e.w[8], 9); return El(b.chain(e.w[:8] + [b.op("and", e.w[8], 511, top=511)], [up] + [0] * 8, end="zero"), 0, max(P - 1 + (e.hi >> 521), P) if e.hi >= 2 * P + 1 else P)
    def combine(s, b, terms, exact=False):
        plus = [s.times(b, e, k) for k, e in terms if k > 0]; minus = [s.times(b, e, -k) for k, e in terms if k < 0]
        acc = plus[0] if plus else s.constant(b, 0)
        if not plus: c = -(-minus[0].hi // P); acc = El([b.const(x) for x in s.words(c * P)], c * P, c * P)
        for e in minus: acc = s.sub(b, acc, e)
        for e in plus[1:]: acc = s.add(b, acc, e)
        return s.tighten(b, acc) if exact else acc
    def linear(s, b, lf, env, exact=False): return s.combine(b, [(k, env[n]) for n, k in lf.items() if k], exact)
    def half(s, b, e):
        e = s.lifted(b, e); w = [s.shrd(b, e.w[i], e.w[i + 1], 1) for i in range(8)]
        return El(w + [b.add(b.shr(e.w[8], 1), b.shl(b.op("and", e.w[0], 1, top=1), 8))], 0, (e.hi >> 1) + (1 << 520))

    def fused(s, b, products, lin, negate, exact, tail=None, stop=False):
        w, top = [None] * 21, [0]; word = lambda e, i: min(e.hi >> 64 * i, M64); products = [(k, s.lifted(b, a), s.lifted(b, c), a is c) for k, a, c in products]
        wides = [(k, a) for k, a in lin if a.wide]; lin = [t for t in lin if not t[1].wide]; assert all(k > 0 for k, _ in wides)
        sq = next((t for t in products if t[3]), None); products = [t for t in products if t is not sq]; total = sum(k * a.hi * c.hi for k, a, c, _ in products) + sum(k * a.hi for k, a in wides)
        twice = [(a, c) for k, a, c, _ in products if k == 2 and sq]; once = [(a, s.times(b, c, k)) for k, a, c, _ in products if not (k == 2 and sq)]
        def rows(prs):
            for a, y in prs:
                held = w[9:]; w[9:] = [None] * len(held); part = (1 << 576) - 1 if w[0] is not None else 0
                for i in range(9): top[0] += a.hi * word(y, i) << 64 * i; part += a.hi * word(y, i) << 64 * i; s.row(b, w, i, a.w, y.w[i], part)
                held = [v for v in held if v is not None and v.top]
                if held: s.into(b, w, 9, held, top[0])
        def put(a): top[0] += a.hi; s.into(b, w, 0, a.w, top[0])
        if sq:
            k, a = sq[:2]; total += k * a.hi * a.hi
            if k in (4, 8): a = s.times(b, a, 2); k //= 4
            for i in range(8):
                top[0] += sum(word(a, i) * word(a, j) << 64 * (i + j) for j in range(i + 1, 9)); s.row(b, w, 2 * i + 1, a.w[i + 1:], a.w[i], top[0])
            w[17:] = [None] * 4; rows(twice); w[17:] = [None] * 4
            for q, e in wides:
                if q == 2: put(e)
            def twice_and(squares):
                top[0] = 2 * top[0] + (sum(word(a, i) ** 2 << 128 * i for i in range(9)) if squares else 0); cp = cq = None
                for i in range(17):
                    if squares and i % 2 == 0: d = b.mul(a.w[i // 2], a.w[i // 2])
                    v = w[i]
                    if v is not None: v = b.add(v, v, cp, i < 16, CF, zero=i == 16, alt=1 if cp else 2); v, cp = v if i < 16 else (v, None)
                    if squares and v is None: v = d[0]
                    elif squares: v = b.add(v, d[i % 2], cq, i < 16, OF, zero=i == 16); v, cq = v if i < 16 else (v, None)
                    w[i] = v
            twice_and(True)
            if k > 1:
                one = w[:17]; was = top[0]; twice_and(False)
                if k == 3: top[0] += was; s.into(b, w, 0, one, top[0])
        for q, e in wides:
            for _ in range(q if not (q == 2 and sq) else 0): put(e)
        start = next((e for k, e in lin if k == 1 and e.lo >= 0), None) if once and w[0] is None else None
        if start: lin = [t for t in lin if t[1] is not start or t[0] != 1]; w[:9] = start.w; top[0] += start.hi; total += start.hi
        rows(once); assert total < 1 << 1088
        if stop: return El(w[:17], 0, total, total.bit_length())
        high = El([s.shrd(b, w[8 + i], w[9 + i], 9) for i in range(8)] + [b.shr(w[16], 9)], 0, total >> 521)
        r = s.add(b, El(w[:8] + [b.op("and", w[8], 511, top=511)], 0, P), high)
        return s.combine(b, [(1, r)] + lin, exact)
    def line(s, b, products, lin, negate=False, exact=True, fused=None):
        inside = [t for t in lin if t[1].wide or not s.sharing()]; rest = [t for t in lin if t not in inside]; k = 1
        if s.sharing() and len(products) == 1 and products[0][1] is products[0][2] and not inside: k, a, _ = products[0]; products = [(1, a, a)]
        r = (fused or s.fused)(b, products, inside, False, exact and not rest and k == 1 and not negate)
        if negate: return s.combine(b, [(-k, r)] + [(-q, e) for q, e in rest], exact)
        return s.combine(b, [(k, r)] + rest, exact) if rest or k > 1 else r
