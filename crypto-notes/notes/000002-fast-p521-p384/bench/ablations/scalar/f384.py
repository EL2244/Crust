"""p = 2^384 - d, d = 2^128 + 2^96 - 2^32 + 1, on six full words: products, and reductions from above, from below and from both ends.

x = 2^32, y = 2^64, R = 2^384.  An element is six words and a bound on its value: T is at most p, L is any six words."""
from dag import *
R = 1 << 384; D = (1 << 128) + (1 << 96) - (1 << 32) + 1; P = R - D
X = 1 << 32; P0, P1 = X - 1, (1 << 64) - X; C0, C1 = (1 << 64) - X + 1, X - 1


class El:
    """wide: a sum of products that is not reduced, twelve or thirteen words."""
    def __init__(s, w, top, wide=False): s.w, s.top, s.wide = list(w), top, wide


class F384:
    W, p, T, L, scratch = 6, P, P, R - 1, 512
    def within(s, w, top): return s.value(w) <= top
    def __init__(s, red="f33", cut=0, sum="wide", shift="shld", sqr="dual", row="dual", regs=3, late=0, lazy=1, public=0, lean=0):
        s.red, s.cut, s.sum, s.shift, s.sqr, s.row_order = red, cut, sum, shift, sqr, row
        s.low = {"f": 0, "q": 0, "m": 6, "t": int(red[1]) if red[0] == "t" else 0}[red[0]]      # words removed from below
        s.pass_from = regs; s.late, s.lazy, s.public, s.lean = late, lazy, public, lean; s.plans = {}; s.widest = {}; s.unit = pow(2, 64 * s.low, P)                  # elements are held times this
    def words(s, v): return [v >> 64 * i & M64 for i in range(6)]
    def value(s, w): return sum(x << 64 * i for i, x in enumerate(w))

    def load(s, b, at, top, base=None): return El([b.mem(at + 8 * i, base, top=min(M64, top >> 64 * i)) for i in range(6 if top < R else 12 + (top >= R * R))], top, top >= R)
    def store(s, b, e, at, base=None):
        for i, v in enumerate(e.w): b.store(v, at + 8 * i, base)
    def constant(s, b, v): v = v * s.unit % P; return El([b.const(x) for x in s.words(v)], v)
    results = "r8 r9 r10 r11 r12 r13".split()
    def fresh(s, w, top):
        for i, v in enumerate(w): v.top = min(M64, top >> 64 * i)
        return El(w, top)
    def cls(s, e, linear): return e.top if e.wide else P if e.top <= P and (linear or s.red[0] == "m") else R - 1
    def sample(s, rng, top, hard):
        if not hard: return s.words(rng.randrange(top + 1))
        v = s.value([rng.choice([0, 1, X - 1, X, P1, M64 - 1, M64, M64, 1 << 63, rng.getrandbits(64)]) for _ in range(6)])
        return s.words(rng.choice([v if v <= top else top - (v - top), top, P, P - 1, 0][:5 if hard > 1 else 1]))
    def arrange(s, pr, lin):
        """Coefficients 1 and 2 stay, others go into an operand; a line of negative products is negated at the end."""
        negate = all(k < 0 for k, _, _ in pr) and (bool(pr) or max(lin.values()) < 0); out = []
        if negate: pr, lin = [(-k, a, c) for k, a, c in pr], {n: -k for n, k in lin.items()}
        for k, a, c in pr:
            if k < 0:
                a, c = (a, c) if min(a.values()) < 0 or min(c.values()) > 0 else (c, a); k, a = -k, {n: -v for n, v in a.items()}
            while k > 2 and not (k == 3 and a == c and len(pr) == 1): q = 3 if k % 3 == 0 else 2; k, a = k // q, {n: q * v for n, v in a.items()}
            out.append((k, a, c))
        return out, lin, negate

    # -- linear steps
    def p_where(s, b, k):
        low = b.op("lo32", k, top=X - 1)
        return [low, b.op("andn", low, k), b.lea(k, k), k, k, k]
    def d_where(s, b, k):
        return [b.op("and", k, C0), b.op("lo32", k, top=X - 1), b.op("neg", k, top=1)]
    def times_d(s, b, m):
        """m d as six words modulo R, for m = -1, 0, 1, 2, .."""
        e = b.shl(m, 32); w0, c = b.sub(m, e, out=True); w1 = b.sub(e, 0, c); g = b.op("sar", m, imm=63)
        return [w0, w1, b.lea(m, g), g, g, g]
    @piece
    def add(s, b, u, v, exact=False):
        t, c = b.chain(u.w, v.w); top = u.top + v.top
        if exact:
            assert top <= 2 * P
            k = b.add(0, -1, c); t, c = b.chain(t, [C0 - 1, C1, 1, 0, 0, 0]); k = b.add(k, 0, c)      # carry: the sum was above p
            return El(b.chain(t, s.p_where(b, k), ONE, end="drop"), P)
        if top < R + P: return El(b.chain(t, s.d_where(b, b.mask(c)) + [0] * 3, end="zero"), R - 1)
        t, c = b.chain(t, s.d_where(b, b.mask(c)) + [0] * 3)
        return El(b.chain(t[:3], s.d_where(b, b.mask(c)), end="zero") + t[3:], R - 1)
    @piece
    def sub(s, b, u, v):
        t, c = b.chain(u.w, v.w, sub=True)
        if v.top <= P: return El(b.chain(t, s.p_where(b, b.mask(c)), end="drop"), max(u.top, P))
        t, c = b.chain(t, s.d_where(b, b.mask(c)) + [0] * 3, sub=True)                               # a second borrow: only if the difference was below -p
        return El(b.chain(t, s.d_where(b, b.mask(c)) + [0] * 3, sub=True, end="zero"), R - 1)
    @piece
    def neg(s, b, u):
        assert u.top <= P
        return El(b.chain(s.words(P), u.w, sub=True, end="zero"), P)
    @piece
    def half(s, b, u):
        k = b.op("neg", b.op("and", u.w[0], 1, top=1)); t, c = b.chain(u.w, s.p_where(b, k)); t.append(b.word(c))
        return El([s.shrd(b, t[i], t[i + 1], 1) for i in range(6)], (u.top + P) // 2)
    def shrd(s, b, lo, hi, n):
        return b.op("shrd", lo, hi, imm=n) if s.shift == "shld" else b.op("or", b.shr(lo, n), b.shl(hi, 64 - n))
    def linear(s, b, lf, env, exact=False):
        plus = sorted((n for n, k in lf.items() for _ in range(k)), key=lambda n: -env[n].top); minus = [n for n, k in lf.items() for _ in range(-k)]
        k = min(abs(c) for c in lf.values())
        if k > 1 and all(c % k == 0 for c in lf.values()):
            u = s.linear(b, {n: c // k for n, c in lf.items()}, env, True) if lf != {next(iter(lf)): k} else env[next(iter(lf))]
            if k % 2 == 0:
                while k > 1 and k % 2 == 0: k //= 2; u = s.add(b, u, u, (exact or k > 1) and u.top <= P)
            acc = u
            for i in range(k - 1): acc = s.add(b, acc, u, exact)
            return acc
        twice = next((n for n, c in lf.items() if abs(c) >= 2), None)
        if twice is not None and len(lf) > 1 and env[twice].top <= P and abs(lf[twice]) > 3:      # k u + ..: k u first
            u = s.linear(b, {twice: abs(lf[twice])}, env, lf[twice] < 0 or exact or len(plus) > abs(lf[twice])); key = "*" + twice      # a name of its own, so that a second such term keeps the first
            return s.linear(b, {**{n: c for n, c in lf.items() if n != twice}, key: 1 if lf[twice] > 0 else -1}, {**env, key: u}, exact)
        acc = env[plus[0]] if plus else s.neg(b, env[minus.pop()])
        for n in minus: acc = s.sub(b, acc, env[n])
        for n in plus[1:]: acc = s.add(b, acc, env[n], exact)
        assert not exact or acc.top <= P, "not canonical"
        return acc

    # -- rows
    def carry_up(s, b, w, k, c, top):
        """The carry c enters word k of w, whose value stays at most top."""
        while c is not None:
            last = top >> 64 * (k + 1) == 0
            w[k] = w[k] if w[k] is not None else b.const(0)
            if last: w[k] = b.add(w[k], 0, c, zero=True); w[k].top = min(w[k].top, top >> 64 * k); c = None
            else: w[k], c = b.add(w[k], 0, c, True); k += 1
    @piece
    def row(s, b, w, at, a, y, top, cin=None):
        """w += a y 2^(64 at)"""
        n = len(a); cp, cq = getattr(s, "cin", None), None; s.cin = None; m = []
        if s.row_order == "odd" and all(v is not None for v in w[at:at + n]):          # the products of odd words, then those of even words: two chains, no temporaries
            m = [None] * n; mid, nodes = {}, {}
            for j in range(1, n):
                if j % 2: m[j] = b.mul(y, a[j])
                mid[j], cq = b.add(w[at + j], m[j][0] if j % 2 else m[j - 1][1], cq, True); nodes[j] = b.nodes[-1]
            if n % 2 == 0: h = b.add(m[-1][1], 0, cq, zero=True)
            elif cq is not None: h = b.word(cq)
            for j in range(n):
                if j % 2 == 0: m[j] = b.mul(y, a[j])
                old = w[at + j]; w[at + j], cp = b.add(mid.get(j, old), m[j - 1][1] if j % 2 else m[j][0], cp, True)
                if j: b.wire(b.nodes[-1], nodes[j], [old, m[j][0], m[j - 1][1]], mid[j], w[at + j], 5 if j % 2 else 3)
            k = at + n
            if n % 2: h = b.add(m[-1][1], h if n > 1 else 0, cp, zero=True); cp = None
            if w[k] is None: w[k] = h if cp is None else b.add(h, 0, cp, zero=True)
            elif top >> 64 * (k + 1) == 0: w[k] = b.add(w[k], h, cp, zero=True)
            else: w[k], c = b.add(w[k], h, cp, True); s.carry_up(b, w, k + 1, c, top)
            return
        if s.row_order in ("sum", "odd") and any(v is not None for v in w[at + 1:at + n]):     # the row by itself first, then onto w: two chains, one after the other
            own, nodes = [], []
            for j in range(n):
                m.append(b.mul(y, a[j]))
                if j: v, cq = b.add(m[j][0], m[j - 1][1], cq, True); own.append(v); nodes.append(b.nodes[-1])
            h = b.add(m[-1][1], 0, cq, zero=True) if cq is not None else m[-1][1]; own = [m[0][0]] + own
            for j in range(n):
                old = w[at + j]
                if old is None and cp is None: w[at + j] = own[j]; continue
                w[at + j], cp = b.add(own[j], old if old is not None else 0, cp, True)
                if j and old is not None: b.wire(b.nodes[-1], nodes[j - 1], [old, m[j][0], m[j - 1][1]], own[j], w[at + j], 1)
            k = at + n
            if w[k] is None: w[k] = b.add(h, 0, cp, zero=True)
            elif top >> 64 * (k + 1) == 0: w[k] = b.add(w[k], h, cp, zero=True)
            else: w[k], c = b.add(w[k], h, cp, True); s.carry_up(b, w, k + 1, c, top)
            return
        for j in range(n):
            m.append(b.mul(y, a[j]))
            t = [v for v in (w[at + j], m[j][0], m[j - 1][1] if j else None) if v is not None]
            if len(t) == 3 and s.row_order == "pair":   # the row's own sum on one flag, its way onto w on the other
                mid, cq = b.add(t[1], t[2], cq, True, OF); q = b.nodes[-1]; w[at + j], cp = b.add(mid, t[0], cp, True, CF, alt=1 if cp else 2); b.wire(b.nodes[-1], q, t, mid, w[at + j], 1)
            elif len(t) == 3: w[at + j], cp, cq = b.three(*t, cp, cq)
            elif len(t) == 1 and cp is None: w[at + j] = t[0]
            else:
                v, cp = b.add(t[0], t[1] if len(t) > 1 else 0, cp, True, alt=3 if cp == ONE else 1 if cp else 2 * any(v is not None for v in w[at + j + 1:at + n]))
                if cq is not None: v, cq = b.add(v, 0, cq, True)
                w[at + j] = v
        h = m[-1][1]; k = at + n
        if w[k] is None:
            for c in (cp, cq):
                if c is not None: h = b.add(h, 0, c, zero=True)
            w[k] = h
        else:
            if cp is not None and cq is not None: h = b.add(h, 0, cp, zero=True); cp = cq
            if top >> 64 * (k + 1) == 0: w[k] = b.add(w[k], h, cp, zero=True)
            else: w[k], c = b.add(w[k], h, cp, True); s.carry_up(b, w, k + 1, c, top)
    @piece
    def into(s, b, w, at, xs, top, cin=None):
        """w += xs 2^(64 at)"""
        c = cin
        for i, x in enumerate(xs):
            if w[at + i] is None and c is None: w[at + i] = b.lift(x)
            elif top >> 64 * (at + i + 1) == 0: w[at + i] = b.add(w[at + i] if w[at + i] is not None else 0, x, c, zero=True); c = None
            else: w[at + i], c = b.add(w[at + i] if w[at + i] is not None else 0, x, c, True)
        s.carry_up(b, w, at + len(xs), c, top)
    def rows(s, b, w, top, products, which, after_first=None):
        """The rows 'which' of each product; top[0] bounds w."""
        grow = lambda a, y, i: a.top * (min(y.top >> 64 * i, M64)) << 64 * i
        if s.sum == "rows" or len(products) == 1 and all(w[k] is None for k in range(which[0] + 6, 14)):
            for i in which:
                for a, y in products:
                    top[0] += grow(a, y, i); s.row(b, w, i, a.w, y.w[i], top[0])
                    if after_first: after_first(); after_first = None
            return
        for a, y in products:                           # what lies above the first row's reach waits, and is added at the end
            k = which[0] + 6; held = w[k:]; w[k:] = [None] * len(held)
            for i in which:
                top[0] += grow(a, y, i); s.row(b, w, i, a.w, y.w[i], (1 << 64 * (i + 7)) - 1)
                if after_first: after_first(); after_first = None
            while held and held[-1] is None: held.pop()
            if held: s.into(b, w, k, held, top[0])
    def cross(s, b, w, a, top):
        for i in range(5):
            top[0] += sum(min(a.top >> 64 * i, M64) * min(a.top >> 64 * j, M64) << 64 * (i + j) for j in range(i + 1, 6))
            s.row(b, w, 2 * i + 1, a.w[i + 1:], a.w[i], top[0])
    @piece
    def double_and_squares(s, b, w, a, top):
        """w = 2 w + the squares of a's words"""
        top[0] = 2 * top[0] + (sum(min(a.top >> 64 * i, M64) ** 2 << 128 * i for i in range(6)) if a else 0)
        n = (top[0].bit_length() + 63) // 64; cp = cq = None; old = list(w)
        if s.sqr == "shld":
            twice = lambda k, v: None if v is None and (k == 0 or old[k - 1] is None) else b.shl(v, 1) if k == 0 or old[k - 1] is None else b.shr(old[k - 1], 63) if v is None else b.op("shld", v, old[k - 1], imm=1)
            old = [twice(k, old[k]) for k in reversed(range(n))][::-1]
        for k in range(n):
            if a and k % 2 == 0 and k < 12: sq = b.mul(a.w[k // 2], a.w[k // 2])
            last, v = k == n - 1, old[k]
            if s.sqr == "shld": pass
            elif v is not None and not last: v, cp = b.add(v, v, cp, True, CF, alt=1 if cp else 2)
            elif v is not None: v = b.add(v, v, cp, zero=True, alt=1)
            elif cp is not None: v = b.word(cp); cp = None
            t = sq[k % 2] if a and k < 12 else 0
            if v is None: v, t = t, 0
            if isinstance(t, int) and cq is None: w[k] = b.lift(v)
            elif last: w[k] = b.add(v, t, cq, zero=True)
            else: w[k], cq = b.add(v, t, cq, True, CF if s.sqr == "shld" else OF)
        w[n - 1].top = min(w[n - 1].top, top[0] >> 64 * (n - 1))

    # -- shifts by half a word
    def times_x(s, b, h):
        """The words of 2^32 h; the last of h may be small."""
        n = len(h) + (h[-1].top >= X)
        if s.shift == "shld": return [b.shl(h[0], 32)] + [b.shr(h[i - 1], 32) if i == len(h) or h[i].zero() else b.op("shld", h[i], h[i - 1], imm=32) for i in range(1, n)]
        lo, hi = [], []
        for v in h:
            if v.zero(): l = u = v
            elif v.top < X: l, u = b.shl(v, 32), b.const(0)
            elif s.shift == "mul": l, u = b.mul(v, X)
            elif s.shift == "shx": l, u = b.op("shlx", v, 32), b.op("shrx", v, 32, top=X - 1)
            else: r = b.op("rorx", v, imm=32); u = b.op("lo32", r, top=X - 1); l = b.op("xor", r, u)
            l.top = min(l.top, M64 - (X - 1)); lo.append(l); hi.append(u)
        return [lo[0]] + [b.add(lo[i] if i < len(h) else 0, hi[i - 1]) for i in range(1, n)]

    # -- from above
    @piece
    def fold(s, b, t, h, extra=0):
        """t (six words) + h d + extra 2^(64 n), for h of n = 2, 3, 4 or 6 words and a small one.  h d = h + y^2 h + (y - 1) x h.
        Gives six words and a carry flag (n = 2, 3), or the words and what stands above them."""
        n, z = len(h) - 1, b.const(0); small = h[n]
        first = {2: [0, 1, 0, 1], 3: [0, 1, 2, 1, 2], 4: [0, 1, 2, 3, 2, 3], 6: [0, 1, 2, 3, 4, 5, 4, 5]}[n]      # h, and the top of y^2 h
        a, c = b.chain(list(t[:len(first)]) + [z] * (len(first) - 6), [h[i] for i in first]); g = b.word(c, small)
        e = s.times_x(b, h[:n] if small.zero() else h)
        u, c = b.chain([a[0]] + e[:-1], e, sub=True); u.append(b.sub(e[-1], 0, c, zero=True))
        rest = h[:n - 2] + [b.add(small, extra, zero=True)]
        if not all(v.zero() for v in rest): u[2:] = b.chain(u[2:], rest + [z], end="zero")
        if n < 4: r, c = b.chain(a[1:] + list(t[len(first):]), u[1:] + [g] + [z] * (3 - n)); return [u[0]] + r, c
        r, c = b.chain(a[1:], u[1:]); return [u[0]] + r + [b.word(c, g)], None

    # -- from below: n words go, t (six words) becomes (t + W p)/y^n, again six words.  more: words added to the quotient's place by the caller.
    def quotient2(s, b, d0, d1):
        e = s.times_x(b, [d0, d1])[:2]; u = b.add(e[1], d0)
        (w0, w1), k = b.chain([d0, d1], [e[0], u]); return w0, w1, e[0], u, k
    @piece
    def below(s, b, t, n, bias, over=False):
        """bias: 1 adds d - 1 at word 4 (n = 2) or 6 (n = 3) of t, and gives minus one unless that overflows; a word: it is taken off the quotient."""
        z = b.const(0)
        if n == 1:                                      # w = d0 + (d0 << 32); w d = d0 + y (e0 - e1 - c) + y^2 (w + e1)
            e0 = b.shl(t[0], 32); w, c = b.add(t[0], e0, out=True); e1 = b.shr(w, 32)
            n1, a = b.chain([e0, w], [e1, 0], c, sub=True, end="zero"); q = [w]
            n2, c = b.add(a, e1, out=True); N = [n1, n2, b.word(c)]
        elif n == 2:
            w0, w1, e0, u, k1 = s.quotient2(b, t[0], t[1]); e2 = b.shr(w1, 32); q = [w0, w1]
            a, c = b.chain([w0, w1], [e2, 0], k1, sub=True); a.append(b.const(0) if s.lean else b.mask(c))      # lean: that borrow is never set
            e1, k2 = b.add(u, e0, out=True)
            N = b.chain(a, [e1, e2, X if bias == 1 else 0], k2, end="drop")
        else:                                           # 1/d = 1 + x + x^2 - 2 x^4 - 4 x^5 modulo y^3
            xd = s.times_x(b, t[:3])[:3]; e0 = xd[0]
            u1, u2 = b.chain(xd[1:], t[:2], end="drop"); v = b.lea(t[0], e0, 2); u2 = b.sub(u2, b.lea(v, v))
            q, k1 = b.chain(t[:3], [e0, u1, u2]); e3 = b.shr(q[2], 32)
            a, c = b.chain(q[1:], [e3, 0], k1, sub=True); a.append(b.mask(c))
            e1, c = b.add(u1, e0, out=True); f2, c = b.add(u2, e1, c, True); a = b.chain(a, [0, 0, 0], c, end="drop")
            e2, c = b.add(f2, q[0], out=True); N = b.chain(a, [e2, e3, 0], c, end="drop")
        off = [0] * n
        if n == 2 and bias == 1:                        # 1 - d = x + (y - x) y - 2 y^2; N's last word has the x
            ys = N + [P1]; off = [-2, -1]
        else: ys = N + [0] * (6 - n - len(N))
        if n == 3 and bias == 1: off = [X, P1, -2]
        if isinstance(bias, Val): off = [bias] * n
        if bias == 1: r, c = b.chain(list(t[n:]) + q, ys + off, sub=True); return r, b.add(0, -1, c)
        if isinstance(bias, Val) and over: r, c = b.chain(list(t[n:]) + q, ys + off, sub=True); return r + [b.sub(0, bias, c)], None      # between rows the one added may run over
        return b.chain(list(t[n:]) + q, ys + off, sub=True, end="drop" if isinstance(bias, Val) else "zero"), None

    @piece
    def both(s, b, w):
        """w = A + y^n M + y^(n + 6) H, and W = A/d modulo y^n:  w/y^n = M + H d + y^(6 - n) W - (W d - A)/y^n modulo p.
        One shift by half a word serves both ends: W's top enters it complemented, and the stray constants add up to d.  Gives six words and the word above, of the value plus d."""
        n, z = s.low, b.const(0); A, M, H = w[:n], w[n:n + 6], [v if v is not None else z for v in w[n + 6:13]]; small = H.pop()
        xa = s.times_x(b, A)[:n]
        if n == 2: u = [xa[0], b.add(xa[1], A[0])]
        else: u1, u2 = b.chain(xa[1:], A[:2], end="drop"); v = b.lea(A[0], xa[0], 2); u = [xa[0], u1, b.sub(u2, b.lea(v, v))]
        W, k1 = b.chain(A, u); a, c = b.chain(M, H + W, k1); top = b.word(c, small if n == 2 else 0)
        g = s.times_x(b, [b.op("not", W[-1])] + H + ([] if small.zero() else [small]))[1:]; last = g[-1] if small.zero() else b.sub(g[-1], small, zero=True)
        def take_w(k):                                  # a - (W's top two words) + y^2 (1 + H)
            lo, c = b.chain(a[:2], W[-2:], k, sub=True); hi, c = b.chain(a[2:], H + [small] * (n == 3), b.invert(c)); return lo + hi, b.word(c, top)
        e, k = b.add(u[1], u[0], out=True)              # the top word of x W modulo y^n, by additions, whose carries are those of the words that vanish
        if n == 3: e, k = b.add(u[2], e, k, True); a, top = take_w(k); e, k = b.add(e, W[0], out=True)
        f, c = b.chain([b.op("not", e)] + g[:-1], g[:-1] + [last], k, sub=True); f.append(b.sub(g[-1], 0, c, zero=True))
        if n == 2: a, top = take_w(None)
        r, c = b.chain(a, f + [0] * (6 - len(f)), ONE); return r, b.word(c, top)

    # -- the end: a value c R + r
    @piece
    def finish(s, b, r, c, lo, hi, biased, exact, negate):
        """The value r + R c (c a flag, a borrow flag as ('-', flag), or a signed word) lies in lo .. hi; it stands for itself less 'biased' (0, d or d - 1)."""
        v = (lo - biased, hi - biased)
        if isinstance(c, tuple):                        # a word that is 0 or 1
            if biased:
                assert v[0] >= 0 and v[1] <= 2 * P
                if negate: return El(b.chain(s.p_where(b, b.op("neg", c[1])), r, ONE if biased != D else None, sub=True, end="drop"), P)
                return El(b.chain(r, s.p_where(b, b.add(c[1], -1)), ONE if biased != D else None, end="drop"), P)
            assert not exact and not negate and hi < R + P; e = b.shl(c[1], 32); w0, k = b.sub(c[1], e, out=True)
            return El(b.chain(r, [w0, b.sub(e, 0, k), c[1], 0, 0, 0], end="zero"), R - 1)
        if biased and isinstance(c, Flag) and v[1] > 2 * P: c = b.word(c)
        if biased and isinstance(c, Flag):
            assert v[0] >= 0 and v[1] <= 2 * P
            if negate: return El(b.chain(s.p_where(b, b.mask(c)), r, ONE if biased != D else None, sub=True, end="drop"), P)
            return El(b.chain(r, s.p_where(b, b.add(0, -1, c)), ONE if biased != D else None, end="drop"), P)
        if isinstance(c, Flag): assert not exact and not negate and hi < R + P; return El(b.fixup(c, r, s.words(D)) if s.public else b.chain(r, s.d_where(b, b.mask(c)) + [0] * 3, end="zero"), R - 1)
        if not exact and not negate and lo >= biased - (0 if biased else P) and v[1] < R + (2 if biased else 1) * P:      # a signed multiple of d
            return El(b.chain(r, s.times_d(b, b.add(c, -1) if biased else c), ONE if biased == D - 1 else None, end="drop"), R - 1)
        assert biased and v[0] >= -P                   # a small fold first
        if v[0] >= 0: r, k = b.chain(r, s.times_d(b, c)[:2] + [c, 0, 0, 0])
        else: m = s.times_d(b, c); r, k = b.chain(r, m); k = ("word", b.add(m[-1], 0, k))
        return s.finish(b, r, k, biased, biased + 2 * P, biased, exact, negate)

    # -- a formula line: sums of products and linear terms under one reduction
    def line(s, b, products, lin, negate=False, exact=True, fused=None):
        """Linear terms join the sum before its reduction, or follow as steps of their own: whichever has fewer operations."""
        units = sorted(((1 if k > 0 else -1, i) for i, (k, a) in enumerate(lin) for _ in range(abs(k)) if not a.wide), key=lambda u: u[0] * (-1 if negate else 1))
        def make(b, products, lin, late, fused):
            inside = [[k, a] for k, a in lin]
            for k, i in units[:late]: inside[i][0] -= k
            r = fused(b, products, [t for t in inside if t[0]], negate, exact)
            for k, i in units[:late]: r = s.sub(b, r, lin[i][1]) if (k < 0) != negate else s.add(b, r, lin[i][1], exact)
            assert r.top <= P or not exact
            return r
        key = (tuple((k, a.top, c.top, a is c) for k, a, c in products), tuple((k, a.top) for k, a in lin), negate, exact)
        if key not in s.plans:
            best = None
            first = sum(k < 0 for k, _ in units) if s.red[0] == "t" else 0      # both ends: a term taken off inside the sum is wrong at the edges (0 - 1), so it goes after
            for late in range(len(units) if s.late and not any(k == 2 for k, _ in lin) else first, len(units) + 1):
                t = Block("trial"); copy = {}
                same = lambda e: copy.setdefault(id(e), s.load(t, 104 * len(copy), e.top))
                try: s.store(t, make(t, [(k, same(a), same(c)) for k, a, c in products], [(k, same(a)) for k, a in lin], late, s.fused), 1000)
                except AssertionError: continue
                t.prune()
                if best is None or len(t.nodes) < best[0]: best = len(t.nodes), late
            s.plans[key] = best
        assert s.plans[key], "no way to build this line"
        return make(b, products, lin, s.plans[key][1], fused or s.fused)

    @piece
    def pick(s, b, bit, u, v):
        """v if the bit is set, else u."""
        c = b.bit(bit); return El([b.op("cmovc", x, y, cin=c) for x, y in zip(u.w, v.w)], max(u.top, v.top))
    def wide(s, b, products): return s.fused(b, products, [], False, False, None, True)
    def fused(s, b, products, lin, negate, exact, tail=None, stop=False):
        """tail(b, what, words, first, rest): may put rest(block, words), the reduction, into a routine that several lines share; words from 'first' on pass in registers."""
        tail = tail or (lambda b, what, words, first, rest: rest(b, words))
        wides = [(k, a) for k, a in lin if a.wide]; lin = [t for t in lin if not t[1].wide]; assert all(k in (1, 2) for k, _ in wides)
        total = sum(k * a.top * c.top for k, a, c in products) + sum(k * a.top for k, a in wides); even = None
        thrice = products[0][0] == 3 if products else False; products = [(1 if thrice else k, a, c) for k, a, c in products]
        w, top, low, z = [None] * 15, [0], s.low, b.const(0)
        squares = [a for k, a, c in products if a is c and k == 1]; twice = [(a, c) for k, a, c in products if k == 2]; once = [(a, c) for k, a, c in products if a is not c and k == 1]
        once += [(a, a) for a in squares[1:]]; squares = squares[:1]; assert len(squares) + len(twice) + len(once) == len(products)
        lin = [(k, a) for k, a in lin if k]; signed = lambda k, a: a if k > 0 else s.neg(b, a)
        def put(a): top[0] += a.top << 64 * low; s.into(b, w, low, a.w, top[0])
        def put_wide(a): top[0] += a.top; s.into(b, w, 0, a.w, top[0])
        if squares or twice or any(k == 2 for k, _ in wides):
            if twice:
                for a in [a for k, a in wides if k == 2][:1]: put_wide(a); wides.remove((2, a))
            even = next((t for t in lin if abs(t[0]) == 2 and (t[0] > 0 or low == 0) and not thrice and w[0] is None), None)
            if even: lin.remove(even)
            if even and low == 0: put(signed(*even))
            if squares: s.cross(b, w, squares[0], top)
            if even and low: put(even[1])
            if twice: s.rows(b, w, top, twice, range(6))
            for a in [a for k, a in wides if k == 2]: put_wide(a)
            s.double_and_squares(b, w, squares[0] if squares else None, top)
        if thrice:
            one = [v for v in w if v is not None]; was = top[0]; s.double_and_squares(b, w, None, top); top[0] += was; s.into(b, w, 0, one, top[0])
        for a in [a for k, a in wides if k == 1]: put_wide(a)
        if stop:
            if once: s.rows(b, w, top, once, range(6))
            return El(w[:12 + (total >= R * R)], max(total, R), True)
        units = [(1 if k > 0 else -1, a) for k, a in lin for _ in range(abs(k))]; minus = [a for k, a in units if k < 0]; plus = [a for k, a in units if k > 0]
        if low == 0:
            plus += [s.neg(b, a) for a in minus[1:]]; minus = minus[0] if minus else None; plain = s.public and not exact and not negate and minus is None; extra = 0 if plain else 1
            assert minus is None or minus.top <= P
            if s.cut and once and not plain:
                n = 3; start = plus.pop() if plus and w[0] is None else None; cin = None
                if minus and start is None and w[0] is None: start = El([b.op("not", v) for v in minus.w], R - 1); minus = None; extra = 0; cin = ONE
                if start: w[3:6] = start.w[3:]; top[0] += R
                s.rows(b, w, top, once, range(3, 6))
                r, c = s.fold(b, w[3:9], w[9:12] + [w[12] or z], extra); w[3:] = r + [b.word(c)] + [None] * 5; top[0] = (R + (1 << 330)) << 192; extra = None
                if start: w[:3] = start.w[:3]
                s.cin = cin; s.rows(b, w, top, once, range(3)); s.cin = None
                for a in plus: put(a)
                if minus: put(s.neg(b, minus))
                r, c = s.fold(b, w[:6], w[6:10], 0)
                return s.finish(b, r, c, D, R + (1 << 330), D, exact, negate)
            if once and w[0] is None and plus: a = plus.pop(); w[:6] = a.w; top[0] += a.top
            def early():                                # R - minus, while word 6 is the highest
                w[:7] = b.chain(w[:7], minus.w + [-1], sub=True, end="drop"); top[0] += R
            soon = minus is not None and once and w[0] is None and s.sum == "wide"
            if once: s.rows(b, w, top, once, range(6), early if soon else None)
            if soon: minus, extra = None, 0
            for a in plus: w[:6], c = b.chain(w[:6], a.w); extra = b.word(c, extra)
            if minus: w[:6], c = b.chain(w[:6], minus.w, sub=True); extra = b.sub(extra, 0, c, zero=True)
            def rest(b, w):
                n = int(s.red[1]); k = 12 - n - 6; high, extra = w[12:]
                if n < 6: r, c = s.fold(b, w[k:k + 6], w[k + 6:12] + [high], extra); w[k:] = r + ([b.word(c)] if c else [])
                else: w, _ = s.fold(b, w[:6], w[6:12] + [high], extra)
                r, c = s.fold(b, w[:6], w[6:], 0)
                if plain: return s.finish(b, r, c, 0, R + (1 << 330), 0, False, False)
                return s.finish(b, r, c, D, R + (1 << 330), D, True, negate)
            return tail(b, negate, w[:12] + [w[12] or z, b.lift(extra)], 3, rest)
        if s.red[0] == "m":
            n = int(s.red[1]); steps = 6 // n; total += 2 * even[1].top << 384 if even else 0; lo = -sum(a.top for a in minus); hi = P + (total >> 384) + sum(a.top for a in plus)
            bias = exact or negate or hi >= R + P; slot = bias and n > 1; carry = None
            at_step = lambda i: carry if carry is not None else 1 if slot and i == (1 if n == 2 else 0) else None
            def end(b, r, c):
                if bias and not slot:
                    c = b.word(c) if isinstance(c, Flag) else c; r, k = b.chain(r, [C0 - 1, C1, 1, 0, 0, 0]); c = b.word(k, c)
                return s.close(b, r, c, plus, minus, lo, hi, D - 1 if bias else 0, exact, negate)
            if s.cut and once:                          # rows and steps by turns
                keep, s.sum = s.sum, "rows"; held = w[6:]; w[6:] = [None] * len(held); top[0] = min(top[0], R - 1) if w[0] is not None else 0
                for i in range(steps):
                    s.rows(b, w, top, once, range(n * i, n * i + n)); k = n * i
                    r, carry = s.below(b, w[k:k + 6], n, at_step(i), True); old = w[k + 6:]; w[k + n:] = r + [None] * (len(w) - k - n - len(r)); top[0] += R << 64 * (k + n)
                    while old and old[-1] is None: old.pop()
                    s.into(b, w, k + 6, old, top[0])
                s.sum = keep; top[0] = total + (R << 384)
                while held and held[-1] is None: held.pop()
                if held: s.into(b, w, 6, held, top[0])
                r, c = w[6:12], w[12]
            else:
                if once: s.rows(b, w, top, once, range(6))
                def rest(b, w):
                    nonlocal carry
                    t = w[:6]
                    for i in range(steps): t, carry = s.below(b, t, n, at_step(i))
                    r, c = b.chain(t, w[6:12])
                    return end(b, r, c if w[12].zero() else b.word(c, w[12]))
                if plus or minus: return rest(b, w[:12] + [w[12] or z])
                return tail(b, (bias, exact, negate, hi + D <= 2 * R, hi < R + 2 * P), w[:12] + [w[12] or z], s.pass_from, rest)
            return end(b, r, c)
        if once: s.rows(b, w, top, once, range(6))
        hi = 2 * R + ((total + (2 * even[1].top << 64 * low if even else 0)) >> 64 * (low + 6)) * D + sum(a.top for a in plus)
        rest = lambda b, w: s.close(b, *s.both(b, w), plus, minus, -sum(a.top for a in minus), hi, D, exact, negate)
        if plus or minus: return rest(b, w[:12] + [w[12] or z])
        return tail(b, (exact or low == 2, negate), w[:12] + [w[12] or z], s.pass_from, rest)

    def close(s, b, r, c, plus, minus, lo, hi, biased, exact, negate):
        for a in plus: c = b.word(c) if isinstance(c, Flag) else c; r, k = b.chain(r, a.w); c = b.word(k, c)
        for a in minus: c = b.word(c) if isinstance(c, Flag) else c; r, k = b.chain(r, a.w, sub=True); c = b.sub(c, 0, k)
        if not isinstance(c, Flag) and lo >= 0 and hi + biased < 2 * R: c = ("word", c)
        return s.finish(b, r, c, lo + biased, hi + biased, biased, exact, negate)
