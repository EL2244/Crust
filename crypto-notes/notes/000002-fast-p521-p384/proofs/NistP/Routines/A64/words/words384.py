"""P-384 in six full words: products, squares, the reduction and linear steps, on lists of words of the word-level language.

T: at most p.  L: any six words.  A wide value is twelve words and a count of 2^768.  delta = 2^384 - p = 2^128 + 2^96 - 2^32 + 1.
On Neoverse V1 and V2 multiplications and flag-setting additions share about 2.8 issue slots a cycle, and other instructions cost half as much;
so doubling and shifting are done without flags and without extr.
"""
from contextlib import contextmanager


class C:
    p = 2**384 - 2**128 - 2**96 + 2**32 - 1
    words = staticmethod(lambda x: [x >> 64 * i & 2**64 - 1 for i in range(6)])

P = C.words(C.p)
zero = lambda x: isinstance(x, int) and x == 0


class Words:
    """few: multiplications of 18 and squarings of 18 word products, for cores whose multiplier is slow."""
    def __init__(self, f, few=False, extr=False):
        self.f, self.few, self.extr = f, few, extr
        self.rare = None      # for public data: by task, words that count carries which hardly ever come and are not followed up; the result holds if they stay 0

    @contextmanager
    def task(self, name):
        """Names the carry chains made inside, for ir_schedule.weave."""
        body = self.f._blocks[-1]
        at, self.now = len(body), name
        yield
        for i in body[at:]:
            i.task = getattr(i, "task", name)

    def count(self, c): self.rare[self.now] = self.up(self.rare.get(self.now, 0), c)
    def known(self, view): return view.load()
    def keep(self, w): return w

    def add(self, xs, ys, c=0): return self.f.add_chain(xs, ys, c)
    def sub(self, xs, ys, c=0): return self.f.sub_chain(xs, ys, c)
    def up(self, x, c): return self.f.addc(x, 0, c)[0]
    def down(self, x, c): return self.f.subb(x, 0, c)[0]
    def mul(self, a, b): return [self.f.mulw(a, b).lo, self.f.mulw(a, b).hi]      # two instructions, placed apart

    def join(self, lo, hi, n):
        """The word at bit n of (hi, lo)."""
        if self.extr:
            return self.f.shrd(lo, hi, n)
        return (lo >> n) + (hi << 1) if n == 63 else lo >> n | hi << 64 - n

    def twice(self, w):
        """2 w, one word longer."""
        k = 1 if zero(w[0]) else 0
        return w[:k] + [w[k] << 1] + [self.join(a, b, 63) for a, b in zip(w[k:], w[k + 1:])] + [w[-1] >> 63]

    # -- linear steps
    def delta_where(self, c, unless=False):
        m = self.f.carry_mask(c)
        m = ~m if unless else m
        low = m & 0xffffffff
        return [-low, low, m & 1, 0, 0, 0]

    def p_where(self, m):
        low = m & 0xffffffff
        return [low, m ^ low, m + m, m, m, m]

    def plus(self, a, b):
        """L + T -> L"""
        s, c = self.add(a, b)
        return self.mend(self.add, s, self.delta_where(c))

    def minus(self, a, b):
        """T - T -> T, L - T -> L"""
        s, c = self.sub(a, b)
        return self.mend(self.sub, s, self.delta_where(c))

    def mend(self, chain, s, d):
        if self.rare is None:
            return chain(s, d)[0]
        low, c = chain(s[:3], d[:3])
        self.count(c)
        return low + s[3:]

    def plus_exact(self, a, b):
        """T + T -> T"""
        s, c = self.add(a, b)
        top = self.f.word(c)
        d, c = self.sub(s, P)
        m = self.f.carry_mask(self.f.subb(top, 0, c)[1])
        return [self.f.select(m, x, y) for x, y in zip(s, d)]

    def negative(self, a):
        """p - a, T -> T"""
        return self.sub(P, a)[0]

    def half(self, a):
        """T -> T"""
        s, c = self.add(a, self.p_where(self.f.bit_mask(a[0], 0)))
        return [self.join(x, y, 1) for x, y in zip(s, s[1:] + [self.f.word(c)])]

    # -- products
    def rows(self, a, b, start=None):
        """a b + start: the low halves of a row in one chain, the high halves in another."""
        t, out = list(start) if start else None, []
        for y in b:
            q = [self.mul(y, x) for x in a]
            lo, hi = [x[0] for x in q], [x[1] for x in q]
            if t is None:
                s, c = self.add(lo[1:], hi[:-1])
                t = [lo[0]] + s + [self.up(hi[-1], c)]
            else:
                s, c = self.add(t, lo)
                top = self.up(hi[-1], c)
                u, c = self.add(s[1:], hi[:-1])
                t = [s[0]] + u + [self.up(top, c)]
            out.append(t.pop(0))
        return out + t

    def distance(self, a, b):
        """|a - b| and the mask of a < b"""
        d, c = self.sub(a, b)
        m = self.f.carry_mask(c)
        if len(a) == 1:
            return [self.f.select(m, -d[0], d[0])], m
        return self.sub([x ^ m for x in d], [m] * len(d))[0], m

    def ends(self, lo, hi):
        """The upper three of the four halves of (1 + y)(lo + y hi)."""
        h = len(lo) // 2
        t, c = self.add(lo[h:], hi[:h])
        u, _ = self.add(hi[h:], [0] * h, c)
        x, c = self.add(t, lo[:h])
        y, c = self.add(t, u, c)
        return x + y + self.add(u, [0] * h, c)[0]

    def signed(self, w, q, m):
        """w + q, or w - q where m"""
        return self.add(w, [v ^ m for v in q] + [m] * (len(w) - len(q)), self.f.addc(m, 1)[1])[0]

    def halves(self, a, b):
        """Karatsuba: a0 b1 + a1 b0 = a0 b0 + a1 b1 + (a0 - a1)(b1 - b0)."""
        lo, hi = self.thirds(a[:3], b[:3]), self.thirds(a[3:], b[3:])
        (da, ma), (db, mb) = self.distance(a[:3], a[3:]), self.distance(b[3:], b[:3])
        return lo[:3] + self.signed(self.ends(lo, hi), self.thirds(da, db), ma ^ mb)

    def thirds(self, a, b):
        """Three words by three in six word products, by the same identity."""
        p = [self.mul(x, y) for x, y in zip(a, b)]
        s, c = self.add([p[0][1], p[1][1]], [p[1][0], p[2][0]])
        base = [p[0][0]] + s + [self.up(p[2][1], c)]
        w, c = self.add(base[1:], base[:3])
        w = [base[0], w[0]] + self.add(w[1:] + [self.up(base[3], c), 0], base)[0]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            ([x], ma), ([y], mb) = self.distance(a[i:i + 1], a[j:j + 1]), self.distance(b[j:j + 1], b[i:i + 1])
            w[i + j:] = self.signed(w[i + j:], self.mul(x, y), ma ^ mb)
        return w

    def product(self, a, b, start=None):
        """a b + start (six words): twelve words."""
        if not self.few:
            return self.rows(a, b, start)
        w = self.halves(a, b)
        if start:
            s, c = self.add(w[:6], start)
            w = s + self.add(w[6:], [0] * 6, c)[0]
        return w

    def pairs(self, a, start=None):
        """The sum of a[i] a[j] 2^(64 (i + j)) over i < j, and start (six words), in eleven words: layers of products that do not overlap, from the middle outwards."""
        w = dict(zip((5, 6), self.mul(a[2], a[3])))
        if start:
            w[5], c = self.f.addc(w[5], start[5])
            w = {**dict(enumerate(start)), 5: w[5], 6: self.up(w[6], c)}
        for at, layer in ((4, ((1, 3), (2, 4))), (3, ((1, 2), (1, 4), (3, 4))), (2, ((0, 2), (0, 4), (1, 5), (3, 5))), (1, ((0, 1), (0, 3), (0, 5), (2, 5), (4, 5)))):
            self.layer(w, at, [v for i, j in layer for v in self.mul(a[i], a[j])])
        return [w.get(k, 0) for k in range(11)]

    def layer(self, w, at, xs):
        k = at not in w
        s, c = self.add([w[j] for j in range(at + k, at + len(xs) - 1)], xs[k:-1])
        w.update(zip(range(at, at + len(xs)), xs[:k] + s + [self.up(xs[-1], c)]))

    def diagonal(self, w, a):
        """w + the sum of a[i]^2 2^(128 i), and the carry"""
        d = [v for y in a for v in self.mul(y, y)]
        k = 1 if zero(w[0]) else 0
        s, c = self.add(w[k:], d[k:])
        return d[:k] + s, c

    def square3(self, a):
        p01, p12 = self.mul(a[0], a[1]), self.mul(a[1], a[2])
        s, c = self.add([p01[1], p12[0]], self.mul(a[0], a[2]))
        return self.diagonal(self.twice([0, p01[0]] + s + [self.up(p12[1], c)]), a)[0]

    def square(self, a, half=None):
        """a^2 + 2 half"""
        if not self.few:
            return self.diagonal(self.twice(self.pairs(a, half)), a)[0]
        lo, hi = self.square3(a[:3]), self.square3(a[3:])      # 2 a0 a1 = a0^2 + a1^2 - (a0 - a1)^2
        return lo[:3] + self.sub(self.ends(lo, hi), self.square3(self.distance(a[:3], a[3:])[0]) + [0] * 3)[0]

    # -- the reduction
    def fold(self, low, x, extra, more=0):
        """low + x delta + 2^192 (extra - x3) in six words and a carry; x has three words and a small fourth.
        'more' is added to the last word.  With y = 2^64 and e = 2^32 x:  x delta = x + y^2 x + (y - 1) e."""
        t, c = self.add(low[:5], [x[0], x[1], x[2], x[1], x[2]])
        g = self.up(x[3] + more, c)
        e = [x[0] << 32, self.join(x[0], x[1], 32), self.join(x[1], x[2], 32), x[2] >> 32 if zero(x[3]) else self.join(x[2], x[3], 32)]
        u, c = self.sub([t[0]] + e[:3], e)
        u.append(self.down(e[3], c))
        v, c = self.add(u[2:4], [x[0], extra])
        v.append(self.up(u[4], c))
        s, c = self.add(t[1:] + [low[5]], [u[1]] + v + [g])
        return [u[0]] + s, c

    def reduce(self, w, top=0, low=0, negate=False, below=False):
        """+-(w + 2^768 top + 2^384 low) modulo p, in T; top < 8 and -1 <= low < 8, where low = -1 only if the sum is at least -p (below: it can be).
        2^384 is added first, so that the last carry says whether the folded sum has reached p."""
        if self.rare is not None and not below:          # the carries are rare, and so is a last word of all ones
            t, c = self.fold(w[3:9], w[9:12] + [top], top + low)
            self.count(c)
            r, c = self.fold(w[:3] + t[:3], t[3:] + [0], 0, 1)
            self.count(c)
            r[5] = r[5] - 1
            return self.negative(r) if negate else r
        t, c = self.fold(w[3:9], w[9:12] + [top], top + low + 1)
        high = self.f.word(c)
        r, c = self.fold(w[:3] + t[:3], t[3:] + [high], high)
        if negate:
            return self.sub(self.p_where(self.f.carry_mask(c)), r)[0]
        return self.sub(r, self.delta_where(c, True))[0]
