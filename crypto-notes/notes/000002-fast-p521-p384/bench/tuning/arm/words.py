"""Products and reductions for P-384 on lists of six words, in several designs.  A word is a value of emit.py or a small integer; a carry is 0 or
(the instruction that sets the flags, the condition under which it is 1)."""
from emit import V

NOT = dict(cs="cc", cc="cs")


class Ops:
    def __init__(self, f, product=36, reduce="fold"): self.f, self.products, self.how, self.known, self.flags = f, product, reduce, {}, None

    # -- words and chains
    def reg(self, x): return x if isinstance(x, V) else "xzr" if x == 0 else self.known.setdefault(x, V("x", const=x))
    def op(self, name, *a): return self.f.op(name, *a)

    def link(self, names, cond, x, y, c):
        if c == 0 and (y == 0 or x == 0 and cond == "cs"):
            return (x if y == 0 else y), 0
        assert c == 0 or c == (self.flags, cond), "the carry is gone"
        d = V("x")
        self.flags = self.f(names[c != 0], d, self.reg(x), y if c == 0 and isinstance(y, int) else self.reg(y), carry=c and c[0], sets=True)
        return d, (self.flags, cond)

    def chain(self, names, cond, xs, ys, c):
        out = []
        for x, y in zip(xs, ys, strict=True):
            d, c = self.link(names, cond, x, y, c)
            out.append(d)
        return out, c

    def add(self, xs, ys, c=0): return self.chain(("adds", "adcs"), "cs", xs, ys, c)
    def sub(self, xs, ys, c=0): return self.chain(("subs", "sbcs"), "cc", xs, ys, c)
    def up(self, x, c): return self.add([x], [0], c)[0][0]
    def down(self, x, c): return self.sub([x], [0], c)[0][0]
    def mul(self, a, b): return [self.op("mul", a, b), self.op("umulh", a, b)]
    def shrd(self, lo, hi, n): return self.op("extr", hi, lo, n)
    def plus(self, x, y): return x + y if isinstance(x, int) and isinstance(y, int) else x if y == 0 else y if x == 0 else self.op("add", x, y)

    def by(self, name, c, *a, negate=False, form=None):
        """an instruction that reads the carry"""
        assert c[0] is self.flags, "the carry is gone"
        return self.f.op(name, *a, NOT[c[1]] if negate else c[1], carry=c[0], form=form)

    def word(self, c): return self.by("cset", c) if c else 0

    def unless_delta(self, r, c):
        """r less 2^384 - p unless c"""
        low, one = self.by("csetm", c, negate=True, form="w"), self.by("cset", c, negate=True)
        return self.sub(r, [self.op("neg", low), low, one, 0, 0, 0])[0]

    def p_less(self, r, c):
        """p if c, else 0, less r"""
        low, m = self.by("csetm", c, form="w"), self.by("csetm", c)
        return self.sub([low, self.op("eor", m, low), self.op("add", m, m), m, m, m], r)[0]

    def fe_add(self, a, b):
        """any six words plus a value up to p"""
        s, c = self.add(a, b)
        low, one = self.by("csetm", c, form="w"), self.word(c)
        return self.add(s, [self.op("neg", low), low, one, 0, 0, 0])[0]

    # -- products of n words
    def rows(self, a, b, start=None):
        t, out = start and list(start), []
        for y in b:
            t = self.row(t, a, y)
            out.append(t.pop(0))
        return out + t

    def row(self, t, a, y):
        """t + a y.  The products with even words do not overlap, nor do those with odd words: two chains in turn."""
        n, words = len(a), lambda xs: [w for x in xs for w in self.mul(y, x)]
        if t is None:
            even, odd = words(a[0::2]), words(a[1::2])
            s, c = self.add(even[1:n], odd[:n - 1])
            return [even[0]] + s + [self.up((even + odd)[n if n % 2 else -1], c)]
        if n % 2:
            even = words(a[0::2])
            s, c = self.add(t, even[:n])
            top = self.up(even[n], c)
            u, c = self.add(s[1:], words(a[1::2]))
            return [s[0]] + u + [self.up(top, c)]
        odd = words(a[1::2])
        s, c = self.add(t[1:], odd[:n - 1])
        top = self.up(odd[n - 1], c)
        s, c = self.add([t[0]] + s, words(a[0::2]))
        return s + [self.up(top, c)]

    def fewer(self, a, b):
        """a b by Karatsuba's method on halves of three words.  With Y = 2^192, a = a0 + a1 Y, L = a0 b0 = L0 + L1 Y, H = a1 b1 and T = L1 + H0,
            a b = (1 + Y) (L + H Y) - (a0 - a1) (b0 - b1) Y,      (1 + Y) (L + H Y) = L0 + (L0 + T) Y + (T + H1) Y^2 + H1 Y^3.
        The differences stay as they wrap, a0 - a1 = d - s Y and b0 - b1 = e - t Y with borrows s and t, so their product is
        d e - (s e + t d) Y + s t Y^2.  All that reaches Y^3 gathers in one word k, not negative at the end since a b >= H Y^2."""
        half = self.rows if self.products == 27 else self.six
        L = half(a[:3], b[:3])
        e, c = self.sub(b[:3], b[3:])
        t = self.by("csetm", c)
        d, c = self.sub(a[:3], a[3:])
        x, k = [self.by("csel", c, w, "xzr") for w in e], self.by("csel", c, t, "xzr")       # s e, and k = -s t
        x, c = self.add(x, [self.op("and", w, t) for w in d])
        k = self.up(k, c)
        H = half(a[3:], b[3:])
        T, c = self.add(L[3:], H[:3])
        k = self.by("cinc", c, k)                                        # the carry of T counts at Y^2 and at Y^3
        u, c = self.add(H[3:], x, c)
        k = self.up(k, c)
        u, c = self.add(L[:3] + u, T + T)
        k = self.up(k, c)
        u, c = self.sub(u, half(d, e))
        return L[:3] + u + self.add(H[3:], [self.down(k, c), 0, 0])[0]

    def six(self, a, b):
        """Three words by three in six word products.  With y = 2^64 and P = a[0] b[0] + a[1] b[1] y + a[2] b[2] y^2,
            a b = (1 + y + y^2) P - the sum over i < j of (a[i] - a[j]) (b[i] - b[j]) y^(i + j).
        Where a[i] < a[j] the two words of b trade places and the first factor is d = |a[i] - a[j]|.  The second wraps to e - t y: the term is d e - t d y."""
        p, m, x = [self.mul(u, v) for u, v in zip(a, b)], [], []
        for i, j in (0, 1), (0, 2), (1, 2):
            (d,), c = self.sub([a[i]], [a[j]])
            d, u, v = self.by("cneg", c, d), self.by("csel", c, b[j], b[i]), self.by("csel", c, b[i], b[j])
            (e,), c = self.sub([u], [v])
            m.append((d, e)); x.append(self.by("csel", c, d, "xzr"))     # t d
        m = [self.mul(d, e) for d, e in m]
        P = p[0][:1] + self.add([p[0][1], p[1][1], p[2][1]], [p[1][0], p[2][0], 0])[0]
        r = P[:1] + self.add(P, P[1:] + [0])[0]                          # (1 + y) P
        r[2:] = self.add(r[2:] + [0], self.add(P, x + [0])[0])[0]
        m = m[0][:1] + self.add([m[0][1]] + m[2], m[1] + [0])[0]         # a high word is below y - 1 and takes a carry
        return r[:1] + self.sub(r[1:], m + [0])[0]

    def product(self, a, b, start=None):
        """a b + start (six words or None): twelve words, from 36, 27 or 18 word products."""
        if self.products == 36:
            return self.rows(a, b, start)
        w = self.fewer(a, b)
        if start:
            s, c = self.add(w[:6], start)
            w = s + self.add(w[6:], [0] * 6, c)[0]
        return w

    def pairs(self, a):
        """The sum of a[i] a[j] 2^(64 (i + j)) over i < j, in layers whose products do not overlap: eleven words."""
        w = {}
        for ch in (((2, 3),), ((1, 3), (2, 4)), ((1, 2), (1, 4), (3, 4)), ((0, 2), (0, 4), (1, 5), (3, 5)), ((0, 1), (0, 3), (0, 5), (2, 5), (4, 5))):
            at, c = sum(ch[0]), 0
            for x in [v for i, j in ch for v in self.mul(a[i], a[j])]:
                (w[at],), c = self.add([w.get(at, 0)], [x], c)
                at += 1
        return [0] + [w[k] for k in range(1, 11)]

    def twice(self, w):
        """2 w by shifts, without flags: as many words, and the top bit."""
        k = 1 if w[0] == 0 else 0
        return w[:k] + [self.op("lsl", w[k], 1)] + [self.op("add", self.op("lsr", lo, 63), hi, "lsl #1") for lo, hi in zip(w[k:], w[k + 1:])], self.op("lsr", w[-1], 63)

    def diagonal(self, w, a): return self.add(w, [v for y in a for v in self.mul(y, y)])

    def square(self, a):
        """21 word products; beside products of 18, three squares of three words, in 18: with a = a0 + a1 Y, L = a0^2 and H = a1^2,
        a^2 = L + (L + H - |a0 - a1|^2) Y + H Y^2, where the borrow of a0 - a1 chooses between that difference and a1 - a0."""
        if self.products != 18:
            w, top = self.twice(self.pairs(a))
            return self.diagonal(w + [top], a)[0]
        L, n = self.square3(a[:3]), self.sub(a[3:], a[:3])[0]
        d, c = self.sub(a[:3], a[3:])
        d, H = [self.by("csel", c, x, y) for x, y in zip(n, d)], self.square3(a[3:])
        u, c = self.add(L, H)
        k = self.word(c)
        u, c = self.sub(u, self.square3(d))
        return L[:3] + self.add(L[3:] + H, u + [self.down(k, c), 0, 0])[0]

    def square3(self, a):
        """2 (a[0] a[1] y + a[0] a[2] y^2 + a[1] a[2] y^3) + a[0]^2 + a[1]^2 y^2 + a[2]^2 y^4"""
        w, x = self.mul(a[0], a[1]) + self.mul(a[1], a[2]), self.mul(a[0], a[2])
        w[1:] = self.add(w[1:], x + [0])[0]
        w, c = self.add(w, w)
        return self.diagonal([0] + w + [self.word(c)], a)[0]

    # -- reductions
    def times_delta(self, low, hi):
        """low + (2^384 - p) (x0..x3) + (extra - x3) 2^192: callers count x3 in extra"""
        x0, x1, x2, x3, extra = hi
        t, c = self.add(low[:5], [x0, x1, x2, x1, x2])
        g = self.up(x3, c)
        e = [self.op("lsl", x0, 32), self.shrd(x0, x1, 32), self.shrd(x1, x2, 32), self.op("lsr", x2, 32) if x3 == 0 else self.shrd(x2, x3, 32)]
        u, c = self.sub([t[0]] + e[:3], e)
        u.append(self.down(e[3], c))
        v, c = self.add(u[2:4], [x0, extra])
        v.append(self.up(u[4], c))
        s, c = self.add(t[1:] + [low[5]], [u[1]] + v + [g])
        return [u[0]] + s, c

    def reduce(self, w, tops=(), low=0, negate=False):
        """w + 2^768 (sum of tops) + 2^384 low modulo p, at most p; by Montgomery's method over 2^384, without low.
        Either way r + 2^384 c exceeds the value by 2^384 - p (the 1 below), which the last step takes off or keeps."""
        h = 0
        for x in tops:
            h = self.plus(h, x)
        if self.how == "montgomery":
            assert low == 0
            r, c = self.montgomery(w, h)
        else:
            t, c = self.times_delta(w[3:9], w[9:12] + [h, self.plus(self.plus(h, low), 1)])
            top = self.word(c)
            r, c = self.times_delta(w[:3] + t[:3], t[3:] + [top, top])
        return self.p_less(r, c) if negate else self.unless_delta(r, c)

    def montgomery(self, t, h):
        """(t + 2^768 h) / 2^384 in the form of the second fold: r + 2^384 c is d = 2^384 - p more than a value up to 2 p.  With y = 2^64, step i takes
        q = t[i] (2^32 + 1) mod y and adds q p y^i = q y^(i + 6) - q d y^i.  For lo = 2^32 q mod y = 2^32 t[i] mod y and hi = q >> 32,
            q d = (q - lo) + (lo - hi) y + (hi + q) y^2,      q - lo = t[i] - b y,      b the carry of t[i] + lo,
        so word i vanishes, word i + 1 gains hi + b - lo and word i + 2 loses hi + q.  One chain serves a step: it adds hi + b to word i + 1, which fixes
        the next q; takes the next lo, with hi in its empty half, from word i + 2; and takes the next q from word i + 3.  Where the chain turns from
        adding to subtracting, a carry k is read as the borrow 1 - k, so that word is owed 1.  What a word is owed, less the borrow that an earlier
        chain leaves there, is 0 or 1 and joins hi.  Word 7 gets its 1 with the fold."""
        t, q, lo, hi, turn = list(t), [], [], [], lambda c: (c[0], NOT[c[1]])

        def quotient(x):
            lo.append(self.op("lsl", x, 32)); q.append(self.op("add", x, lo[-1])); hi.append(self.op("lsr", q[-1], 32))
        quotient(t[0])
        t[1:3], c = self.sub(t[1:3], [lo[0], q[0]])
        owed = {1: 0, 2: 1, 3: self.word(turn(c))}
        for i in range(6):
            (t[i + 1],), c = self.add([t[i + 1]], [self.plus(hi[i], owed[i + 1])], self.add([t[i]], [lo[i]])[1])
            if i < 5:
                quotient(t[i + 1])
                t[i + 2:i + 4], c = self.sub(t[i + 2:i + 4], [self.op("orr", lo[i + 1], hi[i]), q[i + 1]], turn(c))
                owed[i + 4] = self.word(turn(c) if i < 3 else c)         # for words 7 and 8 the borrow itself
        t[7:], c = self.sub(t[7:], [self.plus(hi[5], owed[7]), owed[8], 0, 0, 0], turn(c))
        k = self.up(h, turn(c))
        s, c = self.add(t[6:], q)
        k = self.up(k, c)                                                # the top word plus 1, from 0 to h + 2
        e = self.op("lsl", k, 32)
        (low,), c = self.sub([k], [e])                                   # k d + y = (k - e) + (e + 1) y + k y^2
        return self.add(s, [low, self.up(e, turn(c)), k, 0, 0, 0])
