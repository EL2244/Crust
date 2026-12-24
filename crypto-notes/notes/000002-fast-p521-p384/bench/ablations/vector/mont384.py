"""P-384 on IFMA, one element a lane, with Montgomery's reduction in place of the fold, or at the low end beside it.

Mont384: limbs of 48 bits. With y = 2^32 and s = y (t mod 2^16), q = t + s makes t + q (y - 1) = x (q >> 16), so a column t needs no carry to be
cleared: q >> 16 goes one column on, -(q + s) two, -(q >> 16) three, and q eight. steps: how many columns are cleared; the columns above those that
remain are folded as in ifma384.py, and elements are held times x^steps. by: s by "bytes", or by "mad", which clears 52 bits and leaves q >> 20 for the
high sum of the next column. serial: these values start the sums of products (fewer operations, a far longer path).

Word384: eight steps by the multiplier on limbs of 50 or 52 bits, where the terms of p are off the limb borders. 52 bits need no merge, but exact
ripples, and no sum is a factor."""
from engine import Engine, P384
from ifma384 import U, Ifma384Columns, Ifma384Lanes, wrap
from ifma384rows import bytes_of
from ssa import ANY, M52, Refused, Rng

X, Y = 2**48, 2**32


class Mont384(Ifma384Columns):
    two_forms = False

    def __init__(self, lanes=4, vertical=False, steps=8, by="bytes", serial=False, kara=False, **options):
        Ifma384Lanes.__init__(self, lanes, vertical, kara=kara, **options)
        self.steps, self.by, self.serial, self.scale = steps, by, serial, X**steps % P384
        self.cuts = 0 if steps == 8 else min(8, 10 - steps)                 # columns with a part at y x^j; the first two are held negated
        self.wpos = self.wpos[:8] + [[(-1 if j < 2 else 1) * Y * X**j] * lanes for j in range(self.cuts)]
        self.masks = 2 * (steps < 8)
        self.name = self.name.replace("-k", f"-mont{steps}{by}{'-s' * serial}-k", 1)

    def columns(self, g, terms, tag):
        """lo[j], hi[j]: the terms of column j, and those that count 16 times in it."""
        cut = self.kara and (self.ksq or any(a is not b for a, b, _, _ in terms))
        S = self.pairs(g, terms, cut)
        half = lambda h, col: [(h,) + t for t in col]
        if not cut:
            return [half("lo", c) for c in S[0]] + [[]], [[]] + [half("hi", c) for c in S[0]]
        part = lambda k, j, first=(): self.join(g, (tag, k, j), list(first) + half("lo", S[k][j]), half("hi", S[k][j - 1]) if j else [])
        P, R = ([part(k, j) for j in range(8)] for k in (0, 2))
        mid = [g.sub(part(1, j, [P[4 + j] if j < 4 else R[j - 4]]), g.add(P[j], R[j])) for j in range(8)]
        return [[x] for x in P[:4] + mid + R[4:]], [[] for _ in range(16)]

    def join(self, g, name, lo, hi):
        """A column; a constant starts it where nothing else does."""
        free = lambda ts: all(isinstance(t, tuple) for t in ts)
        K = lambda h: [g.unknown([(name[0], name[1:] + (h,), l) for l in range(self.lanes)])]
        if not hi:
            return g.total(K("lo") * free(lo) + lo)
        small = g.choose(name, lambda: self.m16 and free(hi) and (free(lo) or not self.serial) and all(x is ANY or (not x.k and 0 <= x.lo and x.hi < X) for x in g.total(hi).r))
        if free(lo) and not small and (self.merge == "chain" or not lo) and (free(hi) or name[1] > 2):
            return g.total([g.sll(g.total(K("hi") * free(hi) + hi), 4)] + lo)
        low = g.total(K("lo") * free(lo) + lo)
        return g.scaled(low, g.total(hi), 16) if small else g.add(low, g.sll(g.total(K("hi") * (free(hi) and not free(lo)) + hi), 4))

    def product(self, g, terms, start, tag):
        k, (lo, hi) = self.steps, self.columns(g, terms, tag)
        late, late16, q = [[] for _ in range(16)], [[] for _ in range(16)], []

        def column(j):
            if self.serial:
                return self.join(g, (tag, j), late[j] + lo[j], late16[j] + hi[j])
            c = g.total([self.join(g, (tag, j), lo[j], hi[j])] + late[j])
            return g.add(c, g.sll(g.total(late16[j]), 4)) if late16[j] else c
        for i in range(k):
            t = column(i)
            near = i + 2 < k or k == 8               # else -y q joins the parts at y x^j
            if self.by == "mad":
                q.append(g.times_low(t, t, 32))
                w, r, to = g.times_low(q[i], t, 32) if near else q[i], g.sra(q[i], 20, "wide"), late16
            else:
                s = bytes_of(g, "shufb", t, [None if b % 8 not in (4, 5) else b - 4 for b in range(8 * self.lanes)], [x if x is ANY else Rng(0, (2**16 - 1) * Y) for x in t.r])
                q.append(g.add(t, s))
                w, r, to = g.add(q[i], s) if near else q[i], g.sra(q[i], 16, "wide"), late
            to[i + 1].insert(0, r), late[i + 2].append(("-", w))
            to[i + 3] += [("-", r)] * near
        h = [column(j) for j in range(k + 8, 16)]
        more = lambda j: [w[j] if s > 0 else ("-", w[j]) for s, w in start if not g.is_zero(w[j])]
        for j in range(8):
            lo[k + j].insert(0, (h + q)[j])
            late[k + j] += h[j - 2:j - 1] * (j > 1) + more(j)
        d = [[q[k - 2 + j]] + h[j:j + 1] if j < 2 else [h[j - 2]] + [("-", x) for x in h[j:j + 1]] for j in range(self.cuts)]
        return [column(k + j) for j in range(8)] + [g.total(x + more(8 + j)) for j, x in enumerate(d)]

    def carry(self, g, w, tag):
        if self.steps == 8:
            return super().carry(g, w, tag)
        c, d, n = [x or g.zero() for x in w[:8]], list(w[8:]), self.cuts
        v = lambda j: self.v(g, c[j], tag, j, *((d[j], None) if j > 1 else (None, d[j])))
        if n == 8:
            v7 = v(7)
            q = self.out(g, v7, tag, 7, None)
            c[0], c[2], d[0], d[2] = (self.plus(g, x, q, 1, None) for x in (c[0], c[2], d[0], d[2]))
        else:
            c[n:] = [wrap(g, x, (tag, "c%d" % j), (-2**65, 2**66)) for j, x in enumerate(c[n:], n)]
            c[0], c[2] = self.top(g, c)
        vs = [v7 if j == 7 else v(j) for j in range(n)]
        out = []
        for j in range(8):
            up = self.lift(g, tag, j, True, U) if j == 0 or j > n else None
            limb = g.bytes2(c[j], vs[j], 4, 2) if j < n else g.low(c[j], 48, None if g.is_zero(up) else up)
            if j > n:
                g.rooms[tag, j] = 2**13, (0, 2**16)
            out.append(self.plus(g, limb, up, 1, None) if j == 0 else g.add(limb, self.out(g, vs[j - 1], tag, j - 1, True) if j <= n else self.over(g, c[j - 1])))
        return out


class Word384(Engine):
    p, passes, helps = P384, True, True

    def __init__(self, lanes=4, vertical=False, bits=52, serial=False, chain=99):
        self.lanes = self.slots = lanes
        if vertical:
            self.slots, self.copies = 1, lanes
        self.bits, self.serial, self.chain, self.scale = bits, serial, chain, pow(2, 8 * bits, P384)
        self.top = 40         # limb 7 has room for multiples of p
        self.pos, self.width = [[bits * j] * lanes for j in range(8)], [[bits] * lanes] * 7 + [[self.top] * lanes]
        self.wpos = [[2**(bits * j)] * lanes for j in range(8)]
        self.full = self.bare = bits == 52
        self.mad = self.biases = not self.full
        self.slack, self.room = 0 if self.full else 2.0**-30, 2**9
        self.name = f"p384-ifma{64 * lanes}-{'vertical' if vertical else 'lanes'}-word{bits}" + "-s" * serial + (f"-c{chain}" if chain < 99 else "")

    def excess(self, size, plan, script, planner): return len(script["biased"]) * self.full
    def most(self, role): return [[2**52 >> (role == "s" and not self.full)] * self.lanes] * 7 + [[2**(self.top + 3)] * self.lanes]
    def first_range(self, r, l, wide): return Rng(0, 2**56 if wide else 2**self.width[r][l] - 1)
    def input_range(self, g, key, r): return [Rng(0, 2**self.width[r][0] - 1)] * self.lanes if self.full else super().input_range(g, key, r)
    def sparse(self): return {0: Y - 1, 1: -2**(96 - self.bits), 2: -2**(128 - 2 * self.bits), 7: 2**(384 - 7 * self.bits)}

    def nothing(self, g, tag, slots):
        if self.full:
            raise Refused("no room for a multiple of p")
        u, sp = 2**self.bits, self.sparse()         # m p, and r units of each limb borrowed from the next
        return [g.linear([{(tag, "m", l): sp.get(j, 0), **({(tag, "r", l): u - (j > 0)} if j < 7 else {(tag, "r", l): -1})} if l in slots else {} for l in range(self.lanes)], (0, 64))
                for j in range(8)]

    def product(self, g, terms, start, tag):
        e, sp = 52 - self.bits, self.sparse()
        lo, hi, twice = ([[] for _ in range(16)] for _ in range(3))
        for a, b, ca, cb in terms:
            for i in range(8):
                for j in range(i if a is b else 0, 8):
                    two = a is b and i != j
                    if two and self.full:
                        twice[i + j].append(("lo", a[i], a[j], (ca[i], ca[j]))), twice[i + j + 1].append(("hi", a[i], a[j], (ca[i], ca[j])))
                    else:
                        t = a[i], g.twice(b[j]) if two else b[j], (ca[i], [x * (1 + two) for x in cb[j]])
                        lo[i + j].append(("lo",) + t), (lo if self.full else hi)[i + j + 1].append(("hi",) + t)
        K = lambda j: g.unknown([(tag, j, l) for l in range(self.lanes)])
        late, late16 = [[] for _ in range(16)], [[] for _ in range(16)]
        up = late if self.full else late16

        def column(j):
            first = [g.twice(g.total([K(j)] + twice[j], self.chain))] if twice[j] else []
            mads = lambda ts: [t for t in ts if isinstance(t, tuple)]
            rest = lambda ts: [t for t in ts if not isinstance(t, tuple)]
            if self.serial:
                c = g.total((first + rest(late[j]) or [K(j)]) + lo[j] + mads(late[j]), self.chain)
                h = rest(late16[j]) + hi[j] + mads(late16[j])
            else:
                c = g.total([g.total([g.total((first or [K(j)]) + lo[j], self.chain)] + mads(late[j]))] + rest(late[j]))
                h = [g.total([g.total(hi[j], self.chain)] + mads(late16[j]))] * bool(hi[j] or late16[j]) + rest(late16[j])
            return g.add(c, g.sll(g.total(h, self.chain), e)) if h else c
        for i in range(8):
            t = column(i)
            s = g.times_low(t, t, 32)               # its low 52 bits are the quotient q, and t + q (y - 1) = 2^52 ((s >> 52) + (q >> 20))
            q = g.narrow_to(s, [x if x is ANY else Rng(0, M52) for x in s.r])
            n = g.new("sub", q.r, (g.const([M52]), s), m52=True)                      # 2^52 - 1 - q in the low 52 bits
            up[i + 1] += [g.sra(s, 52, "wide"), ("hi", q, g.const([Y]), (M52, Y))]
            for j in (1, 2, 7):
                c = g.const([abs(sp[j])])
                late[i + j].append(("lo", q if j == 7 else n, c, (M52, abs(sp[j])))), up[i + j + 1].append(("hi", q if j == 7 else n, c, (M52, abs(sp[j]))))
        for j in range(8):
            late[8 + j] += [w[j] if s > 0 else ("-", w[j]) for s, w in start if not g.is_zero(w[j])]
        c = [column(8 + j) for j in range(8)]
        # the complements have added (2^52 - 1) (2^96 + 2^128) at each step
        left = M52 * (2**96 + 2**128) * sum(2**(self.bits * i) for i in range(8)) * pow(self.scale, -1, P384) % P384
        c[0] = g.narrow_to(c[0], [x if x is ANY else x.plus(Rng(0, 0, None, g.word(left).e)) for x in c[0].r])
        return c

    def carry(self, g, w, tag):
        b, c = self.bits, [x or g.zero() for x in w]
        g.rooms[tag, 7] = 2**33 + 2**(386 - 7 * b), (0, 2**self.top)
        if g.choose((tag, "bare"), lambda: all(r is ANY or (set(r.k) <= g.outer and -2**55 < r.lo < 0) for r in c[7].r)):      # a difference of carried values gets a multiple of p
            for j, v in self.sparse().items():
                c[j] = g.add(c[j], g.linear([{(tag, "p", l): v} for l in range(self.lanes)], (0, 64)))
        if self.full:
            for j in range(7):
                c[j + 1] = g.add(c[j + 1], g.sra(c[j], b, "wide"))
            def held(l, x):                         # free constants keep limb 7 in a window
                if set(x.k) <= g.outer:
                    return x
                g.need(x, 0, x.hi - x.lo + 2**37, "wide")
                return Rng(0, x.hi - x.lo + 2**37, None, x.e)
            out = [g.low(x, b) for x in c[:7]] + [g.narrow_to(c[7], g.each(held, (c[7],), None, None))]
        else:
            up = [g.unknown([(tag, ("r", j), l) for l in range(self.lanes)], 2**b, 0, 2**52 - 2**b, True) for j in range(7)]
            low = [g.low(x, b, None if g.is_zero(t) else t) for x, t in zip(c, up)] + [c[7]]
            out = low[:1] + [g.add(low[j], g.srl(c[j - 1], b, "wide")) for j in range(1, 8)]
        return out
