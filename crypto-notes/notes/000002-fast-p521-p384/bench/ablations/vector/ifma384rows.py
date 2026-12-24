"""P-384 on IFMA with an element across lanes: eight limbs of 48 bits in m registers, limb m i + r in lane i of register r.

A product a b is the sum over j < 4 of x^j (a b_j + a4 b_(j+4)), with a4 = x^4 a modulo p prepared once for a left factor and the limbs of b broadcast.
The sums for each j are rotated into place; what wraps round is h, the columns from x^8 on, and already counts for the term 1 of
x^8 = 1 + x^2 + y (x^2 - 1), y = 2^32. A wide vector: the columns modulo 8 (c), then h. The carry adds x^2 h to c, makes d = x^2 h - h, and cuts as
ifma384.py does; the top of column 7 rides along with h, and its share -y comes out of the top bytes of lane 7.

Options. regs: 1 or 2 registers an element. right: limbs of the right factor by "load" or "perm". inter: elements interleaved lane by lane.
merge: "mad" (16 H by the multiplier, where H < 2^48) or "shift". lift: raises by "bytes" (under a mask), "shrd" or "add". square: "own" (fewer
multiplications) or "plain". start (0, 1, 2): rotated sums start the next ones (fewer operations, a longer path). chain: most multiply-adds in a row.
bytes: shifts by whole bytes as byte shuffles."""
import emit
import ssa
from engine import Engine, P384
from ssa import ANY, M52, M64, Rng

X, Y = 2**48, 2**32


def bytes_of(g, name, a, idx, r, into=None, zero=False):
    """A byte permutation of a (permb: across the register, shufb: within 128 bits). idx: a source byte for each byte, None where into shows or 0 stands.
    The caller gives the ranges, which the emulation checks."""
    key = (name, a.id, tuple(idx), into and into.id)
    if key not in g.memo:
        masked = into is not None or (name == "permb" and None in idx)
        words = [sum((0x80 * (name == "shufb") if b is None else b % 16 if name == "shufb" else b) << 8 * k for k, b in enumerate(idx[8 * l:8 * l + 8])) for l in range(g.lanes)]
        mask = ("bits", sum(1 << k for k, b in enumerate(idx) if b is not None)) if masked else None
        g.memo[key] = g.new(name, r, (a, g.const(words)) + (into,) * (into is not None), imm=tuple(idx), mask=mask)
    return g.narrow_to(g.memo[key], r)


def _run_bytes(op, a):
    flat = lambda v: [x >> 8 * k & 255 for x in v for k in range(8)]
    s, old = flat(a[0]), flat(a[2]) if len(a) > 2 else None
    out = [s[b] if b is not None else old[k] if old else 0 for k, b in enumerate(op.imm)]
    return [sum(b << 8 * k for k, b in enumerate(out[8 * l:8 * l + 8])) for l in range(len(a[0]))]


def _print_bytes(w, op, i):
    a = w.get(op.src[0])
    x = w.get(op.src[1], op.name == "shufb" and len(set(op.src[1].const)) > 1)
    d = w.over(op.src[2], i) if len(op.src) > 2 else w.r()
    k = "" if op.mask is None else w.mask(op.mask) + ("" if len(op.src) > 2 else "{z}")
    w.put(f"vpermb {a}, {x}, {d}{k}" if op.name == "permb" else f"vpshufb {x}, {a}, {d}{k}")
    return d


def or_and(g, h, c, m, r):
    """h | (c & m)"""
    return g.new("orand", r, (h, c, g.const(m)))


def _print_or_and(w, op, i):
    b, c = w.get(op.src[1]), w.get(op.src[2], True)
    d = w.over(op.src[0], i)
    w.put(f"vpternlogq $0xf8, {c}, {b}, {d}")
    return d


ssa.EXTRA.update(permb=_run_bytes, shufb=_run_bytes, orand=lambda op, a: [h | c & m for h, c, m in zip(*a)])
emit.PRINT.update(permb=_print_bytes, shufb=_print_bytes, orand=_print_or_and)
emit.CLASS.update(permb="perm", shufb="shuf", orand="alu")


class Across(Engine):
    """What the layouts share: lane i of element e, and steps written for one element."""
    p, slack, passes, room, typical = P384, 2.0**-5, True, 2**40, 1.25

    def place(self, lanes, regs, inter):
        self.lanes, self.m, self.n = lanes, regs, 8 // regs
        self.slots = lanes // self.n
        self.interleaved = inter and self.slots > 1
        self.loads = self.slots > 1 and not self.interleaved
        self.at = [[i * self.slots + e if self.interleaved else e * self.n + i for i in range(self.n)] for e in range(self.slots)]
        self.where = {l: (e, i) for e, row in enumerate(self.at) for i, l in enumerate(row)}
        self.pos = [self.each(lambda i: 48 * self.limb(r, i)) for r in range(regs)]
        self.width = [[48] * lanes for _ in range(regs)]

    def limb(self, r, i): return self.m * i + r
    def each(self, f): return [f(self.where[l][1]) for l in range(self.lanes)]
    def on(self, *lanes): return sum(1 << l for l in range(self.lanes) if self.where[l][1] in lanes)

    def idx(self, pattern):
        """pattern[i]: the lane of the element to take (from a second register: n and up), or None"""
        return [None if t is None else self.at[e][t % self.n] + self.lanes * (t // self.n) for l in range(self.lanes) for e, i in [self.where[l]] for t in [pattern[i]]]

    def perm(self, g, a, pattern, mask=None, old=None): return g.perm(a, self.idx(pattern), mask, old)
    def perm2(self, g, a, b, pattern, zero=None): return g.perm2(a, b, self.idx(pattern), zero)
    def rot(self, g, a, s): return self.perm(g, a, [(i - s) % self.n for i in range(self.n)])

    def byte_idx(self, f):
        """f(i): eight pairs (lane of the element, byte) or None"""
        return [None if t is None else 8 * self.at[e][t[0]] + t[1] for l in range(self.lanes) for e, i in [self.where[l]] for t in f(i)]

    def lane(self, v, l, i): return v.r[self.at[self.where[l][0]][i]]      # the range of lane i of the element to which lane l belongs
    wide_limit = 0.3

    def carry_room(self, r, l): return 0, 2**47
    def bcast(self, g, v, s): return g.bcast(v, self.at[s][0], self.n) if self.loads else g.perm(v, self.move([s] * self.slots))

    def nothing(self, g, tag, slots):
        """A multiple of p with all limbs positive."""
        pl = [X + Y - 1, X - 1, X - Y - 2] + [X - 1] * 5
        return [g.linear([{(tag, "m", self.at[self.where[l][0]][0]): pl[self.limb(r, self.where[l][1])]} if l in slots else {} for l in range(self.lanes)], (0, 15))
                for r in range(self.m)]

    def K(self, g, tag, name, lanes=None):
        return g.unknown([(tag, name, l) if lanes is None or self.where[l][1] in lanes else None for l in range(self.lanes)])

    def wrap(self, g, a, name, i):
        """The same register, with lane i read as a number from 0 to 2^64 - 1."""
        r = list(a.r)
        for l in range(self.lanes):
            if self.where[l][1] == i and r[l] is not ANY:
                s = name + (l,)
                g.unknowns[s] = (2**64, -2**66, 2**66)
                r[l] = r[l].plus(Rng(0, 0, {s: 1.0}, {s: ssa.ONE}) if g.known is None else g.word(g.known.get(s, 0)))
        return g.narrow_to(a, r)

    def srl(self, g, a, n):
        """a >> n, by a shift or a byte shuffle"""
        if not self.bytes:
            return g.srl(a, n, "wide")
        for x in a.r:
            if x is not ANY:
                g.need(x, 0, M64, "wide")
        return bytes_of(g, "shufb", a, self.byte_idx(lambda i: [(i, b) for b in range(n // 8, 8)] + [None] * (n // 8)), [x if x is ANY else x.down(n) for x in a.r])

    def exact(self, g, a):
        """A factor that is right modulo 2^52 only, cut to its value."""
        if not a.m52:
            return a
        key = ("exact", a.id)
        if key not in g.memo:
            for x in a.r:
                if x is not ANY:
                    g.need(x, 0, M52, "exact")
            g.memo[key] = g.new("and", a.r, (a, g.const([M52])))
        return g.memo[key]

    def low_up(self, g, d, lanes):
        """2^32 (d modulo 2^16) in the lanes named"""
        return bytes_of(g, "shufb", d, self.byte_idx(lambda i: [None] * 4 + [(i, 0), (i, 1)] + [None] * 2 if i in lanes else [None] * 8),
                        [ANY if d.r[l] is ANY and i in lanes else Rng(0, (2**16 - 1) * Y * (i in lanes)) for l in range(self.lanes) for i in [self.where[l][1]]])

    def down_on(self, g, d, lanes):
        """d >> 16 with its sign, one lane on, into the lanes named"""
        r = []
        for l in range(self.lanes):
            i = self.where[l][1]
            x = self.lane(d, l, i - 1) if i in lanes else Rng(0, 0)
            if x is not ANY and i in lanes:
                g.need(x, -2**55, 2**55, "fold")
            r.append(x if x is ANY else x.down(16))
        name = "shufb" if self.n == 2 and not self.interleaved else "permb"
        spare = next((i for i in range(self.n) if all(x is not ANY and not x.k and x.lo == x.hi == 0 for x in (d.r[row[i]] for row in self.at))), None)
        fill = [None if name == "shufb" or spare is None else (spare, 0)] * 8
        return bytes_of(g, name, d, self.byte_idx(lambda i: [(i - 1, b) for b in (2, 3, 4, 5, 6, 7, 7, 7)] if i in lanes else fill), r)

    def raise_of(self, g, tag, r, unit=X):
        return g.unknown([(tag, ("raise", r), l) for l in range(self.lanes)], unit, 0, 15 * unit, True)

    def top_of(self, g, c, i):
        """The ranges of c with lane i cut to its bits from 48 on"""
        def cut(x):
            g.need(x, 0, M64, "wide top")
            return x.down(48).times(X)
        return [x if x is ANY or self.where[l][1] != i else cut(x) for l, x in enumerate(c.r)]

    def first(self, g, tag, c, d, v):
        """What goes to the first register: v >> 16 from the lane below, and to limb 0 the top of column 7 times 1 - y."""
        n, r = self.n - 1, []
        for l in range(self.lanes):
            i = self.where[l][1]
            x, a, b = self.lane(v, l, i - 1), self.lane(c, l, n), self.lane(d, l, n)
            if ANY in (x, a, b):
                r.append(ANY)
            elif i:
                g.need(x, 0, M64, "wide")
                r.append(x.down(16))
            else:
                g.need(b, 0, M64, "wide")
                r.append(a.down(48).plus(b.down(48).times(Y)))
        idx = self.byte_idx(lambda i: [(i - 1, b) for b in range(2, 8)] + [None] * 2 if i else [(n, 2), (n, 3), None, None, (n, 6), (n, 7), None, None])
        name, up = "shufb" if self.n == 2 and not self.interleaved else "permb", self.raise_of(g, tag, 0)
        if g.is_zero(up) or self.lift == "add":
            out = bytes_of(g, name, v, idx, r)
            return out if g.is_zero(up) else g.add(out, up)
        return bytes_of(g, name, v, idx, [x if x is ANY else x.plus(t) for x, t in zip(r, up.r)], up)

    def next(self, g, tag, r, v):
        """v >> 16 for register r, raised"""
        up = self.raise_of(g, tag, r, 1 if self.lift == "shrd" else X)
        if g.is_zero(up) or self.lift == "add":
            out = self.srl(g, v, 16)
            return out if g.is_zero(up) else g.add(out, up)
        if self.lift == "shrd":
            return g.shrd(v, up, 16, "wide")
        for x in v.r:
            if x is not ANY:
                g.need(x, 0, M64, "wide")
        return bytes_of(g, "shufb", v, self.byte_idx(lambda i: [(i, b) for b in range(2, 8)] + [None] * 2), [x if x is ANY else x.down(16).plus(t) for x, t in zip(v.r, up.r)], up)

    def close(self, g, tag, c, d):
        """Limbs from the columns c at x^j and d at y x^j."""
        v = [g.add(self.srl(g, a, 32), b) for a, b in zip(c, d)]
        up = [self.first(g, tag, c[-1], d[-1], v[-1])] + [self.next(g, tag, r + 1, x) for r, x in enumerate(v[:-1])]
        return [g.add(g.bytes2(a, b, 4, 2), u) for a, b, u in zip(c, v, up)]

    def merged(self, g, tag, lo, hi, c, first=()):
        """The sum for x^c: low halves, and 16 times the high halves of the sum before."""
        if not hi:
            return g.total(list(first) + lo, self.chain)
        h = g.total(hi, self.chain)
        if not lo and not first:
            return g.sll(h, 4)
        small = g.choose((tag, "small", c), lambda: self.merge == "mad" and all(x is ANY or (not x.k and 0 <= x.lo and x.hi < X) for x in h.r))
        low = g.total(list(first) + lo, self.chain)
        return g.scaled(low, h, 16) if small else g.add(low, g.sll(h, 4))


class Ifma384Rows(Across):
    def __init__(self, lanes=8, regs=1, right="load", inter=True, merge="mad", lift="bytes", square="own", start=False, chain=99, bytes=False):
        self.place(lanes, regs, inter)
        self.bytes = bytes
        self.right, self.merge, self.lift, self.square, self.start, self.chain = right, merge, lift, square, start, chain
        high = 4 // regs
        self.wpos = [[2**x for x in row] for row in self.pos] + [self.each(lambda i: (2**384 - 1) * X**self.limb(r, i) if i < high else None) for r in range(regs)]
        self.masks = (5 if regs == 1 else 3) + (lift == "bytes") * (regs - 1) + (square == "own" and regs == 1)
        self.name = f"p384-ifma{64 * lanes}-rows{regs}{'i' * self.interleaved}-{right}-{merge}-{lift}-{square}" + f"-s{int(start)}" * bool(start) + "-b" * bytes + (f"-c{chain}" if chain < 99 else "")

    def most(self, role):
        top = M52 if role == "b" else (M52 - X - 2**38) // (3 if role == "s" and self.square == "own" else 2)
        return [[top] * self.lanes for _ in range(self.m)]

    def shifted(self, terms):
        load = sum(b * (3 * a + 1 + (a if s and self.square == "own" else 0)) / 16 for a, b, s in terms)
        times = (1, 1, 1) if self.m == 1 else (1, 2, 2, 2)
        return sum(n * load >= 1 or self.merge != "mad" for n in times)

    def limbs(self, g, b, caps, js):
        """{j: (limb j of b in all lanes of its element, bound)}"""
        out = {}
        for j in js:
            r, i = j % self.m, j // self.m
            if self.right == "load" and (self.slots == 1 or self.interleaved):
                v = g.bcast(b[r], self.at[0][i], self.slots)
            else:
                v = self.perm(g, b[r], [i] * self.n)
            out[j] = v, [caps[r][self.at[self.where[l][0]][i]] for l in range(self.lanes)]
        return out

    def folded(self, g, low, s):
        """x^s a modulo p, from low, the registers of x^s a with x^8 taken as 1; s / m lanes have wrapped."""
        n, m, w, z = self.n, self.m, s // self.m, 2 // self.m
        out, ds = [], []
        for a in low:
            zero = self.n > w + z
            u = self.perm2(g, a, g.zero(), [i - z if z <= i < w + z else n for i in range(n)])
            ds.append(g.sub(u, a, self.on(*range(w)), u))
            out.append(g.add(u, a))
        reach = range(w + z)
        ups = [self.down_on(g, ds[-1], [i + 1 for i in reach if i + 1 < n])] + [g.sra(d, 16, "fold") for d in ds[:-1]]
        return [g.add(g.add(a, self.low_up(g, d, reach)), u) for a, d, u in zip(out, ds, ups)]

    def left(self, g, a, caps):
        """x^4 a, its bounds, and a rotated by four limbs"""
        key = ("left",) + tuple(v.id for v in a)
        w, z = 4 // self.m, 2 // self.m
        if key not in g.memo:
            low = [self.rot(g, self.exact(g, v), w) for v in a]
            g.memo[key] = self.folded(g, low, 4), low
        cap = lambda r, l, i: caps[r][self.at[self.where[l][0]][i % self.n]]
        return g.memo[key][0], [[cap(r, l, i - w) + cap(r, l, i - z + w) * (z <= i < w + z) + X + 2**37 for l in range(self.lanes) for i in [self.where[l][1]]]
                                for r in range(self.m)], g.memo[key][1]

    def product(self, g, terms, start, tag):
        m, n = self.m, self.n
        lo, hi = [[] for _ in range(m + 4)], [[] for _ in range(m + 4)]

        def put(c, u, v, cu, cv):
            lo[c].append(("lo", u, v, (cu, cv))), hi[c + 1].append(("hi", u, v, (cu, cv)))
        twice = lambda c: [2 * x for x in c]
        for a, b, ca, cb in terms:
            ready = any((k,) + tuple(v.id for v in a) in g.memo for k in ("left", "also a"))
            if a is b and self.square == "own" and m == 1 and not ready:    # five low limbs by three products, three high ones times x^5 (2 low + high)
                x, c = self.exact(g, a[0]), max(ca[0])
                x2 = g.twice(x)
                u, v = self.perm2(g, x, x2, [0, 1, 2, 11, 12, 3, 3, 4]), self.perm2(g, x, x2, [1, 1, 1, 1, 1, 3, 12, 4])
                w, = self.folded(g, [self.perm2(g, x, x2, [11, 12, 5, 6, 7, 8, 9, 10])], 5)
                bs = self.limbs(g, a, ca, (0, 2, 5, 6, 7))
                for j in (0, 2):
                    lo[j].append(("lo", u, bs[j][0], (2 * c, c), "factor", self.on(*range(5)))), hi[j + 1].append(("hi", u, bs[j][0], (2 * c, c), "factor", self.on(*range(5))))
                put(1, u, v, 2 * c, 2 * c)
                for j in (5, 6, 7):
                    put(j - 5, w, bs[j][0], 3 * c + X + 2**37, c)
                continue
            a4, c4, low = self.left(g, a, ca)
            if a is b and self.square == "own" and m == 2:                  # four low limbs by four products, four high ones times x^4 (2 low + high)
                c = max(map(max, ca))
                u = self.perm2(g, a[0], a[1], [0, 4, 1, 5])
                u2, k = g.twice(u), self.on(0, 1)
                if self.right == "load" and self.slots == 1:
                    f = {j: g.bcast(u2, j) for j in (1, 3)}
                else:
                    f = {j: self.perm(g, u2, [j] * 4) for j in (1, 3)}
                f[2] = self.perm(g, u2, [2, 3, None, None])
                put(0, u, u, c, c)
                for j, v in ((1, a[0]), (2, u), (3, a[0])):
                    lo[j].append(("lo", v, f[j], (c, 2 * c), "factor", k)), hi[j + 1].append(("hi", v, f[j], (c, 2 * c), "factor", k))
                bs = self.limbs(g, a, ca, range(4, 8))
                for r in range(m):
                    w = g.add(a4[r], low[r], self.on(2, 3), a4[r])
                    for j in range(4):
                        put(r + j, w, bs[j + 4][0], [x + c for x in c4[r]], bs[j + 4][1])
                continue
            bs = self.limbs(g, b, cb, range(8))
            for left, cl, off in ((a, ca, 0), (a4, c4, 4)):
                for r in range(m):
                    for j in range(4):
                        put(r + j, left[r], bs[j + off][0], cl[r], bs[j + off][1])
        plus = [[w[r] for s, w in start if s > 0 and not g.is_zero(w[r])] for r in range(2 * m)]
        minus = [[("-", w[r]) for s, w in start if s < 0 and not g.is_zero(w[r])] for r in range(2 * m)]
        top = max(c for c in range(m + 4) if hi[c])
        V, R = {}, {}
        for c in range(top, m - 1, -1):             # constants: on the highest sums for h, and on the lowest that have no start
            spare = c < 2 * m and plus[c - m]
            if c == top:
                hi[c].insert(0, self.K(g, tag, ("hi", c)))
            first = [self.K(g, tag, ("lo", c))] * bool(spare or (m == 2 and c == top - 1))
            if c + m in V and c >= (3 if m == 1 else 2):                    # the sum a register above, one lane on, joins this one
                R[c + m] = self.rot(g, V[c + m], 1)
                if self.start > (m == 1) and not first:
                    V[c] = self.merged(g, tag, lo[c], hi[c], c, [R[c + m]])
                else:
                    V[c] = g.add(self.merged(g, tag, lo[c], hi[c], c, first), R[c + m])
            else:
                V[c] = self.merged(g, tag, lo[c], hi[c], c, first)
        base = lambda r, first=(): self.merged(g, tag, lo[r] + minus[r], hi[r], r, list(first) + plus[r] or [self.K(g, tag, ("lo", r))])
        if m == 1:
            if top == 4:
                h = self.perm2(g, V[3], R[4], [5, 6, 7, 8, None, None, None, None], self.on(0, 1, 2, 3))
            else:
                h = self.perm2(g, V[3], self.K(g, tag, "h3", [0]), [5, 6, 7, 8, 9, 10, 11, 12])
            r1, r2, r3 = (self.rot(g, V[j], j) for j in (1, 2, 3))
            h = g.add(h, r2, self.on(0, 1), h)
            h = g.add(h, r1, self.on(0), h)
            if self.start and not plus[0]:
                c = [g.add(g.add(base(0, [r1]), r2), r3)]
            else:
                c = [g.add(g.add(g.add(base(0), r2), r1), r3)]
            h = [h]
        else:
            c, h = [], []
            for r in (0, 1):
                h.append(self.perm2(g, V[r + 2], R[r + 4], [3, 4, None, None], self.on(0, 1)))
                t = self.rot(g, V[r + 2], 1)
                c.append(base(r, [t]) if self.start > 1 and not plus[r] else g.add(base(r), t))
        return c + [g.total([h[r]] + plus[m + r] + minus[m + r]) for r in range(m)]

    def carry(self, g, w, tag):
        m, n, z = self.m, self.n, 2 // self.m
        c, h = [x or g.zero() for x in w[:m]], [x or g.zero() for x in w[m:]]
        top = self.top_of(g, c[-1], n - 1)
        h[-1] = or_and(g, h[-1], c[-1], self.each(lambda i: (M64 - X + 1) * (i == n - 1)),
                       [t if self.where[l][1] == n - 1 else x for l, (x, t) in enumerate(zip(h[-1].r, top))])
        u = []
        for r in range(m):
            kept = [i for i in range(n) if not z <= i < 4 // m + z and self.limb(r, i) != 1]
            k = self.K(g, tag, ("u", r), [i for i in kept if self.limb(r, i) != 7])
            if r == m - 1:
                k7 = g.unknown([(tag, "u7", l) if self.where[l][1] == n - 1 else None for l in range(self.lanes)], X, 0, 2**63)
                k = g.join_constants(k, k7)
            u.append(self.perm2(g, h[r], k, [n + i if i in kept else n - 1 if self.limb(r, i) == 1 else i - z for i in range(n)]))
        return self.close(g, tag, [g.add(a, b) for a, b in zip(c, u)], [g.sub(a, b) for a, b in zip(u, h)])


class Ifma384Pairs(Across):
    """Two lanes an element: register r holds limbs r and r + 4. No factor is folded ahead: the sum D_s, s < 12, has the columns s and s + 4, and all eight
    high columns are folded afterwards, h_6 and h_7 first, by the multiplier. A squaring takes 20 products of registers for 32.
    A wide vector: the columns modulo 8, then (h_r, h_(r+4)). serial: the shifted high sums start the low ones in the top columns.
    early: y (h_5 - h_7) x^7 goes in by the multiplier, so that the carry is one pass, as in rows (some operations more, a shorter path)."""

    def __init__(self, lanes=8, right="perm", inter=False, merge="mad", lift="shrd", square="own", serial=True, chain=99, bytes=False, early=False):
        self.place(lanes, 4, inter)
        self.bytes, self.early = bytes, early
        self.right, self.merge, self.lift, self.square, self.serial, self.chain = right, merge, lift, square, serial, chain
        high = lambda j: {5: X**7 - Y * X**5, 7: None}[j] if early and j in (5, 7) else (2**384 - 1) * X**j if j < 6 else -Y * X**j
        self.wpos = [[2**x for x in row] for row in self.pos] + [self.each(lambda i: high(r + 4 * i)) for r in range(4)]
        self.masks = 3 + (lift != "add") + (lift == "bytes")
        self.name = f"p384-ifma{64 * lanes}-pairs{'i' * self.interleaved}-{right}-{merge}-{lift}-{square}" + "-s" * serial + "-e" * early + "-b" * bytes + (f"-c{chain}" if chain < 99 else "")

    def limb(self, r, i): return r + 4 * i
    def most(self, role): return [[M52 // (2 if role == "s" and self.square == "own" else 1)] * self.lanes for _ in range(4)]

    def shifted(self, terms):
        load = sum(a * b / 16 for a, b, _ in terms)
        return sum(n * load >= 1 or self.merge != "mad" for n in (1, 2, 3, 4, 4) + (4,) * (not self.early) + (4, 3, 2) * (not self.serial))

    def both(self, g, v, i):
        """Lane i of each element in both its lanes"""
        if self.right == "load" and (self.slots == 1 or self.interleaved):
            return g.bcast(v, self.at[0][i], self.slots)
        return g.dup(v) if self.right == "load" and i == 0 else self.perm(g, v, [i, i])

    def product(self, g, terms, start, tag):
        lo, hi, one = [[] for _ in range(12)], [[] for _ in range(12)], self.on(1)
        for a, b, ca, cb in terms:
            own = a is b and self.square == "own"
            for j in range(8):
                v, cv = self.both(g, b[j % 4], j // 4), [cb[j % 4][self.at[self.where[l][0]][j // 4]] for l in range(self.lanes)]
                for r in range(j % 4 if own else 0, 4):
                    two = own and r > j % 4
                    t = (g.twice(a[r]) if two else a[r], v, ([x * (1 + two) for x in ca[r]], cv))
                    lo[r + j].append(("lo",) + t), hi[r + j + 1].append(("hi",) + t)
        K = lambda s: self.K(g, tag, s)
        x11 = g.total(hi[11], self.chain)
        D = {11: g.sll(x11, 4)}
        for s in (10, 9, 8):
            if self.serial:
                D[s] = g.total([g.sll(g.total([K(("hi", s))] + hi[s], self.chain), 4)] + lo[s], self.chain)
            else:
                D[s] = self.merged(g, tag, lo[s], hi[s], s, [K(("lo", s))])
        # x^14 and x^15 leave (1 + y) h_6 and (1 + y) h_7 in the columns 8 and 9
        c7, top = g.const(self.each(lambda i: (16 + 16 * Y) * i)), [x if x is ANY else x.hi for x in x11.r]
        top = [M52 if x is ANY else x for x in top]
        lo[5].append(("lo", x11, c7, (top, 16 + 16 * Y))), hi[6].append(("hi", x11, c7, (top, 16 + 16 * Y)))
        hi[5].insert(0, g.srl(self.wrap(g, D[10], (tag, "w6"), 1), self.each(lambda i: 20 if i else 64), "wide"))
        low20 = lambda acc, a: g.new("madlo", [x if x is ANY or not self.where[l][1] else x.plus(Rng(0, 2**52 - Y)) for l, x in enumerate(acc.r)], (acc, a, g.const(self.each(lambda i: Y * i))))
        y4 = low20(g.total([K(("lo", 4))] + lo[4], self.chain), D[10])
        if self.early:
            d7 = g.sub(D[9], D[11])
            hi[4].insert(0, g.srl(self.wrap(g, d7, (tag, "w7"), 1), self.each(lambda i: 20 if i else 64), "wide"))
        D[4] = self.merged(g, tag, [], hi[4], 4, [g.add(y4, D[10], one, y4)])
        for s in (5, 6, 7):
            D[s] = self.merged(g, tag, lo[s], hi[s], s, [K(("lo", s))])
        more = lambda r: [w[r] if s > 0 else ("-", w[r]) for s, w in start if not g.is_zero(w[r])]
        S = [self.rot(g, D[r + 4], 1) for r in range(4)]
        c = [g.add(self.merged(g, tag, lo[r] + more(r), hi[r], r, [low20(D[11], d7) if self.early and r == 3 else D[r + 8]]), S[r]) for r in range(4)]
        return c + [g.total([g.add(D[r + 8], S[r], self.on(0), D[r + 8])] + more(4 + r)) for r in range(4)]

    def carry(self, g, w, tag):
        c, h = [x or g.zero() for x in w[:4]], [x or g.zero() for x in w[4:]]
        name = "permb" if self.interleaved else "shufb"
        down = lambda i, j: [[(j, b) for b in range(2, 8)] + [None] * 2 if k == i else [None] * 8 for k in (0, 1)]

        def moved(v, i):                            # the ranges of v >> 16 from the other lane in lane i
            r = []
            for l in range(self.lanes):
                x = self.lane(v, l, 1 - i) if self.where[l][1] == i else Rng(0, 0)
                if x is not ANY and self.where[l][1] == i:
                    g.need(x, 0, M64, "wide")
                r.append(x if x is ANY else x.down(16))
            return r
        u, v = [None] * 4, [None] * 4

        def column(r):
            u[r] = h[r - 2] if r > 1 else self.perm(g, h[r + 2], [None, 0], self.on(1), self.K(g, tag, ("u", r), [0]))
            c[r] = self.wrap(g, g.add(c[r], u[r]), (tag, ("w", r)), 0)
            v[r] = g.add(self.srl(g, c[r], 32), g.sub(u[r], h[r]))
        if self.early:
            d = [None] * 4
            for r in range(4):
                u[r] = h[r - 2] if r > 1 else self.perm(g, h[r + 2], [None, 0], self.on(1), self.K(g, tag, ("u", r), [0]))
                c[r] = self.wrap(g, g.add(c[r], u[r]), (tag, ("w", r)), 0)
                d[r] = g.sub(u[r], h[r]) if r < 3 else None
            top = g.new("and", [t if self.where[l][1] else Rng(0, 0) for l, t in enumerate(self.top_of(g, c[3], 1))], (c[3], g.const(self.each(lambda i: (M64 - X + 1) * i))))
            k7 = g.unknown([(tag, "u7", l) if self.where[l][1] else None for l in range(self.lanes)], X, 0, 2**63)
            d[3] = g.sub(u[3], h[3], self.on(0), g.sub(k7, top))
            out = self.close(g, tag, c, d)
            r = [Rng(0, 0) if self.where[l][1] else x if x is ANY else x.down(48).times(1 + Y) for l in range(self.lanes) for x in [self.lane(c[3], l, 1)]]
            both = bytes_of(g, name, c[3], self.byte_idx(lambda i: [None] * 8 if i else [(1, 6), (1, 7), None, None] * 2), r)
            return out[:2] + [g.add(out[2], both)] + out[3:]
        column(3), column(1)
        q = bytes_of(g, name, v[3], self.byte_idx(down(0, 1).__getitem__), moved(v[3], 0))      # what leaves limb 7 joins h_0
        c[0], h[0] = g.add(c[0], q), g.add(h[0], q)
        column(0), column(2)
        up, idx, r = self.raise_of(g, tag, 0), self.byte_idx(down(1, 0).__getitem__), moved(v[3], 1)
        if g.is_zero(up) or self.lift == "add":
            first = bytes_of(g, name, v[3], idx, r)
            first = first if g.is_zero(up) else g.add(first, up)
        else:
            first = bytes_of(g, name, v[3], idx, [x if x is ANY else x.plus(t) for x, t in zip(r, up.r)], up)
        ups = [first] + [self.next(g, tag, j + 1, v[j]) for j in range(3)]
        return [g.add(g.bytes2(a, b, 4, 2), x) for a, b, x in zip(c, v, ups)]
