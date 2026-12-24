"""P-521 by 52-bit multiply-adds, one element a lane, 11 or 12 limbs in ring order: limb f stands at a bit with weight t^f, t^n = 2."""
from engine import Engine, P521
from ssa import ANY, M52


def ring(n):
    pos = [next((521 * i + f) // n for i in range(n) if (521 * i + f) % n == 0) for f in range(n)]
    order = sorted(range(n), key=pos.__getitem__)
    above = {f: order[(i + 1) % n] for i, f in enumerate(order)}
    return pos, [(pos[above[f]] - pos[f]) % 521 for f in range(n)], [above[f] for f in range(n)]


def circuit(g, regs, wanted):
    """Registers for sums of registers with small factors, {i: factor}, by few additions."""
    key = lambda f: tuple(sorted(f.items()))
    have = {((i, 1),): r for i, r in enumerate(regs)}
    less = lambda f, h: {i: c - h.get(i, 0) for i, c in f.items() if c != h.get(i, 0)}
    within = lambda h, f: all(c <= f.get(i, 0) for i, c in h.items())
    todo = sorted({key(f) for f in wanted} - set(have), key=lambda k: sum(c for _, c in k))
    while todo:
        for k in todo:
            f = dict(k)
            pair = next(((h, key(less(f, dict(h)))) for h in have if within(dict(h), f) and key(less(f, dict(h))) in have), None)
            if pair:
                have[k] = g.twice(have[pair[0]]) if pair[0] == pair[1] else g.add(have[pair[0]], have[pair[1]])
                todo.remove(k)
                break
        else:                                       # a helper: the sum of two at hand that leaves most of the wanted one step away
            best = None
            inside = [h for h in have if any(within(dict(h), dict(k)) for k in todo)]
            for i, a in enumerate(inside):
                for b in inside[i:]:
                    s = dict(a)
                    for j, c in b:
                        s[j] = s.get(j, 0) + c
                    ks = key(s)
                    if ks not in have:
                        fit = [k for k in todo if within(s, dict(k))]
                        if fit:
                            score = (sum(key(less(dict(k), s)) in have or key(less(dict(k), s)) == ks for k in fit), sum(s.values()), len(fit))
                            if best is None or score > best[0]:
                                best = score, ks, a, b
            _, ks, a, b = best
            have[ks] = g.twice(have[a]) if a == b else g.add(have[a], have[b])
    return lambda f: have[key(f)]


class Ifma521Lanes(Engine):
    """cuts: levels of the transposed Karatsuba split. merge: "shift" (shift and add), "start" (the shifted high sum starts the low one) or
    "mad" (by the multiplier, where the high sum is below 2^w). lift: raises by "or" or "shrd". chain: most multiply-adds in a row.
    ksq: squarings with one level of Karatsuba, 56 limb products for 66 (63 for 78): with a = a_0 + t A + t^6 B, a^2 = a_0 (2a - a_0) + t^7 (A + B)^2 + (1 - t^5) (t^2 A^2 - t^7 B^2)."""
    p, passes = P521, True

    def __init__(self, lanes, n=11, cuts=0, merge="start", lift="or", chain=99, vertical=False, ksq=False):
        self.lanes = self.slots = lanes
        if vertical:
            self.slots, self.copies = 1, lanes
        self.n, self.cuts, self.merge, self.lift, self.chain = n, cuts, merge, lift, chain
        self.ksq = ksq
        self.bit, self.w, self.above = ring(n)
        self.below = [self.above.index(f) for f in range(n)]
        self.pos, self.width = [[x] * lanes for x in self.bit], [[x] * lanes for x in self.w]
        self.wpos = [[2**x] * lanes for x in self.bit]
        self.slack, self.room = 2.0**-32, 2**(55 - min(self.w))
        self.name = f"p521-ifma{64 * lanes}-{'vertical' if vertical else 'lanes'}{n}-cut{cuts}-{merge}-{lift}" + (f"-c{chain}" if chain < 99 else "") + "-ksq" * ksq

    def window(self, j): return {j: 1} if j >= 0 else {j + self.n: 2}

    def matrix(self, offsets, j):
        f = {}
        for o in offsets:
            for i, c in self.window(j + o).items():
                f[i] = f.get(i, 0) + c
        return f

    def leaves(self, offsets, vec, rows, depth):
        """The blocks that are multiplied out: (offsets, vector of forms, rows)."""
        if depth == 0:
            return [(offsets, vec, rows)]
        h = (max(len(vec), rows) + 1) // 2
        d = [sub(vec[i], vec[h + i]) if h + i < len(vec) else vec[i] for i in range(h)]
        return (self.leaves(offsets, d, h, depth - 1) + self.leaves(offsets + [o - h for o in offsets], vec[h:], h, depth - 1) +
                self.leaves(offsets + [o + h for o in offsets], vec[:h], rows - h, depth - 1))

    def carry_room(self, r, l): return (0, 2**(64 - self.w[r])) if self.lift == "shrd" else (-2**(62 - max(self.w)), 2**(62 - max(self.w)))

    def stair_height(self): return (0, 1, 4 if self.n == 11 else 3)[self.cuts]

    def most(self, role):
        if role == "b" or (role == "s" and self.ksq):
            return [[M52 >> 2 * (role == "s")] * self.lanes] * self.n
        top = 2 if role == "s" else max(sum(c * 2**(self.w[i] - min(self.w)) for i, c in self.matrix(o, j).items()) / 2**(max(self.w) - min(self.w))
                                         for o, v, r in self.leaves([0], [{i: 1} for i in range(self.n)], self.n, self.cuts) for j in range(1 - len(v), r))
        return [[int(M52 / top) >> max(self.w) - w if role == "a" and self.cuts else M52 // 2] * self.lanes for w in self.w]

    def stairs(self, role):
        if role != "b":
            return []
        return [v for _, vec, _ in self.leaves([0], [{i: 1} for i in range(self.n)], self.n, self.cuts) for v in vec if min(v.values()) < 0]

    def product(self, g, terms, start, tag):
        n, L = self.n, range(self.lanes)
        K = lambda *name: g.unknown([(tag, name, l) for l in L])
        lo, hi = [[] for _ in range(n)], [[] for _ in range(n)]
        cap = lambda caps, f: [sum(c * caps[i][l] for i, c in f.items() if c > 0) for l in L]
        cut, parts = [], [([[] for _ in range(n)], [[] for _ in range(n)]) for _ in "AB"]

        def square(a, ca, at, lo, hi, rows=99):
            """t^at times the square of the limbs a, or of its terms those with one of the first rows limbs"""
            for f in range(min(rows, len(a))):
                for k in range(f, len(a)):
                    wrap = f + k + at >= n
                    x, y = (f != k) + wrap > 0, (f != k) + wrap > 1
                    u, v = (f, k) if rows < 99 else (k, f)
                    t = (g.twice(a[u]) if x else a[u], g.twice(a[v]) if y else a[v], (cap(ca, {u: 1 + x}), cap(ca, {v: 1 + y})))
                    lo[(f + k + at) % n].append(("lo",) + t), hi[(f + k + at) % n].append(("hi",) + t)
        for a, b, ca, cb in terms:
            if a is b and self.ksq:
                o, h = n % 2, n // 2
                square(a, ca, 0, lo, hi, o)
                square([g.add(a[o + i], a[o + h + i]) for i in range(h)], [cap(ca, {o + i: 1, o + h + i: 1}) for i in range(h)], 2 * o + h, lo, hi)
                square(a[o:o + h], ca[o:o + h], 2 * o, *parts[0]), square(a[o + h:], ca[o + h:], 2 * o + h, *parts[1])
            elif a is b:
                square(a, ca, 0, lo, hi)
            elif not self.cuts:
                for r in range(n):
                    for k in range(n):
                        (i, c), = self.window(r - k).items()
                        t = (g.twice(a[i]) if c == 2 else a[i], b[k], (cap(ca, {i: c}), cb[k]))
                        lo[r].append(("lo",) + t), hi[r].append(("hi",) + t)
            else:
                unit = [{i: 1} for i in range(n)]
                blocks = self.leaves([0], unit, n, self.cuts)
                cut.append((circuit(g, a, [self.matrix(o, j) for o, v, r in blocks for j in range(1 - len(v), r)]), b, ca, cb))
        more = [[w[f] if s > 0 else ("-", w[f]) for s, w in start if not g.is_zero(w[f])] for f in range(n)]
        free = lambda ts: all(isinstance(t, tuple) for t in ts)             # a sum that has no start yet
        if any(parts[0][0]):
            def merged(lo, hi, f):
                h = hi[self.below[f]] and [g.sll(g.total(hi[self.below[f]], self.chain), 52 - self.w[self.below[f]])]
                return None if not h + lo[f] else g.total(h + lo[f], self.chain) if self.merge != "shift" else g.total(h + [g.total(lo[f], self.chain)] * bool(lo[f]))
            A, B, h = *([merged(*x, f) for f in range(n)] for x in parts), n // 2
            q = [(1, x) if y is None else (-1, y) if x is None else (1, g.sub(x, y)) for x, y in zip(A, B)]
            for f in range(n):
                (s, x), (r, y) = q[f], q[(f - h) % n]
                y = g.twice(y) if f < h else y
                more[f] = ([g.sub(x, y)] if s > 0 < r else [g.add(x, y)] if s > 0 else [g.sub(y, x)] if r < 0 else [("-", g.add(x, y))]) + more[f]
        if cut:
            memo = {}

            def vector(t, f):                       # differences are taken in the order of the cuts
                k = (t, tuple(sorted(f.items())))
                if k not in memo:
                    if len(f) == 1:
                        memo[k] = cut[t][1][next(iter(f))]
                    else:
                        x, y = f.parts
                        memo[k] = g.sub(vector(t, x), vector(t, y))
                return memo[k]

            def block(offsets, vec, rows, depth, acc):
                """acc: for each row lists of terms (low, high) that the row starts from."""
                if depth == 0:
                    out = []
                    for i in range(rows):
                        ts = [(m(self.matrix(offsets, i - j)), vector(t, v), (cap(ca, self.matrix(offsets, i - j)), cap(cb, v)))
                              for t, (m, _, ca, cb) in enumerate(cut) for j, v in enumerate(vec)]
                        out.append(tuple(s + [(h,) + t for t in ts] for h, s in zip(("lo", "hi"), acc[i])))
                    return out
                h = (max(len(vec), rows) + 1) // 2
                d = [sub(vec[i], vec[h + i]) if h + i < len(vec) else vec[i] for i in range(h)]
                s = [(g.total(x, self.chain), g.total([K("s", tuple(offsets), i)] * free(y) + y, self.chain))
                     for i, (x, y) in enumerate(block(offsets, d, h, depth - 1, [([], [])] * h))]
                top = block(offsets + [o - h for o in offsets], vec[h:], h, depth - 1, [tuple([s[i][k]] + acc[i][k] for k in (0, 1)) for i in range(h)])
                low = block(offsets + [o + h for o in offsets], vec[:h], rows - h, depth - 1,
                            [tuple(acc[h + i][k] + [("-", s[i][k])] for k in (0, 1)) for i in range(rows - h)])
                return top + low
            rows = self.two_cuts(g, cut, vector, cap, K) if self.cuts == 2 and n == 11 else block([0], [Form({i: 1}) for i in range(n)], n, self.cuts, [([], [])] * n)
            for r in range(n):
                lo[r], hi[r] = rows[r][0] + lo[r], rows[r][1] + hi[r]
        out = []
        for f in range(n):
            r = self.below[f]
            h = g.total([K("hi", r)] * (free(hi[r]) and self.merge != "mad") + hi[r], self.chain)
            if self.merge == "mad":
                low = g.total((more[f] or [K("lo", f)]) + lo[f], self.chain)
                small = g.choose((tag, "mad", f), lambda: all(x is ANY or (not x.k and x.lo >= 0 and x.hi < 2**self.w[r]) for x in h.r))
                out.append(g.scaled(low, h, 2**(52 - self.w[r])) if small else g.add(low, g.sll(h, 52 - self.w[r])))
            elif self.merge == "start" and free(lo[f] + more[f]):
                out.append(g.total([g.sll(h, 52 - self.w[r])] + lo[f] + more[f], self.chain))
            else:
                out.append(g.add(g.total(lo[f] + more[f], self.chain), g.sll(h, 52 - self.w[r])))
        return out

    def two_cuts(self, g, cut, vector, cap, K):
        """Nine blocks whose sums lie on top of one another: rows 0-2 = f + g + o + q, 3-5 = z + y - g - o, 6-8 = e + h - f - g, 9-10 = d + g - e - z."""
        u = [Form({i: 1}) for i in range(11)]
        d6 = lambda i: sub(u[i], u[i + 6]) if i < 5 else u[i]
        vec = dict(f=[d6(3), d6(4), d6(5)], z=[d6(0), d6(1), d6(2)], g=[sub(d6(i), d6(i + 3)) for i in range(3)], e=[sub(u[i], u[i + 3]) for i in range(3)],
                   o=[sub(u[6], u[9]), sub(u[7], u[10]), u[8]], h=u[3:6], y=u[6:9], q=u[9:11], d=u[0:3])
        off = dict(f=[0, -3], z=[0, 3], g=[0], e=[0, 6], o=[0, -6], h=[0, 6, -3, 3], y=[0, -6, 3, -3], q=[0, -6, -3, -9], d=[0, 6, 3, 9])

        def terms(k, i, h): return [(h, m(self.matrix(off[k], i - j)), vector(t, v), (cap(ca, self.matrix(off[k], i - j)), cap(cb, v)))
                                    for t, (m, _, ca, cb) in enumerate(cut) for j, v in enumerate(vec[k])]
        H = ("lo", "hi")
        on = lambda k, base: [[g.total(base(i, h) + terms(k, i, H[h]), self.chain) for h in (0, 1)] for i in range(3)]
        f = on("f", lambda i, h: [K("f", i, h)])
        z, gg = on("z", lambda i, h: [f[i][h]]), on("g", lambda i, h: [f[i][h]])
        e, o = on("e", lambda i, h: [K("e", i, h)]), on("o", lambda i, h: [gg[i][h]])
        eg = [[g.sub(e[i][h], gg[i][h]) for h in (0, 1)] for i in range(3)]
        rows = [tuple([o[i][h]] + terms("q", i, H[h]) for h in (0, 1)) for i in range(3)]
        rows += [tuple([g.sub(z[i][h], o[i][h])] + terms("y", i, H[h]) for h in (0, 1)) for i in range(3)]
        rows += [tuple([eg[i][h]] + terms("h", i, H[h]) for h in (0, 1)) for i in range(3)]
        rows += [tuple(terms("d", i, H[h]) + [("-", g.add(z[i][h], eg[i][h]))] for h in (0, 1)) for i in range(2)]
        return rows

    def carry(self, g, w, tag):
        L, out = range(self.lanes), []
        for f in range(self.n):
            r = self.below[f]
            if self.lift == "shrd":
                top = g.unknown([(tag, ("r", f), l) for l in L], 1, 0, 2**(self.w[r] - 12) - 1, True)
                up = g.srl(w[r], self.w[r], "wide") if g.is_zero(top) else g.shrd(w[r], top, self.w[r], "wide")
                out.append(g.add(g.low(w[f], self.w[f]), up))
            else:
                top = g.unknown([(tag, ("r", f), l) for l in L], 2**self.w[f], 0, min(2**52 - 2**self.w[f], 31 * 2**self.w[f]), True)
                out.append(g.add(g.low(w[f], self.w[f], None if g.is_zero(top) else top), g.sra(w[r], self.w[r], "wide")))
        return out

    def nothing(self, g, tag, slots):
        """A narrow constant that stands for 0, with limbs of some units to be chosen."""
        return [g.linear([{(tag, f, l): 2**self.w[f], (tag, self.below[f], l): -1} if l in slots else {} for l in range(self.lanes)], (0, min(63, 2**(52 - min(self.w)))))
                for f in range(self.n)]


class Form(dict):
    parts = None


def sub(a, b):
    f = Form(a)
    for i, c in b.items():
        f[i] = f.get(i, 0) - c
    f.parts = a, b
    return f
