"""P-521 by 52-bit multiply-adds with an element across lanes: windows on a tape.

Limbs are numbered by their exponent f in the ring t^n = 2 (uniform: twelve limbs of 44 bits, t^12 = 2^7). A register holds W limbs of each of
its elements, with exponents falling by step from word to word. The window X(x) has the exponents x, x - step, ..; below 0 it goes on with
the top limbs times t^n. A product is, for each limb j of b and each register of the result (first exponent y), X(y - j) times that limb in all
words. The high halves are summed at the place of the next limb where windows reach it, and need no move then. A square is a sum of products
of two windows: word l of X(x) X(y) belongs to the exponent x + y - 2 l, and permutations bring the sums home (plans: squares()).

Options. words: limbs of an element in a register, which holds lanes / words elements. inlane: the words of an element are neighbours (two words: all moves stay
in 128 bits), else the elements are. spread: limbs of b by "load" or "perm". twice: what takes the factor of windows that have wrapped
whole: "a", "b" or the "sum". merge: "shift" (and add), "start" (the high sum starts the low one) or "mad" (by the multiplier, where the factors are small enough). cut: one transposed Karatsuba cut
between registers (2), or the three-way split (3). lift: raises by "or" or "shrd". chain: most multiply-adds in a row."""
import itertools
import random
from engine import Engine, P521
from ifma521 import ring
from ssa import ANY, M52


class Tape521(Engine):
    p, passes = P521, True

    def __init__(self, lanes, words=4, n=11, step=1, uniform=False, inlane=None, spread="load", twice="b", merge="shift", cut=0, lift="or", chain=99, windows=True):
        self.lanes, self.W, self.n, self.step, self.slots = lanes, words, n, step, lanes // words
        self.inlane = words == 2 if inlane is None else inlane
        self.interleaved = not self.inlane
        self.spread_by, self.twice, self.merge, self.cut, self.lift, self.chain = spread, twice, merge, cut, lift, chain
        if uniform:
            self.bit, self.w, self.above, self.rho = [44 * f for f in range(12)], [44] * 12, [(f + 1) % 12 for f in range(12)], 7
        else:
            (self.bit, self.w, self.above), self.rho = ring(n), 1
        self.uniform, self.by_windows = uniform, windows and step == 1 and not uniform
        self.below = [self.above.index(f) for f in range(n)]
        W = words
        self.base = [n - 1 - W * v for v in range(-(-n // W))] if step == 1 else [n - step + c for c in range(step)]
        self.exp = [[y - step * l if y - step * l >= 0 else None for l in range(W)] for y in self.base]
        self.home = {f: (v, l) for v, row in enumerate(self.exp) for l, f in enumerate(row) if f is not None}
        by_lane = lambda table: [[None if row[self.word(i)] is None else table[row[self.word(i)]] for i in range(lanes)] for row in self.exp]
        self.pos, self.width = by_lane(self.bit), by_lane(self.w)
        self.wpos = by_lane([2**x for x in self.bit])
        z = [[self.below[f] for f in row if f is not None] for row in self.exp]
        self.in_place = all(r == [r[0] - step * l for l in range(len(r))] for r in z) and not cut and not uniform and twice != "sum"
        self.slack, self.room = 2.0**(-20 if uniform else -28), 2**(55 - min(self.w) + 7 * uniform)
        self.loads = self.inlane and self.slots > 1
        self.bcast_class = "loadw"
        self.name = (f"p521-ifma{64 * lanes}-tape{n}{'u' * uniform}-w{W}s{step}{'i' * self.inlane}-{spread}-2{twice}-{merge}-cut{cut}-{lift}" +
                     (f"-c{chain}" if chain < 99 else "") + "-nw" * (not windows))

    def word(self, lane): return lane % self.W if self.inlane else lane // self.slots
    def lane(self, word, slot): return slot * self.W + word if self.inlane else word * self.slots + slot
    def by_word(self, xs): return [xs[self.word(i)] for i in range(self.lanes)]

    def bcast(self, g, v, s):
        return g.bcast(v, s * self.W, self.W) if self.inlane else g.perm(v, self.move([s] * self.slots))

    def most(self, role):
        top = M52 >> self.rho if role != "b" or (self.twice == "b" and self.step == 1 and not self.cut) else M52
        if role == "s" and self.cut and not self.by_windows:
            role = "a"
        if role == "a" and self.cut:
            top = M52 // (2 * self.cut)
        return [[0 if w is None else top >> (max(self.w) - w if role == "a" and self.cut else 0) for w in row] for row in self.width]

    def stair_height(self): return {0: 0, 2: 1, 3: 2}[self.cut]

    # ---- moves
    def gather(self, g, want):
        """A register whose word l is word want[l][1] of the register want[l][0] (None: anything)."""
        src = list({id(x[0]): x[0] for x in want if x}.values())
        at = lambda a, k=0: [None if want[self.word(i)] is None or want[self.word(i)][0] is not a else self.lane(want[self.word(i)][1], self.slot(i)) + k for i in range(self.lanes)]
        if len(src) == 1:
            return g.perm(src[0], at(src[0]))
        if len(src) == 2:
            return g.perm2(src[0], src[1], [x if x is not None else y for x, y in zip(at(src[0]), at(src[1], self.lanes))])
        first = self.gather(g, [x if x and x[0] is not src[-1] else None for x in want])
        return self.gather(g, [x and (x if x[0] is src[-1] else (first, l)) for l, x in enumerate(want)])

    def up(self, g, regs):
        """Each word to the place of the next limb."""
        return [self.gather(g, [None if f is None else (regs[self.home[self.below[f]][0]], self.home[self.below[f]][1]) for f in row]) for row in self.exp]

    def wrap(self, g, a): return g.twice(a) if self.rho == 1 else g.sll(a, self.rho)

    def window(self, g, a, x):
        n, W, d = self.n, self.W, self.step
        key = ("window", a[0].id, x)
        if key not in g.memo:
            if x < 0:
                r = self.wrap(g, self.window(g, a, x + n))
            elif x - d * (W - 1) >= 0:
                r = self.gather(g, [(a[self.home[x - d * l][0]], self.home[x - d * l][1]) for l in range(W)])
            else:
                x0 = d * (W - 1) + x % d
                low, top = self.window(g, a, x0), self.wrap(g, self.window(g, a, n - d + x % d))
                r = self.gather(g, [(low, (x0 - x) // d + l) if x - d * l >= 0 else (top, l - x // d - 1) for l in range(W)])
            g.memo[key] = r
        return g.memo[key]

    def window_cap(self, caps, x):
        out = []
        for i in range(self.lanes):
            e = x - self.step * self.word(i)
            v, l = self.home[e % self.n]
            out.append(caps[v][self.lane(l, self.slot(i))] << self.rho * -(e // self.n))
        return out

    def limb(self, g, b, j, doubled=False):
        """Limb j of each element in all its words."""
        v, l = self.home[j]
        if self.spread_by == "load" and not self.inlane:
            return g.bcast(self.wrap(g, b[v]) if doubled else b[v], self.lane(l, 0), self.slots)
        if doubled:
            return self.wrap(g, self.limb(g, b, j))
        if self.spread_by == "load" and self.W == 2:
            return g.dup(b[v] if l == 0 else self.gather(g, [(b[v], 1), (b[v], 0)]))
        return self.gather(g, [(b[v], l)] * self.W)

    def limb_cap(self, caps, j): return [caps[self.home[j][0]][self.lane(self.home[j][1], self.slot(i))] for i in range(self.lanes)]

    def blank(self, g, r, v):
        """Words without a limb hold anything."""
        return g.narrow_to(r, [ANY if p is None else x for p, x in zip(self.pos[v], r.r)])

    # ---- products
    def sums(self, g, half, y, terms, first):
        """first + the low or high halves of the columns y, y - step, .."""
        now, early = [], []
        for a, b, ca, cb in terms:
            for j in range(self.n):
                x = y - j
                if x >= 0 or self.twice == "a" or self.step > 1:
                    now.append((half, self.window(g, a, x), self.limb(g, b, j), (self.window_cap(ca, x), self.limb_cap(cb, j))))
                elif self.twice == "b":
                    now.append((half, self.window(g, a, x + self.n), self.limb(g, b, j, True), (self.window_cap(ca, x + self.n), [c << self.rho for c in self.limb_cap(cb, j)])))
                else:
                    early.append((half, self.window(g, a, x + self.n), self.limb(g, b, j), (self.window_cap(ca, x + self.n), self.limb_cap(cb, j))))
        if early:
            first = [self.wrap(g, g.total([t for t in first if half == "hi"] + early, self.chain))] + [t for t in first if half == "lo"]
        return first + now

    def product(self, g, terms, start, tag):
        m = range(self.nreg)
        K = lambda name, v: g.unknown([None if p is None else (tag, name, i) for i, p in enumerate(self.pos[v])])
        more = [[w[v] if s > 0 else ("-", w[v]) for s, w in start if not g.is_zero(w[v])] for v in m]
        squares = [t for t in terms if t[0] is t[1] and self.by_windows]
        rest = [t for t in terms if not (t[0] is t[1] and self.by_windows)]
        if squares:
            sq = self.square(g, squares, tag if not rest else None)
            more = [[sq[v]] + more[v] for v in m]
            if not rest:
                return [self.blank(g, g.total(more[v]), v) for v in m]
        shift = lambda f: 52 - self.w[f] + (self.rho if self.uniform and f == self.n - 1 else 0)
        if self.cut:
            lo, hi = self.cut_sums(g, rest, K)
            lo = [lo[v] + more[v] for v in m]
        else:
            high = lambda first: [self.sums(g, "hi", self.below[self.base[v]] if self.in_place else self.base[v], rest, first(v)) for v in m]
            if self.merge == "mad" and not any(more):
                hi = [self.blank(g, g.total(h, self.chain), v) for v, h in enumerate(high(lambda v: []))]
                hi = hi if self.in_place else self.up(g, hi)
                by = [self.counts([f if f is None else shift(self.below[f]) for f in row]) for row in self.exp]
                if g.choose((tag, "mad"), lambda: all(self.fits(x, c) for x, c in zip(hi, by))):
                    return [self.blank(g, g.scaled(g.total(self.sums(g, "lo", self.base[v], rest, [K(("lo", v), v)]), self.chain), hi[v], [2**c for c in by[v]]), v) for v in m]
            lo = [self.sums(g, "lo", self.base[v], rest, more[v]) for v in m]
            hi = high(lambda v: [K(("hi", v), v)])
        hi = [self.blank(g, g.total(h, self.chain), v) for v, h in enumerate(hi)]
        if self.in_place:
            hi = [g.sll(hi[v], self.counts([f if f is None else shift(self.below[f]) for f in self.exp[v]])) for v in m]
        else:
            hi = self.up(g, [g.sll(hi[v], self.counts([f if f is None else shift(f) for f in self.exp[v]])) for v in m])
        free = lambda ts: all(isinstance(t, tuple) for t in ts)
        return [self.blank(g, g.total([hi[v]] + lo[v], self.chain) if self.merge == "start" and free(lo[v]) else g.add(g.total(lo[v], self.chain), hi[v]), v) for v in m]

    def cut_sums(self, g, terms, K):
        """Limb j = W i + e of b meets the window H(v + i) for register v: for each e a Hankel matrix of windows, cut as in ifma521.py."""
        n, W, m, H = self.n, self.W, self.nreg, ("lo", "hi")
        plus = lambda *cs: [sum(c) for c in zip(*cs)]

        def less(b, j, k):
            """limb j less limb j + k, in all words"""
            if j + k >= n:
                return self.limb(g, b, j)
            d = g.memo.setdefault(("less", b[0].id, k), [g.sub(b[v], b[v - k // W]) if v >= k // W else None for v in range(m)])
            return self.limb(g, d, j)
        if self.cut == 2:
            h = (m + 1) // 2

            def both(a, x): return self.wrap(g, both(a, x + n)) if x < 0 else g.add(self.window(g, a, x), self.window(g, a, x - W * h))
            cap = lambda c, x: plus(self.window_cap(c, x), self.window_cap(c, x - W * h))
            run = lambda half, y, js, win, wc, limb: [(half, win(a, y - j), limb(b, j), (wc(ca, y - j), self.limb_cap(cb, j))) for a, b, ca, cb in terms for j in js]
            plain, one = lambda b, j: self.limb(g, b, j), lambda a, x: self.window(g, a, x)
            out = []
            for half in H:
                top = [run(half, self.base[v], range(W * h), both, cap, plain) for v in range(h)]
                s = [g.total([K(("s", v), v)] * (half == "hi") + run(half, self.base[v] - W * h, range(W * h), one, self.window_cap, lambda b, j: less(b, j, W * h)), self.chain) for v in range(h)]
                out.append([[K(("hi", v), v)] * (half == "hi") + top[v] + [("-", s[v])] for v in range(h)] +
                           [[s[v - h]] + run(half, self.base[v] + W * h, range(W * h, n), both, cap, plain) for v in range(h, m)])
            return out
        assert m == 3

        def one(a, x):                              # windows that have wrapped are cut from the doubled registers
            if x >= 0 or x + n in self.base[:2] or x + n < self.base[1]:
                return self.window(g, a, x)
            return g.memo.setdefault(("low", a[0].id, x), None) or g.memo.__setitem__(("low", a[0].id, x), self.gather(
                g, [(self.wrap(g, a[self.home[x + n - l][0]]), self.home[x + n - l][1]) for l in range(W)])) or g.memo["low", a[0].id, x]

        def three(a, x):
            if ("three", a[0].id) not in g.memo:
                w = [one(a, n - 1 - W * k) for k in range(5)]
                u = g.add(w[1], w[2])
                g.memo["three", a[0].id] = [g.add(u, w[0]), g.add(u, w[3]), g.add(g.add(w[2], w[3]), w[4])]
            t = g.memo["three", a[0].id]
            return t[2] if x == self.base[2] else self.window(g, t, x)
        cap = lambda c, x: plus(*(self.window_cap(c, x - W * k) for k in range(3)))
        out = []
        for half in H:
            cross = lambda k, i, d: [(half, one(a, n - 1 - e - W * k), less(b, W * i + e, W * d), (self.window_cap(ca, n - 1 - e - W * k), self.limb_cap(cb, W * i + e)))
                                     for a, b, ca, cb in terms for e in range(W)]
            own = lambda v: [(half, three(a, self.base[v] - e), self.limb(g, b, W * v + e), (cap(ca, self.base[v] - e), self.limb_cap(cb, W * v + e)))
                             for a, b, ca, cb in terms for e in range(W) if W * v + e < n]
            B = g.total([K(("B", half), 0)] + cross(2, 0, 2), self.chain)
            AB, BC = g.total([B] + cross(1, 0, 1), self.chain), g.total([B] + cross(3, 1, 1), self.chain)
            out.append([[K(("Q", half), 0)] + own(0) + [("-", AB)], [g.sub(AB, BC)] + own(1), [BC] + own(2)])
        return out

    @staticmethod
    def fits(x, by): return all(q is ANY or (not q.k and 0 <= q.lo and q.hi << c <= M52) for q, c in zip(x.r, by))

    def counts(self, xs):
        """Counts by lane; a word without a limb takes its neighbour's, so that equal counts stay an immediate."""
        some = next(x for x in xs if x is not None)
        return self.by_word([some if x is None else x for x in xs])

    def carry(self, g, w, tag):
        m = range(self.nreg)
        w = [x or g.zero() for x in w]
        width = [self.counts([f if f is None else self.w[f] for f in row]) for row in self.exp]
        low, over = [], []
        for v in m:
            names = [None if p is None else (tag, ("r", v), i) for i, p in enumerate(self.pos[v])]
            if self.lift == "shrd":
                top = g.unknown(names, 1, 0, [2**(min(2 * x + 5, x + 52) - 64) - 1 for x in width[v]], True)
                over.append(g.srl(w[v], width[v], "wide") if g.is_zero(top) else g.shrd(w[v], top, width[v], "wide"))
                low.append(g.low(w[v], width[v]))
            else:
                top = g.unknown(names, [2**x for x in width[v]], 0, [min(2**52 - 2**x, 31 * 2**x) for x in width[v]], True)
                over.append((g.srl if self.uniform else g.sra)(w[v], width[v], "wide"))
                low.append(g.low(w[v], width[v], None if g.is_zero(top) else top))
        if self.uniform:                            # what leaves the top limb counts 2^7 in the lowest
            v, l = self.home[self.n - 1]
            over[v] = g.sll(over[v], self.by_word([self.rho * (k == l) for k in range(self.W)]))
        return [self.blank(g, g.add(x, y), v) for v, (x, y) in enumerate(zip(low, self.up(g, over)))]

    def carry_room(self, r, l):
        top = 2**(64 - self.width[r][l] + (self.rho if self.uniform and self.pos[r][l] == 0 else 0))
        return (0, top) if self.lift == "shrd" or self.uniform else (-2**(62 - max(self.w)), 2**(62 - max(self.w)))

    def nothing(self, g, tag, lanes):
        def form(v, i):
            f = self.exp[v][self.word(i)]
            if f is None or i not in lanes:
                return {}
            at = lambda e: (tag, e, self.lane(0, self.slot(i)))
            return {at(f): 2**self.w[f], at(self.below[f]): -(2**self.rho if self.uniform and f == 0 else 1)}
        return [g.linear([form(v, i) for i in range(self.lanes)], (0, min(63, 2**(52 - min(self.w))))) for v in range(self.nreg)]

    def square(self, g, terms, tag, small=False):
        """The columns of a sum of squares, in place; tag: where free constants are wanted."""
        n, W, (accs, pick, chained) = self.n, self.W, squares(self.n, self.W, tuple(self.below))
        if self.merge == "mad" and tag and not small:
            out = self.square(g, terms, tag, True)
            if out:
                return out
        lo, hi, fix = [], [], {f: (accs[k][0] - 2 * l) // n for f, (k, l) in pick.items()}
        used = [[next((f for f, at in pick.items() if at == (k, l)), None) for l in range(W)] for k in range(len(accs))]
        for k, (tau, early, late) in enumerate(accs):
            run = lambda half, pairs: [(half, self.window(g, a, x), self.window(g, a, y), (self.window_cap(ca, x), self.window_cap(ca, y))) for a, _, ca, _ in terms for x, y in pairs]
            K = [g.unknown([None if f is None else (tag, ("sq", k), i) for i, f in enumerate(self.by_word(used[k]))])] if tag else []
            both = []
            for half, first in (("lo", K * small), ("hi", K * (not small))):
                if early:
                    first = [g.twice(g.total(first + run(half, early), self.chain))]
                x = g.total(first + run(half, late), self.chain)
                both.append(g.narrow_to(x, [ANY if f is None else r for f, r in zip(self.by_word(used[k]), x.r)]))
            x = both[0]
            if any(f is not None and fix[f] < 0 for f in used[k]):
                x = g.srl(x, self.counts([f if f is None else max(-fix[f], 0) for f in used[k]]))
            more = self.counts([f if f is None else max(fix[f], 0) for f in used[k]])
            lo.append(g.twice(x) if set(more) == {1} else g.sll(x, more)), hi.append(both[1])
        at = lambda regs, f: None if f is None else (regs[pick[f][0]], pick[f][1])
        high = lambda row: g.sll(self.gather(g, [f if f is None else at(hi, self.below[f]) for f in row]),
                                 self.counts([f if f is None else 52 - self.w[self.below[f]] + fix[self.below[f]] for f in row]))
        if small:
            rows = used if chained else self.exp
            by = [self.counts([f if f is None else 52 - self.w[self.below[f]] + fix[self.below[f]] for f in row]) for row in rows]
            hi = [self.gather(g, [f if f is None else at(hi, self.below[f]) for f in row]) for row in rows]
            if min(fix.values()) < 0 or not g.choose((tag, "mads"), lambda: all(self.fits(x, c) for x, c in zip(hi, by))):
                return None
            home = lambda regs: [self.gather(g, [at(regs, f) for f in row]) for row in self.exp]
            join = lambda regs: [g.scaled(x, h, [2**e for e in c]) for x, h, c in zip(regs, hi, by)]
            return home(join(lo)) if chained else join(home(lo))
        if chained:
            lo = [g.add(x, high(row)) for x, row in zip(lo, used)]
            return [self.gather(g, [at(lo, f) for f in row]) for row in self.exp]
        return [g.add(self.gather(g, [at(lo, f) for f in row]), high(row)) for row in self.exp]


PLANS = {}


def squares(n, W, below):
    """(sums, pick, chained). A sum is (tau, early, late): word l belongs to t^(tau - 2 l); the pairs of windows in early are added up and doubled
    before those in late. pick: the sum and word that hold each column. chained: the high halves join before the columns go home."""
    if (n, W) in PLANS:
        return PLANS[n, W]
    m, rnd = -(-n // W) if n % 2 else 2 * -(-n // 2 // W), random.Random(1)
    rows = [[y - l if y >= l else None for l in range(W)] for y in range(n - 1, -1, -W)]
    native = {row[0] for row in rows if None not in row}

    def options(tau):
        """For each term the pairs that give it whole (0) or half (1)."""
        out = []
        for d in range(tau % 2, n + 1, 2):
            x, y, need = (tau + d) // 2, (tau - d) // 2, int(0 < d < n)
            out.append([(need - i - j, (x - i * n, y - j * n)) for i in range(-2, 3) for j in range(-2, 3)
                        if need - i - j in (0, 1) and all(W - 1 - n <= e < n for e in (x - i * n, y - j * n))])
        return out if all(out) else None

    def windows(xs):
        todo, seen = list(xs), set()
        while todo:
            x = todo.pop()
            if x not in seen and x not in native:
                seen.add(x)
                todo += [x + n] if x < 0 else [W - 1, -1] if x < W - 1 else []
        return len(seen)
    moves = lambda want: (lambda s: 0 if len(s) == 1 and all(x is None or x[1] == l for l, x in enumerate(want)) else max(1, len(s) - 1))({x[0] for x in want if x})
    opts = {t: o for t in range(2 * W - 2 - n, 2 * n - 1) for o in [options(t)] if o}

    def price(taus, whole=True):
        places = {f: [(k, l) for k, t in enumerate(taus) for l in range(W) if (t - 2 * l) % n == f and -n <= t - 2 * l < 2 * n] for f in range(n)}
        if not all(places.values()):
            return None
        best = None
        for choice in itertools.islice(itertools.product(*places.values()), 64):
            pick = dict(enumerate(choice))
            used = [[next((f for f, at in pick.items() if at == (k, l)), None) for l in range(W)] for k in range(m)]
            fix = sum(len({(t - 2 * l) // n for l, f in enumerate(u) if f is not None} - {0}) for t, u in zip(taus, used))
            home = sum(moves([f if f is None else pick[f] for f in row]) for row in rows)
            for chained, to in ((0, rows), (1, used)):
                c = fix + home + sum(moves([f if f is None else pick[below[f]] for f in row]) for row in to if any(f is not None for f in row))
                if best is None or c < best[0]:
                    best = c, pick, chained
        if not whole:
            return best[0], taus
        found = None
        for flags in itertools.product((0, 1), repeat=m) if m < 4 else [[rnd.random() < 0.3 for _ in taus] for _ in range(4)] + [[0] * m, [1] * m]:
            terms = [[o for o in term if flag or not o[0]] for t, flag in zip(taus, flags) for term in opts[t]]
            if all(terms):
                now = [o[0] for o in terms]
                for _ in range(2):
                    for i, o in enumerate(terms):
                        now[i] = min(o, key=lambda c: windows([e for k, x in enumerate(now) for e in (c if k == i else x)[1]]))
                sums, i = [], 0
                for t in taus:
                    mine, i = now[i:i + len(opts[t])], i + len(opts[t])
                    sums.append((t, [p for h, p in mine if h], [p for h, p in mine if not h]))
                c = best[0] + windows([e for x in now for e in x[1]]) + 2 * sum(bool(s[1]) for s in sums) + 2 * len(now)
                if found is None or c < found[0]:
                    found = c, sums, best[1], best[2]
        return found
    if m < 5:
        near = sorted(filter(None, (price(taus, False) for taus in itertools.combinations(sorted(opts), m))))
        best = min(filter(None, (price(taus) for _, taus in near[:200])), key=lambda x: x[0])
    else:
        best = None
        for t0 in opts:                             # sums that follow one another, each moved by n or not
            for ks in itertools.product((0, 1), repeat=m):
                taus = [(t0 - (2 * W * k if n % 2 else 2 * W * (k // 2) + k % 2)) % n + n * b for k, b in enumerate(ks)]
                got = all(t in opts for t in taus) and price(taus)
                if got and (best is None or got[0] < best[0]):
                    best = got
    PLANS[n, W] = best[1:]
    return best[1:]
