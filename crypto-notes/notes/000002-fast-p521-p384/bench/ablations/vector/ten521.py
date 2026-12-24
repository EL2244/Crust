"""P-521 by 52-bit multiply-adds on ten full limbs, one element a lane.

An element is held as its half, so that a product returns 2 a b, and 2^520 = 1/2: column k is twice what stays below limb 10 and once what wraps.
There is no merge, and no spare bit: every factor is the result of an exact ripple of carries, and no sum or difference is a factor as it stands.

Ten521: limb 9 is below 3 2^52. The multiplier ignores the digit above its 52 bits, and additions of the other factor supply it: under masks,
after the doubling for 1 and before it for 2 (digit "mask"), or shifted by the digit less one, where a count of -1 gives 0 ("shift").
TenPairs521: the same with two neighbouring lanes an element, limbs j and j + 5 in register j; the two halves ripple side by side, and the upper once more.
Sign521: an element is plus or minus ten digits below 2^520, with the sign in bit 52 of limb 9. Digits are right in their low 52 bits only. A carry takes
two ripples: after the first, bit 52 of limb 9 asks for the complement and bit 53 for one more (both, if it is negative); the second adds that one,
as a word (second "add") or under masks ("mask"). A product takes its sign under a mask, or passes it on to the carry that follows.
chain: most multiply-adds in a row."""
import random
import emit
import ssa
from engine import Engine, P521
from ssa import ANY, M52, M64, Refused, Rng

B = 2**52


def test(g, a, bit):
    """A mask register: the lanes of a in which the bit is set."""
    return g.new("test", [Rng(0, 1)] * g.lanes, (a, g.const([bit])))


def under(g, name, acc, b, k):
    """acc + b ("addk"), acc - b ("subk") or -b ("negk") in the lanes of the mask k, acc in the others."""
    f = {"addk": lambda s, x: Rng(s.lo + min(x.lo, 0), s.hi + max(x.hi, 0), s.k, s.e), "subk": lambda s, x: Rng(s.lo - max(x.hi, 0), s.hi - min(x.lo, 0), s.k, s.e),
         "negk": lambda s, x: Rng(min(s.lo, -x.hi), max(s.hi, -x.lo))}[name]
    return g.new(name, g.each(lambda l, s, x: f(s, x), (acc, b), None, None), (acc, b, k))


def logic(g, imm, r, a, b, c, m52=True): return g.new("tern", g.each(lambda l, *x: r, (a, b, c), None, None), (a, b, c), imm=imm, m52=m52)


def by_count(g, a, count):
    """a times 0, 1 or 2 for a count of -1, 0 or 1"""
    return g.new("sllx", g.each(lambda l, x: Rng(0, 2 * x.hi), (a,), None, None), (a, count))


def _test(w, op, i):
    a, b, k = w.get(op.src[0]), w.get(op.src[1], True), w.spare_mask(op)
    w.put(f"vptestmq {b}, {a}, {k}")
    return k


def _under(w, op, i):
    b = w.get(op.src[1])
    zero = w.get(w.g.zero()) if op.name == "negk" else None
    d = w.over(op.src[0], i)
    w.put(f"{'vpaddq' if op.name == 'addk' else 'vpsubq'} {b}, {zero or d}, {d}{{{w.reg[op.src[2].id]}}}")
    return d


def _tern(w, op, i):
    b, c = w.get(op.src[1]), w.get(op.src[2], True)
    d = w.over(op.src[0], i)
    w.put(f"vpternlogq ${op.imm}, {c}, {b}, {d}")
    return d


def _xork(w, op, i):
    b = w.get(op.src[1])
    d = w.over(op.src[0], i)
    w.put(f"vpxorq {b}, {d}, {d}{{{w.reg[op.src[2].id]}}}")
    return d


def _testn(w, op, i):
    a, b, k = w.get(op.src[0]), w.get(op.src[1], True), w.spare_mask(op)
    w.put(f"vptestnmq {b}, {a}, {k}{{{w.reg[op.src[2].id]}}}")
    return k


def _sllx(w, op, i):
    a, b, d = w.get(op.src[0]), w.get(op.src[1]), w.r()
    w.put(f"vpsllvq {b}, {a}, {d}")
    return d


ssa.EXTRA.update(test=lambda op, a: [int(x & y != 0) for x, y in zip(*a)], addk=lambda op, a: [s + x * k & M64 for s, x, k in zip(*a)],
                 subk=lambda op, a: [s - x * k & M64 for s, x, k in zip(*a)], negk=lambda op, a: [-x & M64 if k else s for s, x, k in zip(*a)],
                 sllx=lambda op, a: [x << c & M64 if c < 64 else 0 for x, c in zip(*a)])
TERN = {0x28: lambda a, b, c: (a ^ b) & c, 0x78: lambda a, b, c: a ^ b & c, 0x3c: lambda a, b, c: a ^ b}
ssa.EXTRA.update(tern=lambda op, a: [TERN[op.imm](*x) for x in zip(*a)], xork=lambda op, a: [x ^ y * k for x, y, k in zip(*a)],
                 testn=lambda op, a: [int(x & y == 0) * k for x, y, k in zip(*a)])
emit.PRINT.update(tern=_tern, xork=_xork, testn=_testn)
emit.CLASS.update(tern="alu", xork="alu", testn="perm")
emit.PRINT.update(test=_test, addk=_under, subk=_under, negk=_under, sllx=_sllx)
emit.CLASS.update(test="perm", addk="alu", subk="alu", negk="alu", sllx="shift")


def fixed(g, v, lo, hi):
    """The register under a range that holds whatever the unknowns are."""
    return g.narrow_to(v, [x if x is ANY else Rng(lo, hi) for x in v.r])


class Ten521(Engine):
    p, passes, scale, mad, biases, bare, room = P521, True, (P521 + 1) // 2, False, False, True, 16

    def excess(self, size, plan, script, planner): return len(script["biased"])

    def __init__(self, lanes, vertical=False, digit="mask", chain=99):
        self.lanes = self.slots = lanes
        if vertical:
            self.slots, self.copies = 1, lanes
        self.digit, self.chain, self.masks = digit, chain, 3 * (digit == "mask")
        self.pos, self.width = [[52 * j] * lanes for j in range(10)], [[52] * lanes] * 9 + [[53] * lanes]
        self.wpos = [[B**j] * lanes for j in range(10)]
        self.name = f"p521-ifma{64 * lanes}-{'vertical' if vertical else 'lanes'}10-{digit}" + (f"-c{chain}" if chain < 99 else "")

    def most(self, role): return [[B] * self.lanes] * 9 + [[3 * B - 1] * self.lanes]
    def nothing(self, g, tag, lanes): raise Refused("no room for a multiple of p")
    def input_range(self, g, key, r): return [Rng(0, 2**self.width[r][0] - 1)] * self.lanes

    def levels(self, g, terms):
        """level[e][k]: the multiply-adds of column k that count 2^e times."""
        level = [[[] for _ in range(10)] for _ in range(3)]
        for a, b in terms:
            for i in range(10):
                for j in range(i if a is b else 0, 10):
                    for h, c in (("lo", i + j), ("hi", i + j + 1)):
                        level[(c < 10) + (a is b and i != j)][c % 10].append((h, a[i], b[j]))
        return level

    def horner(self, g, level, early, masked, tag):
        """early[e][k]: values to add at a level; masked[e]: (name, values, register, bit) to add in the lanes where the bit is set."""
        top = max(e for e in range(3) if any(level[e]))
        acc = [g.unknown([(tag, k, l) for l in range(self.lanes)]) if tag else g.zero() for k in range(10)]
        for e in range(top, -1, -1):
            acc = [g.total(early[e][k] + [x if e == top else g.twice(x)] * (not g.is_zero(x)) + level[e][k], self.chain) for k, x in enumerate(acc)]
            for name, v, u, bit in masked[e]:
                m = test(g, u, bit)
                acc = [under(g, name, x, y, m) for x, y in zip(acc, v)]
        return acc

    def product(self, g, terms, start, tag):
        early, masked = [[[] for _ in range(10)] for _ in range(3)], [[], [], []]
        pairs = []
        for a, b, _, _ in terms:
            for x in a[9].r + b[9].r:
                if x is not ANY:
                    g.need(x, 0, 3 * B - 1, "top digit")
            for v in a[:9] + b[:9]:
                for x in v.r:
                    if x is not ANY:
                        g.need(x, 0, M52, "digit")
            x = a[:9] + [fixed(g, a[9], 0, M52)]
            pairs.append((x, x if a is b else b[:9] + [fixed(g, b[9], 0, M52)]))
            low = lambda v: g.memo.setdefault(("low9", v.id), g.low(v, 52))
            full = lambda v: fixed(g, v, 0, 3 * B)
            count = lambda v: g.sub(g.srl(full(v), 52), g.const([1]))
            if a is b and self.digit == "mask":     # 2 s a + s^2/2
                for e, bit in ((1, B), (2, 2 * B)):
                    masked[e].append(("addk", a[:9] + [fixed(g, g.sub(full(a[9]), g.const([bit // 2])), 0, 2 * B)], a[9], bit))
            elif a is b:
                for k in range(10):
                    early[1][k].append(by_count(g, a[k] if k < 9 else fixed(g, g.srl(g.add(full(a[9]), low(a[9])), 1), 0, 2 * B), count(a[9])))
            else:                                   # s (b with its digit) + t (a without)
                for u, v in ((a[9], b[:9] + [full(b[9])]), (b[9], a[:9] + [low(a[9])])):
                    if self.digit == "mask":
                        masked[0].append(("addk", v, u, B)), masked[1].append(("addk", v, u, 2 * B))
                    else:
                        for k in range(10):
                            early[0][k].append(by_count(g, v[k], count(u)))
        for s, w in start:
            for k in range(10):
                if not g.is_zero(w[k]):
                    early[0][k].insert(0, w[k] if s > 0 else ("-", w[k]))
        return self.horner(g, self.levels(g, pairs), early, masked, tag)

    def ripple(self, g, c, over, top=None):
        """Digits of columns 0 .. 8 and what is left for column 9. What constants have added stays with the digits."""
        out = []
        for j in range(9):
            x = c[j] if over is None else g.add(c[j], over)
            over = g.sra(g.narrow_to(x, [q if q is ANY else Rng(q.lo, q.hi, q.k) for q in x.r]), 52, "wide")
            d = g.low(x, 52)
            out.append(g.narrow_to(d, [q if q is ANY else Rng(q.lo, q.hi, None, y.e) for q, y in zip(d.r, x.r)]))
        return out, over

    def carry(self, g, w, tag):
        w = [x or g.zero() for x in w]
        d = g.unknown([(tag, "lift", l) for l in range(self.lanes)], 2**12, 0, 2**12)      # where no constant keeps the last carry from being negative
        top = w[9] if g.is_zero(d) or (g.lenient and g.fresh) else g.sub(w[9], d)
        out, over = self.ripple(g, w, g.sra(top, 53, "wide"))
        low = g.low(top, 53)
        return out + [g.add(low if top is w[9] else g.add(low, d), over)]


class Sign521(Ten521):
    loose = True

    def __init__(self, lanes, vertical=False, second="add", chain=99):
        super().__init__(lanes, vertical, "mask", chain)
        self.second, self.width, self.wpos = second, [[52] * lanes] * 10, self.wpos + [[None] * lanes]
        self.name = self.name.replace("10-mask", "10-sign-" + second)

    def most(self, role): return [[B] * self.lanes] * 10
    def input_range(self, g, key, r): return [Rng(0, M52)] * self.lanes
    def first_range(self, r, l, wide): return Rng(0, 2**56 if wide else M52)
    def within(self, x, q): return (q.lo, q.hi) == (0, M52) or q.holds(x)

    def decode(self, regs, ranges, wide=False):
        if wide:
            return super().decode(regs, ranges, True)
        return [None if ranges[0][l] is ANY else sum((regs[j][l] & M52) << 52 * j for j in range(10)) * (2 - 4 * (regs[9][l] >> 52 & 1)) % self.p for l in range(self.lanes)]

    def encode(self, values, ranges, wide=False, edge=0.0):
        if wide:
            return super().encode(values, ranges, True, edge)
        half = [(v or 0) * self.scale % self.p for v in values]
        return [[(min(h, self.p - h) >> 52 * j & M52) + (random.getrandbits(12) << 52 if j < 9 else (h >> 520 << 52) + (random.getrandbits(11) << 53)) for h in half] for j in range(10)]

    def signed_by(self, g, cols, bit):
        """Columns that turn their sign where bit 52 of the register bit is set."""
        k = test(g, bit, B)
        out = [under(g, "negk", x, x, k) for x in cols]
        g.memo["pending", out[0].id] = out, cols, bit
        return out

    def widen(self, a, g=None):
        if g.is_zero(a[0]):
            return [None] * 11
        if ("first", a[0].id) in g.memo:
            return g.memo["first", a[0].id]() + [None]
        if ("widened", a[0].id) not in g.memo:
            g.memo["widened", a[0].id] = self.signed_by(g, [g.low(x, 52) for x in a], a[9]) + [None]
        return g.memo["widened", a[0].id]

    def product(self, g, terms, start, tag):
        none, clean = [[], [], []], lambda a: [fixed(g, x, 0, M52) for x in a]
        early = [[[] for _ in range(10)] for _ in range(3)]
        for s, w in start:
            for k in range(10):
                if not g.is_zero(w[k]):
                    early[0][k].append(w[k] if s > 0 else ("-", w[k]))
        squares = [(x, x) for x in (clean(a) for a, b, _, _ in terms if a is b)]
        acc = self.horner(g, self.levels(g, squares), early, none, None) if squares else [g.total(x) for x in early[0]] if start else None
        for a, b, _, _ in terms:
            if a is not b:
                p = self.horner(g, self.levels(g, [(clean(a), clean(b))]), [[[]] * 10] * 3, none, None)
                bit = logic(g, 0x3c, Rng(0, M52), a[9], b[9], b[9])
                if acc is None:
                    acc = self.signed_by(g, p, bit)
                else:
                    k = test(g, bit, B)
                    acc = [g.new("subm", [q if q is ANY or y is ANY else Rng(q.lo - y.hi, q.hi + y.hi) for q, y in zip(x.r, v.r)], (g.add(x, v), x, v, k)) for x, v in zip(acc, p)]
        return acc + [None]

    def carry(self, g, w, tag):
        w, bit = [x or g.zero() for x in w[:10]], None
        if ("pending", w[0].id) in g.memo and all(x.id == y.id for x, y in zip(w, g.memo["pending", w[0].id][0])):
            _, w, bit = g.memo["pending", w[0].id]
        x, over = [], g.sra(w[9], 53, "wide")
        for j in range(9):
            x.append(g.add(w[j], over))
            over = g.sra(x[j], 52, "wide")
        top = g.add(g.low(w[9], 53), over)
        for q in top.r:
            if q is not ANY:
                g.need(q, 2**40 - B, 3 * B - 2**40, "top")
        digit, one, mask, out = Rng(0, M52), Rng(0, 1), g.const([M52]), []
        if self.second == "add":
            any64 = lambda v: fixed(g, v, -2**63, 2**63 - 1)
            s = g.sra(any64(g.sll(top, 11)), 63)
            c = g.srl(fixed(g, g.sll(top, 10), 0, M64), 63)
            for j in range(9):
                y = g.add(logic(g, 0x28, digit, x[j], s, mask, False), c)
                c = g.srl(y, 52)
                out.append(y)
            out.append(g.add(logic(g, 0x78, digit, top, s, mask), c))
        else:
            k = test(g, top, B)
            z = [g.new("xork", fixed(g, v, 0, M52).r, (v, mask, k), m52=True) for v in x + [top]]
            k = test(g, top, 2 * B)
            for j in range(10):
                out.append(g.new("addk", fixed(g, z[j], 0, B).r, (z[j], g.const([1]), k), m52=True))
                k = g.new("testn", [one] * g.lanes, (out[j], mask, k))
        if bit:
            out[9] = logic(g, 0x78, digit, out[9], bit, g.const([B]))
        out = [fixed(g, v, 0, M52) for v in out]
        for v in out:
            v.m52 = True

        def first():                                # the digits of the first ripple serve as a term of a sum
            cols = [g.low(v, 52) for v in x] + [top]
            key = ("first!", out[0].id)
            if key not in g.memo:
                g.memo[key] = self.signed_by(g, cols, bit) if bit else cols
            return g.memo[key]
        g.memo["first", out[0].id] = first
        return out


class TenPairs521(Ten521):
    def __init__(self, lanes, spread="perm", double="add", chain=99):
        super().__init__(lanes, False, "mask", chain)
        self.slots, self.spread_by, self.double, self.masks, self.bcast_class = lanes // 2, spread, double, 3 + 2 * (double == "add"), "loadw"
        two = lambda a, b: [a, b] * self.slots
        self.pos, self.width = [two(52 * j, 52 * j + 260) for j in range(5)], [two(52, 52)] * 4 + [two(52, 53)]
        self.wpos = [two(B**j, B**(j + 5)) for j in range(5)]
        self.name = f"p521-ifma{64 * lanes}-pairs10-{spread}-{double}" + (f"-c{chain}" if chain < 99 else "")

    def most(self, role): return [[B] * self.lanes] * 4 + [[B, 3 * B - 1] * self.slots]
    def input_range(self, g, key, r): return [Rng(0, 2**w - 1) for w in self.width[r]]
    def bcast(self, g, v, s): return g.bcast(v, 2 * s, 2)
    def swap(self, g, v): return g.perm(v, [l ^ 1 for l in range(self.lanes)])

    def limb(self, g, b, j):
        if self.spread_by == "load":
            return g.dup(b[j] if j < 5 else self.swap(g, b[j - 5]))
        return g.perm(b[j % 5], [l & ~1 | j // 5 for l in range(self.lanes)])

    def product(self, g, terms, start, tag):
        order = [(2, 2), (1, 2), (1, 1), (0, 1), (0, 0)]
        level, masked = {e: [[] for _ in range(5)] for e in order}, {e: [] for e in order}
        top = lambda v, hi: g.narrow_to(v, [x if x is ANY else Rng(0, hi if l % 2 else M52) for l, x in enumerate(v.r)])
        for a, b, _, _ in terms:
            for v in a + b:
                for l, x in enumerate(v.r):
                    if x is not ANY:
                        g.need(x, 0, 3 * B - 1 if l % 2 and (v is a[4] or v is b[4]) else M52, "digit")
            for h, back in (("lo", 0), ("hi", 1)):
                for c in range(5):
                    skip = set()
                    for j in range(10):
                        i = (c - back - j) % 10
                        cross = a is b and i % 5 != j % 5
                        if j not in skip:           # of a square, the terms with limbs i and i + 5 of b repeat those with j and j + 5
                            skip |= {i, (i + 5) % 10} if cross else set()
                            e = (cross + (c - back >= j), cross + (c + 5 - back >= j))
                            level[e][c].append((h, fixed(g, a[i] if i < 5 else self.swap(g, a[i - 5]), 0, M52), fixed(g, self.limb(g, b, j), 0, M52)))
            spread = lambda v: g.perm(v[4], [l | 1 for l in range(self.lanes)])
            if a is b:
                for e, bit in (((1, 1), B), ((2, 2), 2 * B)):
                    masked[e].append((a[:4] + [top(g.sub(top(a[4], 3 * B), g.const([0, bit // 2])), 2 * B)], spread(a), bit))
            else:
                for u, v in ((a, b[:4] + [top(b[4], 3 * B)]), (b, a[:4] + [g.low(a[4], 52)])):
                    masked[0, 0].append((v, spread(u), B)), masked[1, 1].append((v, spread(u), 2 * B))
        more = [[w[c] if s > 0 else ("-", w[c]) for s, w in start if not g.is_zero(w[c])] for c in range(5)]
        acc, at = [g.unknown([(tag, c, l) for l in range(self.lanes)]) for c in range(5)], [None] * 5
        for e in order:
            for c in range(5):
                if level[e][c] or masked[e] or e == (0, 0):
                    x, d = acc[c], tuple(p - q for p, q in zip(at[c] or e, e))
                    if d == (1, 1):
                        x = g.twice(x)
                    elif sum(d) == 1 and self.double == "add":
                        k = sum(1 << l for l in range(self.lanes) if d[l % 2])
                        x = g.new("add", [q if q is ANY or not k >> l & 1 else q.times(2) for l, q in enumerate(x.r)], (x, x, x), mask=k)
                    else:
                        x = g.sll(x, list(d))
                    acc[c], at[c] = g.total(more[c] * (e == (0, 0)) + [x] + level[e][c], self.chain), e
            for v, u, bit in masked[e]:
                m = test(g, u, bit)
                acc = [under(g, "addk", x, y, m) for x, y in zip(acc, v)]
        return acc

    def carry(self, g, w, tag):
        L, keep = range(self.lanes), lambda d, x: g.narrow_to(d, [q if q is ANY else Rng(q.lo, q.hi, q.k, y.e) for q, y in zip(d.r, x.r)])
        bare = lambda x: g.narrow_to(x, [q if q is ANY else Rng(q.lo, q.hi, q.k) for q in x.r])
        w = [x or g.zero() for x in w]
        d = g.unknown([(tag, "lift", l) if l % 2 else None for l in L], 2**12, 0, 2**12)
        top = w[4] if g.is_zero(d) or (g.lenient and g.fresh) else g.sub(w[4], d)
        even = sum(1 << l for l in L if l % 2 == 0)
        over, out = g.perm(g.sra(top, 53, "wide"), [l | 1 for l in L], even), []
        for j in range(4):
            x = g.add(w[j], over)
            over = g.sra(bare(x), 52, "wide")
            out.append(keep(g.low(x, 52), x))
        cut = g.new("and", [q if q is ANY or l % 2 == 0 else Rng(0, 2 * B - 1) for l, q in enumerate(top.r)], (top, g.const([M64, 2 * B - 1])))
        x = g.add(cut if top is w[4] else g.add(cut, d), over)
        over = g.perm(g.sra(bare(x), 52, "wide"), [l & ~1 for l in L], ~even & 2**self.lanes - 1)
        last = g.new("and", [q if q is ANY or l % 2 else Rng(0, M52, None, q.e) for l, q in enumerate(x.r)], (x, g.const([M52, M64])))
        for j in range(4):
            x = g.add(out[j], over)
            over = g.sra(bare(x), 52, "wide")
            out[j] = keep(g.low(x, 52), x)
        over = g.narrow_to(over, [q if q is ANY or l % 2 else Rng(0, 0) for l, q in enumerate(over.r)])
        return out + [g.add(last, over)]


def _subm(w, op, i):
    a, b = w.get(op.src[1]), w.get(op.src[2])
    d = w.over(op.src[0], i)
    w.put(f"vpsubq {b}, {a}, {d}{{{w.reg[op.src[3].id]}}}")
    return d


ssa.EXTRA["subm"] = lambda op, a: [x - y & M64 if k else s for s, x, y, k in zip(*a)]
emit.PRINT["subm"], emit.CLASS["subm"] = _subm, "alu"


if __name__ == "__main__":                          # the rare cases, which random points never meet: values at 0, 2^520 and p, long ripples, the digit 2
    import native
    from ssa import Graph, run
    for e in (Ten521(4), Ten521(4, digit="shift"), Sign521(4), Sign521(4, second="mask"), TenPairs521(4), TenPairs521(8, "load", "shift")):
        n, R = e.lanes, e.nreg
        g = Graph(n, known={("c", "lift", l): 2**12 for l in range(n)})
        w = [[g.state([Rng(-2**60, 2**60)] * n) for _ in range(R)] for _ in "ab"]
        a, b = (e.carry(g, x, "c") for x in w)
        outs = [a, e.product(g, [(a, b, None, None)], [], "p")[:R], e.product(g, [(a, a, None, None)], [(1, e.widen(b, g))], "q")[:R]]
        outs.append(e.carry(g, outs[1], "c"))
        for x in sum(outs, []):
            g.close(g.state([ANY] * n), x)
        cases, seen = [], set()
        for _ in range(400):
            cols, vals = [[[0] * n for _ in range(R)] for _ in "ab"], [[], []]
            for c, v in zip(cols, vals):
                for place in e.weights(True):
                    x = random.choice((0, 2**520, 2**521, 2**468 * random.randrange(-99, 99), random.getrandbits(521))) + random.choice((0, 0, 1, -1, -2, 2**52 * random.randrange(9) - 1))
                    x += e.p * random.randrange(-40, 40)
                    d = [x >> 52 * j & M52 for j in range(9)] + [x >> 468]
                    for j in range(9):
                        m = random.choice((0, 1, -1, random.randrange(-200, 200)))
                        d[j], d[j + 1] = d[j] + m * B, d[j + 1] - m
                    for (r, l, _), y in zip(sorted(place, key=lambda t: t[2]), d):
                        c[r][l] = y % 2**64
                    v.append(2 * x % e.p)
            state = cols[0] + cols[1] + [[0] * n] * 4 * R
            out = run(g, state, [])
            got = [e.decode(out[R * (k + 2):R * (k + 3)], [x.r for x in o], k in (1, 2)) for k, o in enumerate(outs)]
            assert got == [vals[0], [x * y % e.p for x, y in zip(*vals)], [(x * x + y) % e.p for x, y in zip(*vals)], [x * y % e.p for x, y in zip(*vals)]]
            seen.add(out[3 * R - 1][1] >> 52 & 3)
            cases.append({"turns": 1, "in": sum(state, []), "out": sum(out, [])})
        assert native.wrong(emit.Writer(g, "t").text(True), {"words": emit.layout(g)[4] * n, "cases": cases}) == 0
        print(e.name, "right; top bits met:", sorted(seen))
