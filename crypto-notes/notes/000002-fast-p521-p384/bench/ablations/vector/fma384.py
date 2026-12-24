"""P-384 in double-precision floating point, one element a lane: eight limbs of 48 bits; limb products are split by fused multiply-adds, and their patterns are summed as integers.

split "offset": limbs lie in bands (levels), so that a product of limbs pins its own binade: two operations; Karatsuba on sums, the innermost middle on differences.
split "chain": signed limbs; a product rounds against a constant (three operations), the next of its column against the sum so far (four); Karatsuba on differences.
kara: levels of Karatsuba, 2 or 1 (ksq: in squarings too). fold "uv": each high column h returns as h, (h mod 2^16) 2^32 and h >> 16, then one carry (for AVX2);
fold "cd": the fold on byte borders of ifma384.py (needs masks). raw: the constant under which a limb is carried stays on it until a factor is made.
sites: columns that get one more addition, of a free constant. In a squaring the cross products round against constants one binade lower, whose patterns read as
twice the product; doubled (split "chain"): they take a doubled factor instead."""
import math
from fractions import Fraction
import circuit
import fp
from doubles import C52, MAGIC, Doubles, down, top_twice, turn_upper, under, unsigned, up32
from engine import P384
from ifma384 import srlb
from ssa import ANY, Rng

X = 2**48


def poly_add(p, q, at=0, c=1):
    for k, f in q.items():
        t = p.setdefault(k + at, {})
        for a, v in f.items():
            t[a] = t.get(a, 0) + c * v
            if not t[a]:
                del t[a]
    return p


def plus(*terms):
    out = {}
    for c, f in terms:
        for a, v in f.items():
            out[a] = out.get(a, 0) + c * v
    return {a: v for a, v in out.items() if v}


class Leaves:
    """Limb products by blocks; the high and low parts of one column of one block are summed at once."""

    def __init__(self, e, g, tag):
        self.e, self.g, self.tag, self.sums, self.n = e, g, tag, {}, 0
        self.form, self.base, self.poly, self.rest, self.mono = {}, {}, {}, {}, {}

    def limbs(self, regs):
        for v in regs:
            self.form.setdefault(v.id, {v.id: 1})
            self.base.setdefault(v.id, v)

    def add(self, x, y, sign=1):
        v = fp.add(self.g, x, y, sign)
        self.form[v.id] = plus((1, self.form[x.id]), (sign, self.form[y.id]))
        return v

    def twice(self, x):
        v = fp.twice(self.g, x)
        self.form[v.id] = plus((2, self.form[x.id]))
        return v

    def high(self, key, h, m, pairs, start):
        """The pattern of h = start + (the products of pairs, with their signs) + errors of rounding, with the products kept as a polynomial in the limbs."""
        q, half = self.poly.setdefault(key, {}), [len(pairs) * fp.two(x - 53) for x in m]
        for x, y, sp in pairs:
            for a, c in self.form[x.id].items():
                for b, d in self.form[y.id].items():
                    k = (min(a, b), max(a, b))
                    q[k] = q.get(k, 0) + sp * c * d
        rest = [Rng(fp.bias(x) + (s.lo - w) // fp.two(x - 52), fp.bias(x) - (-s.hi - w) // fp.two(x - 52)) for x, s, w in zip(m, start.r, half)]
        self.rest[key] = [x.plus(y) for x, y in zip(self.rest[key], rest)] if key in self.rest else rest
        self.unit = getattr(self, "unit", {})
        self.unit[key] = [x - 52 for x in m]
        self.put(key, fp.as_int(self.g, h, m))

    def tight(self, f, reg, other):
        """The range of a sum of atoms, in which the products cancel as they do in the polynomial. other: registers of further atoms."""
        out = []
        for l, x in enumerate(reg.r):
            if x is ANY:
                out.append(x)
                continue
            lo = hi = 0
            q = {}
            for a, c in f.items():
                if a in self.poly:
                    up = c << a[3][l]
                    r = self.rest[a][l].times(up)
                    for k, v in self.poly[a].items():
                        q[k] = q.get(k, 0) + v * up * 2**(200 - self.unit[a][l])
                else:
                    r = self.sums[a].r[l].times(c << a[3][l]) if a in self.sums else other[a].r[l].times(c)
                lo, hi = lo + r.lo, hi + r.hi
            plo = phi = 0
            for k, v in q.items():
                if v:
                    if (k, l) not in self.mono:
                        p = fp.product(self.base[k[0]].r[l], self.base[k[1]].r[l])
                        self.mono[k, l] = (max(p.lo, 0) if k[0] == k[1] else p.lo, p.hi)
                    a, b = self.mono[k, l]
                    plo, phi = plo + min(a * v, b * v), phi + max(a * v, b * v)
            lo, hi = lo + (plo // fp.S >> 200), hi + (phi // fp.S >> 200) + 1
            out.append(Rng(max(lo, x.lo), min(hi, x.hi), x.k, x.e))
        return self.g.narrow_to(reg, out)

    def pin(self, terms, top):
        """The binade of the products of limbs, lane by lane."""
        def find():
            out = []
            for l in range(self.g.lanes):
                ends = [(min(x.r[l].lo for x in a) * min(x.r[l].lo for x in b), max(x.r[l].hi for x in a) * max(x.r[l].hi for x in b))
                        for a, b, _, _ in terms if all(x.r[l] is not ANY for x in a + b)]
                v = math.isqrt(max(min(x for x, _ in ends), 1) * max(max(x for _, x in ends), 1)) // fp.S**2 if ends else 0
                out.append(min(max(v.bit_length() - 1, 100), top) if v else None)
            return [x or max(filter(None, out), default=100) for x in out]
        self.binade = self.g.choose((self.tag, "binade"), find)

    def size(self, x, y): return [0 if u is ANY or v is ANY else max(-p.lo, p.hi) for u, v in zip(x.r, y.r) for p in [u is ANY or v is ANY or fp.product(u, v)]]

    def put(self, key, v):
        self.sums[key] = v if key not in self.sums else self.g.add(self.sums[key], v)

    def make(self, targets, after, derive, other, helpers):
        """The targets, sums of the atoms, by a short program."""
        number = {s: n + 1 for n, s in enumerate(sorted({a[3] for a in self.sums if any(a[3])}))}
        short = {a: a[:3] + (sorted(b[3] for b in self.sums if b[:3] == a[:3]).index(a[3]),) for a in self.sums}
        kind = lambda a: (a[0], a[1].count("m"), ("n",) + a[1:3] in {b[:3] for b in self.sums})
        sort = lambda a: kind(a) + (sorted({b[3] for b in self.sums if kind(b) == kind(a)}).index(a[3]),)
        finer = {s: n + 1 for n, s in enumerate(sorted({sort(a) for a in self.sums if a[0] == "h" or any(a[3])}))}
        back, full, none = {n: s for s, n in number.items()}, dict(targets), {a: 0 for a in after}
        named = lambda f: {short.get(a, a): x for a, x in f.items()}
        return circuit.apply(self.g, [(n, named(f)) for n, f in targets], {**{short[a]: number.get(a[3], 0) for a in self.sums}, **none}, after, {short[a]: r for a, r in self.sums.items()},
                             lambda r, n: self.g.sll(r, list(back[n])), derive, weight=self.e.weight, helpers=[named(f) for f in helpers],
                             done=lambda n, r: self.tight(full[n], r, other), general={**{short[a]: finer.get(sort(a), 0) for a in self.sums}, **none})

    def column(self, name, k, pairs, twice=0, signed=None, border=None):
        """The products of pairs, all times 2^twice; {column: {atom: sign}}. border[l]: the bit, in the scale of the products, at which the next column begins."""
        g, e, L = self.g, self.e, range(self.g.lanes)
        border = border or [48] * g.lanes
        low = [b - w for b, w in zip(border, e.gap(name, k))]            # the unit of the low parts
        self.n += 1
        tag = (self.tag, "leaf", self.n)
        if signed is None:
            signed = e.split == "chain"
        if not signed:
            m = [x + 2 * name.count("m") for x in self.binade]
            s = tuple(x - 52 - b + twice for x, b in zip(m, border))
            fits = twice * all(x - 53 <= 51 + u - twice for x, u in zip(m, low))    # a smaller constant reads the low part twice
            c, key = fp.const(g, [C52 * Fraction(2)**(u - fits) for u in low]), ("l", name, k, (twice - fits,) * g.lanes)
            for x, y, _ in pairs:
                h, l = fp.split_offset(g, x, y, c, m)
                self.high(("h", name, k, s), h, m, [(x, y, 1)], c), self.put(key, fp.as_int(g, l, [52 + u - fits for u in low]))
            return {k + 1: {("h", name, k, s): 1}, k: {key: -1}}
        def pin(part):
            most = [sum(v) for v in zip(*(self.size(x, y) for x, y, _ in part))]
            more = max((v * 9 // 8 // fp.S).bit_length() + 1 - (52 + b - twice) for v, b in zip(most, border))
            return [52 + b - twice + max(e.least, more) for b in border]
        out, n = {}, g.choose(tag + ("run",), lambda: next(n for n in range(e.chain, 0, -1) if n == 1 or all(
            len(part) * 2**(x - 53) <= 2**(51 + u) for i in range(0, len(pairs), n) for part in [pairs[i:i + n]] for x, u in zip(pin(part), low))))
        for i in range(0, len(pairs), n):
            part = pairs[i:i + n]
            m = g.choose(tag + (i,), lambda: pin(part))
            s = tuple(x - 52 - b + twice for x, b in zip(m, border))
            names, step = [(self.tag, ("m", self.n, i), l) if e.split == "chain" or e.sites else None for l in L], [x - 52 for x in m]
            fits = twice * all(len(part) * 2**(x - 53) <= 2**(51 + u - twice) for x, u in zip(m, low))
            key = ("n", name, k, (twice - fits,) * g.lanes)
            start = fp.unknown(g, names, [3 * Fraction(2)**(x - 1) for x in m], step)
            more = fp.unknown(g, names, [3 * Fraction(2)**(x - 1) + C52 * Fraction(2)**(u - fits) for x, u in zip(m, low)], step)
            h, l = fp.split_on(g, *part[0][:2], start, m, more, part[0][2])
            for x, y, sp in part[1:]:
                h, t = fp.split_on(g, x, y, h, m, None, sp)
                l = fp.add(g, l, t)
            self.high(("h", name, k, s), h, m, part, start), self.put(key, fp.as_int(g, l, [52 + u - fits for u in low]))
            out = {k + 1: {**out.get(k + 1, {}), ("h", name, k, s): 1}, k: {**out.get(k, {}), key: 1}}
        return out


class Fma384Lanes(Doubles):
    p, passes = P384, True

    def __init__(self, lanes=4, vertical=False, split="offset", kara=2, ksq=False, fold=None, raw=False, chain=None, sqchain=4, sites=(), isa=None, tol=39, weight=0.05, doubled=False):
        chain = chain or (4 if split == "chain" else 2)
        self.weight, self.doubled, self.least = weight, doubled, 2 * (split == "offset")
        self.lay(lanes, isa, vertical)
        self.split, self.kara, self.ksq, self.raw, self.chain, self.sqchain, self.sites = split, kara, ksq, raw, chain, sqchain, sites
        self.fold = fold or ("uv" if self.isa == "avx2" else "cd")
        self.signed, self.banded, self.biases = split == "chain", split == "offset", split == "offset"
        self.pos, self.width, self.unit = [[48 * r] * lanes for r in range(8)], [[48] * lanes] * 8, [[0] * lanes] * 8
        w = [X**j for j in range(8)] + ([2**384 - 1, -2**32 * X, -2**32 * X**2] + [2**32 * X**j for j in range(3, 8)]) * (self.fold == "cd")
        self.wpos = [[x] * lanes for x in w]
        self.slack, self.tol = (2.0**-7 if self.fold == "uv" else 2.0**-5), 2**tol
        self.hw, self.usual, self.natural = 0.5 * (1 + 2 * self.slack), 5.0 * self.banded, self.banded and not sites
        self.level = [[x] * lanes for x in [X + 2**32 - 1, X - 1, X - 2**32 - 2] + [X - 1] * 5]
        self.lift = [0] + [2**47 if self.fold == "cd" else 2**15] * 7
        self.size = dict(a=16, b=16, s=28) if self.banded else dict(a=4, b=4, s=4)
        self.masks = 2 * (self.fold == "cd")
        self.placed, self.last = {}, {}
        self.name = f"p384-fma{64 * lanes}-{self.isa}-{'vertical' if vertical else 'lanes'}-{split}-k{kara}{int(ksq)}-{self.fold}" + "-raw" * raw + (f"-c{chain}{sqchain}" if self.signed else "") + "-doubled" * doubled

    def gap(self, name, k): return [48] * self.lanes

    def excess(self, size, plan, sc, planner):
        most = 16 if self.kara < 2 else 8                # the product of the factors' sizes, in units of 2^48 squared
        return sum(max(0, a * size.get((r, 1, j), a) / most - 1) for (r, s, j), a in size.items() if s == 0) if self.signed else 0

    def product(self, g, terms, start, tag):
        lv, terms = Leaves(self, g, tag), self.factors(g, terms)
        cut = self.ksq or any(a is not b for a, b, _, _ in terms)
        add, sub = lv.add, lambda x, y: lv.add(x, y, -1)
        for a, b, _, _ in terms:
            lv.limbs(a), lv.limbs(b)
        if self.banded:
            lv.pin(terms, 102 if cut else 104)
        helpers = []

        def block(name, pairs, signed=None):
            """The sum of x y over pairs (x, y, square, sign) of lists of limbs."""
            n, out = len(pairs[0][0]), {}
            for k in range(2 * n - 1):
                one = [(x[i], y[k - i], s) for x, y, sq, s in pairs for i in range(n) if 0 <= k - i < n and (not sq or 2 * i == k)]
                two = [(x[i], y[k - i], s) for x, y, sq, s in pairs if sq for i in range(n) if i < k - i < n]
                if self.doubled:
                    one, two = one + [(lv.twice(x), y, s) for x, y, s in two], []
                for twice, part in enumerate((one, two)):
                    if part:
                        for c, f in lv.column(name, k, part, twice, signed).items():
                            out.setdefault(c, {}).update(f)
            return out

        def karatsuba(name, pairs, depth, summed):
            if depth == 0:
                return block(name, pairs)
            h = len(pairs[0][0]) // 2
            low = karatsuba(name + "l", [(x[:h], y[:h], sq, s) for x, y, sq, s in pairs], depth - 1, summed)
            high = karatsuba(name + "h", [(x[h:], y[h:], sq, s) for x, y, sq, s in pairs], depth - 1, summed)
            if self.signed or summed:                       # (x0 - x1)(y1 - y0) + x0 y0 + x1 y1
                mid = []
                for x, y, sq, s in pairs:
                    d = [sub(x[i], x[h + i]) for i in range(h)]
                    mid.append((d, d, True, -s) if sq else (d, [sub(y[h + i], y[i]) for i in range(h)], False, s))
                mid, sign = (karatsuba(name + "m", mid, depth - 1, summed) if self.signed else block(name + "m", mid, True)), 1
            else:
                mid = []
                for x, y, sq, s in pairs:
                    d = [add(x[i], x[h + i]) for i in range(h)]
                    mid.append((d, d if sq else [add(y[i], y[h + i]) for i in range(h)], sq, s))
                mid, sign = karatsuba(name + "m", mid, depth - 1, True), -1
            helpers.extend(f for q in (low, high, mid) for f in q.values())
            out = poly_add(poly_add({}, low), high, 2 * h)
            return poly_add(poly_add(poly_add(out, mid, h), low, h, sign), high, h, sign)
        keep, self.chain = self.chain, self.chain if cut else self.sqchain
        col = karatsuba("", [(a, b, a is b, 1) for a, b, _, _ in terms], self.kara if cut else 0, False)
        self.chain = keep
        c = lambda k: col.get(k, {})
        u, v = (lambda j: {("u", j): 1}), (lambda j: {("v", j): 1})
        H = {j: c(8 + j) for j in range(3, 8)}
        if self.fold == "uv":
            H[2] = plus((1, c(10)), (1, v(7)))
            H[1] = plus((1, c(9)), (1, H[7]), (1, u(7)), (1, v(6)))
            H[0] = plus((1, c(8)), (-1, v(7)), (1, H[6]), (1, u(6)), (1, v(5)))
            targets = [(("H", j), H[j]) for j in range(7, -1, -1)]
            for i in range(8):
                t = [(1, c(i)), (1, H[i]), (-1, u(i))] + [(-1, v(i - 1))] * (i > 0) + [(1, H[i - 2]), (1, u(i - 2))] * (i > 1) + [(1, v(i - 3))] * (i > 2) if i > 1 else \
                    [(1, c(i)), (1, H[i]), (-1, u(i))] + [(-1, v(0))] * i
                targets.append((("w", i), plus(*t)))
            after = {(x, j): ("H", j) for x in "uv" for j in range(8)}
        else:
            H[2] = plus((1, c(10)), (1, v(7)))
            H[1] = plus((1, c(9)), (1, H[7]), (1, u(7)), (1, v(6)))
            H[0] = plus((1, c(8)), (1, H[6]), (1, u(6)))
            targets = [(("H", 7), H[7]), (("H", 6), H[6])] + [(("w", 8 + j), H[j]) for j in (2, 1, 0)]
            targets += [(("w", 8 + j), plus((1, H[j - 2]), (-1, H[j]))) for j in range(7, 2, -1)]
            targets += [(("w", j), plus((1, c(j)), (1, H[j]), *[(1, H.get(j - 2))] * (j > 2))) for j in range(7, -1, -1)]
            after = {(x, j): ("H", j) for x in "uv" for j in (6, 7)}
        other = {}

        def derive(a, h):
            if a not in other:
                h, other["v", a[1]] = down(g, h, 16, (tag, "H", a[1]))
                other["u", a[1]] = up32(g, h)
            return other[a]
        made = lv.make(targets, after, derive, other, helpers)
        w = [made["w", j] for j in range(self.nwide)]
        for j in self.sites:
            w[j] = g.add(w[j], g.unknown([(tag, ("k", j), l) for l in range(self.lanes)]))
        for sign, s in start:
            w = [self.plus(g, x, y, sign, None) for x, y in zip(w, s)]
        return w

    def carry(self, g, w, tag):
        w = [self.integer(g, x) for x in w]
        top = [MAGIC >> 48 << 48] * self.lanes
        if self.fold == "uv":
            t = [unsigned(g, x or g.zero(), (tag, "t", j)) for j, x in enumerate(w)]
            out = [under(g, t[0], 48, top)] + [g.add(under(g, t[j], 48, top), g.srl(t[j - 1], 48, "wide carry")) for j in range(1, 8)]
            both = top_twice(g, t[7])
            if self.isa == "avx2":
                out[0] = g.add(out[0], turn_upper(g, both, t[7]))
            else:
                q = g.srl(t[7], 48, "wide carry")
                out[0] = g.sub(g.add(out[0], q), g.sll(q, 32))
            out[2] = g.add(out[2], both)
            return self.finish(g, out, tag)
        c, (h0, h1, h2), d = [x or g.zero() for x in w[:8]], w[8:11], [None] * 3 + list(w[11:])

        def up(j, *more):
            c[j], x = down(g, c[j], 32, (tag, "c", j))
            return self.sum(g, x, *more)
        v = [None] * 8
        v[7] = up(7, (1, d[7]))
        v[7], q = down(g, v[7], 16, (tag, "v", 7))
        c[0], h0 = g.add(c[0], q), self.sum(g, q, (1, h0))
        c[2] = g.add(c[2], h0)
        v[0], v[1], v[2] = up(0, (-1, h0)), up(1, (-1, h1)), up(2, (1, h0), (-1, h2))
        for j in range(3, 7):
            v[j] = up(j, (1, d[j]))
        v[:7] = [unsigned(g, v[j], (tag, "v", j)) for j in range(7)]
        limbs = [g.bytes2(c[j], v[j], 4, 2) for j in range(8)]
        out = [g.add(limbs[0], g.const(top))] + [g.add(limbs[j], srlb(g, v[j - 1], 2, g.const(top), "wide carry")) for j in range(1, 8)]
        return self.finish(g, out, tag)

    def sum(self, g, a, *more):
        for s, x in more:
            a = self.plus(g, a, x, s, None)
        return a
