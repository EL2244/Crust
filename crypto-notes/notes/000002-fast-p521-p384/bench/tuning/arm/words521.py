#!/usr/bin/env python3
"""words521.py: P-521 in nine limbs of 58 bits in the general registers of AArch64.  Multiplications in 81, 54 and 36 word products (schoolbook, the
three-way Toeplitz split, the same inside each block) on signed limbs, also with the matrix operand given, and squarings in a chain, on plain limbs and
on limbs kept times 8.  Each is tested against integers, with limbs at the ends of their ranges, and timed (pin it to a core).
Prints form, instructions, cycles, for two orders of the instructions.  FAULT=1, 2 or 3 plants a fault."""
import ctypes, os, random, sys
from emit import Code, allocate, function, weave
from timer import build

p, WIDTH, FAULT = 2**521 - 1, [58] * 8 + [57], os.environ.get("FAULT")
SIGNED = [(-m, m) for m in (11 << w - 3 for w in WIDTH)]      # 11/8 of the width: sums of 16 limbs and the carries of columns fit a word; a factor is no sum of two elements
PLAIN = [(0, (1 << w) + (1 << 16)) for w in WIDTH]
MATRIX = 27                                                   # the state: three elements, then a matrix operand


def matrix(a, products, add, sub):
    """The diagonals T_l = a_l or 2 a_(9+l); W_l = T_(l-3) + T_l + T_(l+3); for the second level S and O, the sums of three neighbours of T and W."""
    T = {l: a[l] if l >= 0 else add(a[9 + l], a[9 + l]) for l in range(-8 if products == 81 else -5, 9)}
    if products == 81:
        return dict(T=T)
    W = {l: add(add(a[l - 3], a[l]), a[l + 3]) for l in (3, 4, 5)}
    for l in range(2, -6 + (products == 36), -1):
        W[l] = add(W[l + 3], a[l + 6])
    if products == 54:
        return dict(T={l: T[l] for l in range(-5, 6)}, W=W)
    O, S = {4: add(add(W[3], W[4]), W[5])}, {}
    for l in range(3, -5, -1):
        O[l] = add(O[l + 1], a[l + 5])
    for l in -4, -2, 0:
        both = add(T[l], T[l + 1])
        S[l], S[l + 1], S[l // 2 + 4] = add(both, T[l - 1]), add(both, T[l + 2]), sub(O[l // 2 - 2], O[l // 2 + 1])
    return {n: {l: M[l] for l in range(-4, 5)} for n, M in dict(T=T, W=W, S=S, O=O).items()}


class Words:
    def __init__(self): self.f = Code()
    def op(self, *a): return self.f.op(*a)
    def load(self, at, n=9): return [self.f.at(8 * (at + i), "x") for i in range(n)]
    def times(self, x, y, high="smulh"): return self.op("mul", x, y), self.op(high, x, y)

    def wide(self, how, x, y):
        lo = self.f.op(how + "s", x[0], y[0], sets=True)
        return lo, self.f.op(dict(add="adc", sub="sbc")[how], x[1], y[1], carry=self.f.ins[-1])

    def sums(self, terms, start=[None] * 3, high="smulh"):
        """Three sums of products, built in turn."""
        total = list(start)
        for row in zip(*terms):
            for k, (x, y) in enumerate(row):
                total[k] = self.wide("add", total[k], self.times(x, y, high)) if total[k] else self.times(x, y, high)
        return total

    def close(self, columns, signed=True):
        """columns gives the columns i, i + 3, i + 6 for i = 0, 1, 2.  Three chains of three; the last carry of each goes to the first two limbs of the next."""
        out, carry = [None] * 9, [None] * 3
        for i, three in enumerate(columns):
            for g, c in enumerate(three):
                c, w = self.wide("add", c, (carry[g], self.op("asr", carry[g], 63) if signed else "xzr")) if i else c, WIDTH[3 * g + i]
                out[3 * g + i], carry[g] = self.op("and", c[0], (1 << w) - 1), self.op("extr", c[1], c[0], w)
        for g in range(3):
            t = self.op("add", out[3 * g], carry[g - 1])
            out[3 * g], out[3 * g + 1] = self.op("and", t, (1 << 58) - 1), out[3 * g + 1] if FAULT == "1" else self.op("add", out[3 * g + 1], t, "asr #58")
        return out

    def columns(self, M, y, products):
        """A, B, C are the products of T_-3, T_0, T_3 (blocks, by their middle diagonal) with differences of the pieces of y; they join the block rows with
        opposite signs."""
        T, pairs = M["T"], ((0, 1), (2, 0), (1, 2))
        if products == 81:
            yield from (self.sums([[(T[3 * g + i - j], y[j]) for j in range(9)] for g in range(3)]) for i in range(3))
            return
        d = [[self.op("sub", y[a + i], y[b + i]) for i in range(3)] for a, b in ((3, 6), (6, 0), (0, 3))]
        if products == 54:
            for i in range(3):
                ABC = self.sums([[(T[i - j + 3 * n - 3], d[n][j]) for j in range(3)] for n in range(3)])
                yield self.sums([[(M["W"][i - j + 3 * g - 3], y[6 - 3 * g + j]) for j in range(3)] for g in range(3)], [self.wide("sub", ABC[a], ABC[b]) for a, b in pairs])
            return

        def block(diagonals, threes, s, v):
            abc = [self.times(diagonals[s + n - 1], self.op("sub", v[a], v[b])) for n, (a, b) in enumerate(((1, 2), (2, 0), (0, 1)))]
            return [self.wide("add", self.wide("sub", abc[a], abc[b]), self.times(threes[s + i - 1], v[2 - i])) for i, (a, b) in enumerate(pairs)]
        ABC = [block(T, M["S"], 3 * n - 3, d[n]) for n in range(3)]
        rows = [[self.wide("sub", u, v) for u, v in zip(ABC[a], ABC[b])] for a, b in pairs]
        rows = [[self.wide("add", u, v) for u, v in zip(rows[g], block(M["W"], M["S" if FAULT == "2" else "O"], 3 * g - 3, y[6 - 3 * g:9 - 3 * g]))] for g in range(3)]
        yield from zip(*rows)


def product(products, given, count, turned=False):
    """The first count elements are multiplied by the third, which is the matrix operand; turned: the first is."""
    w = Words()
    for k in range(count):
        M = matrix(w.load(18 * (not turned)), products, lambda x, y: w.op("add", x, y), lambda x, y: w.op("sub", x, y))
        if given:
            words = iter(w.load(MATRIX, 36))
            M = {n: {l: next(words) for l in v} for n, v in M.items()}
        w.f.store(w.close(w.columns(M, w.load(18 if turned else 9 * k), products)), 72 * k)
    w.f.trim()
    return w.f.ins, SIGNED, 0, products, lambda s, out: all((out[k] - s[k] * s[2]) % p == 0 for k in range(count))


def square(scaled):
    """Scaled: with 8 a and 16 a as factors the high word of a column is its carry, and the low word shifted down by 6 its limb.  Columns are below
    17 2^116 and their sums below 2^63, which one pass over all limbs carries.  Plain limbs are carried in three chains."""
    w = Words()
    a = w.load(0)
    two = [None] + [w.op("add", x, x) for x in a[1:]]
    terms = [[((two if i + j > 8 else a)[i], (two if i != j else a)[j]) for i in range(9) for j in range(i, 9) if (i + j) % 9 == c] for c in range(9)]
    if scaled:
        c = sum((w.sums(terms[k:k + 3], high="umulh") for k in (0, 3, 6)), [])
        t = [w.op("add", c[k - 1][1] if k or FAULT == "3" else w.op("add", c[8][1], c[8][1]), c[k][0], "lsr #6") for k in range(9)]
        out = [w.op("add", w.op("ubfiz", t[k], 3, WIDTH[k]), w.op("lsr", t[k - 1], WIDTH[k - 1]), "lsl #3") for k in range(9)]
    else:
        out = w.close((w.sums(terms[i::3], high="umulh") for i in range(3)), signed=False)
    w.f.store(out, 0)
    return w.f.ins, PLAIN, 3 * scaled, 81, lambda s, out: (out[0] - s[0]**2) % p == 0


forms = {f"P-521 product: {n}{' with the matrix given' * given} {way}": (count, product(n, given, count))
         for given in (0, 1) for n in (81, 54, 36)[given:] for way, count in (("apart", 2), ("chain", 1))}
forms |= {f"P-521 product: {n} chain through the matrix": (1, product(n, 0, 1, True)) for n in (81, 54, 36)}
forms |= {"P-521 square: 45 chain": (1, square(0)), "P-521 square: 45 on scaled limbs chain": (1, square(1))}
forms = {f"{title} {how}": (count, (order(ins), *rest)) for how, order in (("as written", list), ("woven", lambda ins: weave(ins, [[None]], 1, 4))) for title, (count, (ins, *rest)) in forms.items()}
lib, rng = build("pool:\n" + "".join(function(f"f{n}", x[1][0], 50) for n, x in enumerate(forms.values()))), random.Random(1)
for n, (title, (count, (ins, ranges, shift, products, right))) in enumerate(forms.items()):
    s = (ctypes.c_uint64 * 63)()
    read = lambda: [[x >> shift if shift else (x + 2**63) % 2**64 - 2**63 for x in s[k:k + 9]] for k in (0, 9, 18)]
    value = lambda v: [sum(x << 58 * i for i, x in enumerate(e)) for e in v]
    for k in range(400):
        v = [[(lo, hi)[k >> e & 1] if k < 8 else rng.choice((lo, hi, rng.randint(lo, hi))) for lo, hi in ranges] for e in range(3)]
        M = [x for d in matrix(v[2], products, int.__add__, int.__sub__).values() for x in d.values()]
        assert max(map(abs, M)) < 2**63
        s[:MATRIX + len(M)] = [(x << shift) % 2**64 for x in sum(v, [])] + [x % 2**64 for x in M]
        getattr(lib, f"f{n}_once")(s)
        if not right(value(v), value(read())) or any(not lo <= x <= hi for e in read()[:count] for x, (lo, hi) in zip(e, ranges)) or any(x % 2**shift for x in s[:9]):
            sys.exit("wrong: " + title)
    print(f"{title},{len(allocate(ins)[0]) // count},{lib.timed(getattr(lib, f'f{n}'), s, 40) / 50 / count:.1f}", flush=True)
