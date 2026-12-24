#!/usr/bin/env python3
"""limbs48.py: P-384 in eight signed limbs of 48 bits on AArch64.  The general registers make the word products and sum each column in two words;
beside the next product NEON folds the columns, adds, carries and writes the operands.  Products and the doublings in seven and eight multiplications are tested
against integers, with limbs at the ends of their ranges, and timed (pin it to a core).  Prints form, instructions, cycles.

An element stands in four vectors (a_j, a_(j+4)).  Operands are stored times 2^8, so that the high word of a column c is c >> 48 and its low word,
shifted down by 16, is c mod 2^48.  Every limb and column carries its range; a step that does not fit stops the generator."""
import ctypes, random, sys
from emit import Code, V, allocate, function
from timer import build

p, M48, HALF = 2**384 - 2**128 - 2**96 + 2**32 - 1, 2**48 - 1, 2**63
RAW, PLACES = 0, dict(zip("NUVXZGLD", (-256, -192, -128, -64, 256, 320, 384, 448)), F=512)      # bytes from x0
ZERO, MASK = V("v", ("x1", 0, None)), V("v", ("x1", 16, None))


class R:
    """An interval."""
    def __init__(self, lo, hi): self.lo, self.hi = lo, hi
    def __add__(self, o): return R(self.lo + o.lo, self.hi + o.hi)
    def __sub__(self, o): return R(self.lo - o.hi, self.hi - o.lo)
    def __mul__(self, o): return R(*(pick(x * y for x in (self.lo, self.hi) for y in (o.lo, o.hi)) for pick in (min, max)))
    def within(self, most): return -most <= self.lo and self.hi < most
    def __le__(self, o): return o.lo <= self.lo and self.hi <= o.hi

    def down(self, n):
        assert self.within(HALF), "a limb does not fit"
        return R(self.lo >> n, self.hi >> n)


NONE, LIMB = R(0, 0), R(0, M48)
TIGHT = [R(-e, M48 + e) for e in (2**14 + 2**46 * (i in (0, 2)) + 2**14 * (i == 2) for i in range(8))]      # what a carry leaves
inside = lambda a, b: all(x <= y for x, y in zip(a, b))


class Field:
    """An element is a pair: four vectors and eight ranges.  ranges: those of the operands in memory, by place."""
    def __init__(self, ranges, spoil=None): self.f, self.ranges, self.spoil = Code(), dict(ranges), spoil
    def op(self, *a): return self.f.op(*a)
    def vec(self, name, *a, form="d2", **k): return self.f.op(name, *[getattr(x, form) if isinstance(x, V) else x for x in a], cls="v", form=form, **k)
    def onto(self, name, to, x, n): return self.vec(name, x, n, tied=to)

    # -- general registers
    def sums(self, chains):
        """chains: lists of (x, y), add a product; ("add", name), add a sum kept before; ("keep", name).  Three are built in turn.  Column c is kept as c.
        Vector 2 j + 8 (c > 7) gets the low words of the columns j and j + 4, the next one the high words of those one below."""
        kept, queue, active = {}, [[c, None] for c in chains], []
        todo = [(32 * j + 128 * up + 16 * k, k, 8 * up + j - k, 8 * up + j + 4 - k) for up in (0, 1) for j in range(4) for k in (0, 1)]
        join = lambda s, t: (self.op("adds", s[0], t[0]), self.op("adc", s[1], t[1])) if s else t
        while queue or active:
            while len(active) < 3 and queue:
                active.append(queue.pop(0))
            ch = next(c for c in active if c[0][0][0] != "add" or c[0][0][1] in kept)
            active.remove(ch)
            if ch[0][0][0] != "add":
                x, y = (v() for v in ch[0].pop(0))
                ch[1] = join(ch[1], (self.op("mul", x, y), self.op("smulh", x, y)))
            while ch[0] and (ch[0][0][0] == "keep" or ch[0][0][0] == "add" and ch[0][0][1] in kept):
                how, name = ch[0].pop(0)
                ch[1] = kept.setdefault(name, ch[1]) if how == "keep" else join(ch[1], kept[name])
            for s in [s for s in todo if all(c in kept or c in (-1, 15) for c in s[2:])]:
                todo.remove(s)
                self.f("stp", *(kept[c][s[1]] if c in kept else "xzr" for c in s[2:]), f"[x0, #{RAW + s[0]}]", place=(RAW + s[0], 16))
            active += [ch] * bool(ch[0])

    def product(self, A, B):
        """With x = 2^48 and a = aL + x^4 aH: P = aL bL, R = aH bH, M = (aL - aH)(bH - bL), U_j = P_(4+j) + R_j.  The columns are P_j, U_j + P_j + M_j,
        U_j + M_(4+j) + R_(4+j) and R_(4+j): 48 word products.  A square takes 36, from a and 2 a.  Gives the ranges of the columns."""
        def later(name, x, y):
            box = []
            return lambda: box[0] if box else box.append(self.op(name, x(), y())) or box[0]
        a, b = ([lambda v=self.f.at(PLACES[n] + 16 * (i % 4) + 8 * (i // 4), "x"): v for i in range(8)] for n in (A, B))
        if A == B:
            two = [later("add", v, v) for v in a]
            self.sums([[(a[i], two[c - i] if 2 * i != c else a[i]) for i in range(8) if i <= c - i < 8] + [("keep", c)] for c in (14, 13, 10, 9, 12, 8, 11, 7, 3, 6, 2, 5, 1, 4, 0)])
        else:
            da, db = [later("sub", a[i], a[i + 4]) for i in range(4)], [later("sub", b[i + 4], b[i]) for i in range(4)]
            part, chains = lambda x, y, c: [(x[i], y[c - i]) for i in range(4) if 0 <= c - i < 4], []
            for j in range(4):
                chains += [part(a, b, j) + [("keep", j)] + part(da, db, j) + [("add", f"U{j}")] * (self.spoil != "product" or j < 3) + [("keep", 4 + j)],
                           part(a, b, 4 + j) + part(a[4:], b[4:], j) + [("keep", f"U{j}")] + part(da, db, 4 + j) + [("add", 12 + j)] * (j < 3) + [("keep", 8 + j)]]
                chains += [part(a[4:], b[4:], 4 + j) + [("keep", 12 + j)]] * (j < 3)
            self.sums([chains[k] for k in (8, 7, 10, 5, 4, 2, 1, 9, 6, 3, 0)])      # the high columns first: their fold takes longest
        a, b = self.ranges[A], self.ranges[B]
        columns = [sum((a[i] * b[c - i] for i in range(8) if 0 <= c - i < 8), NONE) for c in range(15)]
        assert all(x.within(2**54) for x in a + b) and all(c.within(2**111) for c in columns), "a product does not fit"
        return columns

    # -- NEON
    def fold(self, columns):
        """The words joined to limbs c_0 .. c_7, h_0 .. h_7 and folded by x^8 = 1 + x^2 + z (x^2 - 1), z = 2^32.  A multiple z d is cut at the limb:
        z (d mod 2^16) stays and d >> 16 goes up.  What would pass limb 7 joins h_0, h_1, h_2 first."""
        vec, onto = self.vec, self.onto
        v = [self.f.at(RAW + 16 * k, "v") for k in range(16)]
        w = [onto("usra", v[k + 1], v[k], 16) for k in (8, 10, 12, 14, 0, 2, 4, 6)]
        H, C = w[:4], w[4:]
        low = lambda to, x: onto("usra", to, vec("shl", x, 48), 16)
        W = vec("zip2", H[2], H[3])
        up = onto("ssra", low(W, W), vec("zip2", vec("sub", H[1], H[3]), H[2]), 16)
        H[:3] = vec("add", H[0], vec("zip1", up, ZERO)), vec("add", H[1], vec("zip2", up, ZERO)), H[2] if self.spoil == "fold" else onto("ssra", H[2], vec("zip2", W, ZERO), 16)
        S = [vec("zip1", ZERO, H[2]), vec("zip1", ZERO, H[3]), H[0], H[1]]      # h_(k-2)
        D = [vec("sub", s, h) for s, h in zip(S, H)]
        out = [vec("add", c, onto("ssra", low(vec("add", h, s), d), e, 16)) for c, h, s, d, e in zip(C, H, S, D, [vec("zip1", ZERO, D[3])] + D)]
        r = [(LIMB if k < 15 else NONE) + (R(columns[k - 1].lo >> 48, columns[k - 1].hi >> 48) if k else NONE) for k in range(16)]
        c, h, z = r[:8], r[8:], R(0, 2**48 - 2**32)
        h[:3] = h[0] + h[6] + z + (h[5] - h[7]).down(16), h[1] + h[7] + z + h[6].down(16), h[2] + h[7].down(16)
        s = [NONE] * 2 + h[:6]
        d = [(x - y).down(16) for x, y in zip(s, h)]
        return out, [c[k] + h[k] + s[k] + z + (d[k - 1] if k else NONE) for k in range(8)]

    def add(self, a, b): return [self.vec("add", x, y) for x, y in zip(a[0], b[0])], [x + y for x, y in zip(a[1], b[1])]
    def sub(self, a, b): return [self.vec("sub", x, y) for x, y in zip(a[0], b[0])], [x - y for x, y in zip(a[1], b[1])]

    def carry(self, a):
        """One pass; the top t of limb 7 gives t (1 - z) to limb 0 and t (1 + z) to limb 2."""
        turned = self.vec("ext", a[0][3], a[0][3], 8, form="b16")
        t = self.vec("zip1", self.vec("sshr", turned, 48), ZERO)
        u = self.vec("shl", t, 32)
        out = [self.onto("ssra", self.vec("and", x, MASK, form="b16"), y, 48) for x, y in zip(a[0], [turned] + a[0])]
        out[0], out[2] = self.vec("sub", out[0], u), self.vec("add", out[2], u if self.spoil == "carry" else self.vec("add", t, u))
        c = [x.down(48) for x in a[1]]
        r, zt = [LIMB + c[k - 1] for k in range(8)], R(c[7].lo << 32, c[7].hi << 32)
        r[0], r[2] = r[0] - zt, r[2] + c[7] + zt
        assert inside(r, TIGHT), "a carry does not fit"
        return out, TIGHT

    def write(self, a, place):
        self.ranges[place] = a[1]
        self.f.store([self.vec("shl", x, 8) for x in a[0]], PLACES[place])

    def woven(self, lag, tail, given, last):
        """The ranges at the end lie inside those given, and the last columns inside those of two carried elements.  The tasks alternate: a product, then the vector work that stands beside the next one, from lag instructions after its start to tail before its end."""
        assert all(inside(self.ranges[n], r) for n, r in given.items()) and inside(last, OPEN), "the ranges do not close"
        words, lanes = ([[i for i in self.f.ins if i.task == (kind, k)] for k in range(self.f.task[1] + 1)] for kind in "xv")
        out = []
        for x, v in zip(words, lanes):
            at = [lag + (len(x) - lag - tail) * k / len(v) for k in range(len(v))]
            out += [i for _, i in sorted([*enumerate(x), *zip(at, v)], key=lambda e: e[0])]
        return out


OPEN = Field(dict(N=TIGHT)).product("N", "N")


def products(lag, tail, spoil=None):
    """N = N U and V = V X in turn; the product for V is open between turns."""
    h = Field(dict.fromkeys("NUVX", TIGHT), spoil)
    for k, (a, b, done) in enumerate(("NUV", "VXN")):
        h.f.task = "v", k; h.write(h.carry(h.fold(OPEN)), done)
        h.f.task = "x", k; c = h.product(a, b)

    def right(s, out): return (out["N"] - s["N"] * s["U"]) % p == 0 and (out["V"] - s["raw"]) % p == 0 and (out["raw"] - out["V"] * s["X"]) % p == 0
    return h.woven(lag, tail, dict.fromkeys("NUVX", TIGHT), c), dict.fromkeys("NUVX", TIGHT), right


def doubling(lag, tail, spoil=None):
    """dbl-tangent-uvf-4m3s.  Each value is finished beside a product that does not need it.  Z is open between turns; F and g are folded and not carried."""
    two, three = ([a + b for a, b in zip(TIGHT, TIGHT)], [a - b + c for a, b, c in zip(TIGHT, TIGHT, TIGHT)])
    given = dict(N=TIGHT, X=TIGHT, U=two, V=three, F=Field({}).fold(OPEN)[1])
    h = Field(given, spoil)
    f, fold, carry, add, sub, write = h.f, h.fold, h.carry, h.add, h.sub, h.write
    f.task = "v", 0; write(carry(fold(OPEN)), "Z")
    f.task = "x", 0; c = h.product("N", "N")
    f.task = "v", 1; g = fold(c); write(g, "G"); rest = sub(g, ([f.at(PLACES["F"] + 16 * k, "v") for k in range(4)], given["F"]))
    f.task = "x", 1; c = h.product("U", "V")
    f.task = "v", 2; L = carry(add(fold(c), rest)); write(L, "L")
    f.task = "x", 2; c = h.product("X", "G")
    f.task = "v", 3; v = fold(c); v2 = add(v, v)
    f.task = "x", 3; c = h.product("L", "L")
    f.task = "v", 4; X = sub(fold(c), v2); D = carry(sub(X, v)); write(D, "D"); write(carry(X), "X")
    f.task = "x", 4; c = h.product("G", "G")
    f.task = "v", 5; gg = fold(c); sum_ = add(D, L)
    f.task = "x", 5; c = h.product("L", "D")
    f.task = "v", 6; F = fold(c)
    f.task = "x", 6; c = h.product("N", "Z")
    f.task = "v", 6; N = carry(add(add(F, F), gg)); write(add(D, N), "U"); write(sub(sum_, N), "V"); write(N, "N"); f.store(F[0], PLACES["F"]); h.ranges["F"] = F[1]

    def right(s, out):
        g = s["N"]**2; L = s["U"] * s["V"] - s["F"] + g; v = s["X"] * g; D = L * L - 3 * v; N = 2 * L * D + g * g
        return all((out[n] - w) % p == 0 for n, w in dict(X=L * L - 2 * v, N=N, U=D + N, V=D - N + L, F=L * D, raw=s["N"] * s["raw"]).items())
    return h.woven(lag, tail, given, c), given, right


def eight(lag, tail):
    """dbl-lagged-4m4s, for comparison.  E = D^2 is open between turns."""
    given = dict.fromkeys("NXZL", TIGHT)
    h = Field(given)
    f, fold, carry, add, sub, write = h.f, h.fold, h.carry, h.add, h.sub, h.write
    f.task = "v", 0; E = fold(OPEN)
    f.task = "x", 0; c = h.product("N", "N")
    f.task = "v", 1; write(fold(c), "G")
    f.task = "x", 1; c = h.product("L", "N")
    f.task = "v", 2; write(carry(add(fold(c), E)), "L")
    f.task = "x", 2; c = h.product("X", "G")
    f.task = "v", 3; v = fold(c); v2 = add(v, v)
    f.task = "x", 3; c = h.product("L", "L")
    f.task = "v", 4; X = sub(fold(c), v2); write(carry(sub(X, v)), "D"); write(carry(X), "X")
    f.task = "x", 4; c = h.product("G", "G")
    f.task = "v", 5; gg = fold(c)
    f.task = "x", 5; c = h.product("L", "D")
    f.task = "v", 6; F = fold(c)
    f.task = "x", 6; c = h.product("N", "Z")
    f.task = "v", 6; write(carry(add(add(F, F), gg)), "N")
    f.task = "v", 7; write(carry(fold(c)), "Z")
    f.task = "x", 7; c = h.product("D", "D")

    def right(s, out):
        g = s["N"]**2; L = s["L"] * s["N"] + s["raw"]; v = s["X"] * g; D = L * L - 3 * v
        return all((out[n] - w) % p == 0 for n, w in dict(X=L * L - 2 * v, N=2 * L * D + g * g, L=L, Z=s["N"] * s["Z"], raw=D * D).items())
    return h.woven(lag, tail, given, c), given, right


def tested(f, given, right, rng, s):
    """Limbs at the ends of their ranges and between; the open product is one of two such elements."""
    at = lambda n, i: (256 + PLACES[n]) // 8 + 2 * (i % 4) + i // 4
    word = lambda c, k: 32 + 16 * ((c + k) // 8) + 4 * ((c + k) % 4) + 2 * k + (c + k) % 8 // 4
    signed = lambda w: (w + HALF) % 2**64 - HALF
    limbs = lambda: {n: [signed(s[at(n, i)]) >> 8 * (n != "F") for i in range(8)] for n in PLACES}
    values = lambda: {n: sum(x << 48 * i for i, x in enumerate(v)) for n, v in limbs().items()} | dict(raw=sum((s[word(c, 0)] + (signed(s[word(c, 1)]) << 64) >> 16) << 48 * c for c in range(15)))
    for k in range(300):
        draw = lambda r: [x.hi if k == 0 else x.lo if k == 1 else rng.choice((x.lo, x.hi, rng.randint(x.lo, x.hi))) for x in r]
        for n, r in given.items():
            for i, x in enumerate(draw(r)):
                s[at(n, i)] = (x << 8 * (n != "F")) % 2**64
        a, b = draw(TIGHT), draw(TIGHT)
        s[32:64] = [0] * 32
        for c in range(15):
            column = sum(a[i] * b[c - i] for i in range(8) if 0 <= c - i < 8) << 16
            s[word(c, 0)], s[word(c, 1)] = column % 2**64, (column >> 64) % 2**64
        before = values()
        f(ctypes.byref(s, 256))
        if not right(before, values()) or any(not r.lo <= x <= r.hi for n in given for x, r in zip(limbs()[n], given[n])) or \
                any(s[at(n, i)] % 256 for n in given if n != "F" for i in range(8)):
            return False
    return True


forms = {f"{name}: 48-bit limbs lag {lag} tail {tail}": (count, make(lag, tail)) for lag, tail in ((0, 0), (10, 20), (20, 60)) for name, count, make in (("product in two chains", 2, products), ("doubling", 1, doubling), ("doubling in eight", 1, eight))}
faults = {spoil: (1, doubling(10, 20, spoil)) for spoil in ("product", "fold", "carry")}
lib = build(f".p2align 4\npool: .quad 0, 0, {M48}, {M48}\n" + "".join(function(f"f{n}", x[1][0], 50) for n, x in enumerate((forms | faults).values())))
for n, (title, (count, (ins, *test))) in enumerate((forms | faults).items()):
    s = (ctypes.c_uint64 * 104)()
    if tested(getattr(lib, f"f{n}_once"), *test, random.Random(1), s) == (title in faults):
        sys.exit("wrong, or a planted fault passes: " + title)
    if title in forms:
        print(f"{title},{len(allocate(ins)[0]) // count},{lib.timed(getattr(lib, f'f{n}'), ctypes.byref(s, 256), 40) / 50 / count:.1f}", flush=True)
