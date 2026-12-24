#!/usr/bin/env python3
"""Checks the small statements of chapter 5: the printed double-and-add step, carries taken from two words, the split of a
scalar into halves, the table encodings, and the operation counts of the alternatives. Needs sympy; takes a few seconds."""
import os, random, re, struct, sys
from sympy import expand, isprime, symbols
ROOT = os.path.dirname(os.path.abspath(__file__)) + "/../../.."
sys.path.insert(0, ROOT + "/writeup/programs")
from curves import P384, P521
random.seed(5)


def holds(v):
    assert v
    return v


def step(X, Y, Z, ZZ, ZZZ, x, y, mul=lambda a, b: a * b, sqr=lambda a: a * a):
    """2R + A as printed in the chapter"""
    a, q = X - mul(x, ZZ), Y - mul(y, ZZZ)
    aa = sqr(a)
    g = sqr(q) - mul(aa, 3 * X - a)
    e = mul(Y, a)
    f = mul(e, aa)
    s = f + mul(q, g)
    t = s + f
    l = 2 * mul(Y, t) - sqr(g)
    Z1 = mul(Z, g)
    ZZ1 = sqr(Z1)
    ZZZ1 = mul(ZZ1, Z1)
    return 4 * mul(e, s) + mul(x, ZZ1), 2 * mul(s, l) - mul(y, ZZZ1), Z1


def listed(X, N, Z, zz, zzz, x, y):
    """dadd-parabola-step-13m4s of the catalogue, N = 2Y"""
    X1, N1 = x * zz, 2 * y * zzz
    h, r = X1 - X, N1 - N
    E = r**2 - 4 * h**2 * (X1 + 2 * X)
    e = h * N
    t = 4 * e * h**2
    k = r * E + t
    l = 2 * N * (k + t) + E**2
    Z1 = Z * E
    return x * Z1**2 + 4 * e * k, 2 * k * l - 2 * y * Z1**3, Z1


def parabola():
    X, Y, Z, ZZ, ZZZ, x, y = symbols("X Y Z ZZ ZZZ x y")
    u, v = step(X, Y, Z, ZZ, ZZZ, x, y), listed(X, 2 * Y, Z, ZZ, ZZZ, x, y)
    print("printed step = catalogue step at scale 4:", holds([expand(v[0] - 16 * u[0]), expand(v[1] - 128 * u[1]), expand(v[2] - 4 * u[2])] == [0, 0, 0]))
    n = [0, 0]
    def count(i):
        def f(*a):
            n[i] += 1
            return 1
        return f
    step(*[1] * 7, mul=count(0), sqr=count(1))
    print("cost: %dM + %dS" % tuple(n))
    for name, C in (("P-384", P384), ("P-521", P521)):
        seen = {}
        for case, j in (("random", None), ("A = -R", -1), ("A = R", 1), ("A = -2R", -2), ("A = 2R", 2), ("R = O", 0)):
            for _ in range(5):
                r, z = random.randrange(1, C.n), random.randrange(1, C.p)
                R, A = C.multiple(r), C.multiple(j * r if j else random.randrange(1, C.n))
                st = (R[0] * z**2, R[1] * z**3, z, z**2, z**3) if j != 0 else (z**2, z**3, 0, 0, 0)
                X1, Y1, Z1 = (c % C.p for c in step(*st, *A))
                S = C.add(C.add(R, R), A) if j != 0 else A
                got = None if Z1 == 0 else (X1 * pow(Z1, -2, C.p) % C.p, Y1 * pow(Z1, -3, C.p) % C.p)
                seen.setdefault(case, set()).add(("right" if got == S else "wrong") + (", Z' = 0" if Z1 == 0 else ""))
        assert {k for k, v in seen.items() if any("wrong" in w for w in v)} == {"A = R", "R = O"}
        print(name, "; ".join(k + ": " + " ".join(v) for k, v in seen.items()))


def carries(w=5):
    B = 1 << w
    pairs = [(a, b) for a in range(B) for b in range(B)]
    free = lambda f: {p for p in pairs if f(*p, 0) != f(*p, 1)}
    print("carry out of a + b + c depends on c exactly for a + b = 2^w - 1:", holds(free(lambda a, b, c: a + b + c >= B) == {p for p in pairs if sum(p) == B - 1}),
          "; borrow out of a - b - c exactly for a = b:", holds(free(lambda a, b, c: a - b - c < 0) == {p for p in pairs if p[0] == p[1]}))


def halves():
    ok, cases = True, 0
    for n in filter(isprime, range(5, 700)):
        L = n.bit_length()
        for s in range(1, L):
            bad = []
            for K in range(1, n, 2):
                u = (K - 1) // 2 + (1 << L - 1)
                B = sum((2 * (u >> i & 1) - 1) << i for i in range(s))
                A = K - B
                ok &= A % n != 0 and B % n != 0 and (A + B) % n != 0 and (A >> s) % 2 == 1 and A % (1 << s) == 0
                if (A - B) % n == 0:
                    bad.append(K)
            ok &= bad == ([n ^ (2 << s) - 2] if n >> s & 1 else [])
            cases += 1
    print("halves, primes n < 700, %d splits: equal operands exactly for K = n xor (2^(s+1) - 2), if bit s of n is set:" % cases, holds(ok))
    for name, C in (("P-384", P384), ("P-521", P521)):
        L = C.n.bit_length()
        print(name, "zero bits of n nearest the middle:", sorted(sorted((s for s in range(1, L) if not C.n >> s & 1), key=lambda s: abs(2 * s - L))[:3]))


def pshufb(t, c): return 0 if c & 0x80 else t[c & 15]
def parity(v): return bin(v).count("1") & 1


def lookups():
    t = [random.randrange(256) for _ in range(256)]
    def by(ctl, size):
        out = []
        for r in range(size):
            v = 0
            for g in range(size // 16):
                v |= pshufb(t[16 * g:16 * g + 16], ctl(r ^ 16 * g))
            out.append(v)
        return out == t[:size]
    wrap, sat = lambda v: (v + 0x70) & 255, lambda v: min(v + 0x70, 255)
    print("control byte: 128 entries", holds(by(wrap, 128)), "; 256 entries", by(wrap, 256), "; 256 entries, saturating", holds(by(sat, 256)))
    kept = [t[i] ^ (t[i - 8] if i >= 8 else 0) for i in range(256)]
    def chain(r):
        v = 0
        for g in range(32):
            v ^= kept[8 * g + r % 8] & -(r >> 3 >= g)
        return v
    print("groups of eight stored as XOR with the group before:", holds(all(chain(r) == t[r] for r in range(256))))
    words = [random.getrandbits(64) for _ in range(64)]
    def overwrite(index):
        acc, masks = list(index), [[r >> 4 == g for r in index] for g in range(4)]
        for g in range(4):                    # a two-register permutation that writes over its index, under a merging mask
            acc = [words[16 * g + (a & 15)] if m else a for a, m in zip(acc, masks[g])]
        return acc
    print("accumulator that begins as the index:", holds(all(overwrite(i) == [words[r] for r in i] for i in ([random.randrange(64) for _ in range(8)] for _ in range(500)))))
    transposed = lambda rows: [sum((rows[i] >> j & 1) << i for i in range(8)) for j in range(8)]
    def swaps(v):
        for sh, m in ((7, 0x00AA00AA00AA00AA), (14, 0x0000CCCC0000CCCC), (28, 0x00000000F0F0F0F0)):
            d = (v ^ v >> sh) & m
            v ^= d ^ d << sh
        return v
    affine = lambda x, A: [sum(parity(A[7 - i] & b) << i for i in range(8)) for b in x]       # gf2p8affineqb on one 64-bit word, immediate 0
    rows = [[1 << j if i == k else 0 for i in range(8)] for k in range(8) for j in range(8)]    # a basis: the maps are linear
    print("8 x 8 transposition by three masked swaps:", holds(all(swaps(int.from_bytes(bytes(r), "little")) == int.from_bytes(bytes(transposed(r)), "little") for r in rows)),
          "; by gf2p8affineqb with the rows reversed:", holds(all(affine([1 << j for j in range(8)], r[::-1]) == transposed(r) for r in rows)))


def signs():
    double = lambda w: struct.unpack("<d", struct.pack("<Q", w))[0]
    ok = True
    for v in [0, 1, 2**48 - 1] + [random.getrandbits(48) for _ in range(2000)]:
        for s in (1, -1):
            for bias in (0, 2**48, 10 * 2**47 + 12345, 2**52 - 1):
                ok &= double((s < 0) << 63 | 0x433 << 52 | v) + float(bias - s * 2**52) == s * v + bias
    print("s (2^52 + v) + (bias - s 2^52) = s v + bias in doubles, v < 2^48, bias < 2^52:", holds(ok))


def cost(name, square=1):
    text = open("%s/formulas/catalogue/%s.formula" % (ROOT, name)).read()
    terms = re.findall(r"(\d+)([MSD])\b", re.search(r"^cost +(.*)", text, re.M)[1])
    return sum(int(k) * {"M": 1, "S": square, "D": 2}[c] for k, c in terms)


def counts():
    print("per point, a squaring as 0.8:", ", ".join("%d points %.2f" % (k, cost("common/" + f, .8) / k) for k, f in
          ((4, "column-4-prepared-31m8s"), (8, "column-8-pair-39m13s9d"), (12, "column-12-pair-101"))))
    print("levels of 4 and 8 sums:", cost("common/level-4-pairs"), cost("common/level-8-pairs"), "; 8 affine sums besides the inversion:", cost("common/affine-sums-8"))
    one, dbl = cost("addition/dadd-parabola-step-13m4s"), cost("doubling/dbl-tangent-uvf-4m3s")
    onto, both = cost("addition/dadd-parabola-neg-onto-8m3s2d"), cost("addition/dadd-parabola-both-17m4s")
    cof = 3 * 4 - 5      # cofactors that bring the four steps on pairs of lanes to one denominator (chapter 3)
    print("final combination of eight lanes, multiplications (on the longest path of steps): in sequence %d (%d); pairs first at least %d (%d); two halves at least %d (%d)" % (
        7 * one, 7 * one, 4 * onto + cof + 3 * (dbl + one), onto + cof + 3 * (dbl + one), 6 * one + 3 * dbl + both, 3 * one + 3 * dbl + both))
    pair = lambda a, b: 2 * (2**(a - 1) + 2**(b - 1)) + 2**(a + b - 2)      # field elements: two tables of points and the inverses
    plain = lambda teeth: sum(2**t for t in teeth)
    col = cost("common/column-4-prepared-31m8s") / 4
    tally = open("%s/writeup/arguments/printed-additions/out/check.txt" % ROOT).read()      # n points: levels of pairs, with blocks of three
    tree = {int(n): (int(a), int(b)) for n, a, b in re.findall(r"(\d+) (\d+) (\d+)", re.search(r"blocks of three: (.*)", tally)[1])}
    print("stored inverses, 2M + 1S a lookup: layout, points before and after, multiplications saved and added, ratio of table sizes")
    for what, a, b, saved, old, new in (
            ("P-384, eight lanes, 6 x (4 + 4) teeth", 8, 6, cost("common/tree-8-47") - cost("common/tree-6-33"), plain([6] * 8), 6 * pair(4, 4)),
            ("P-521, eight lanes, 10 x (3 + 4) teeth", 13, 10, max(x - y for x, y in zip(tree[13], tree[10])), plain([6] + [5] * 12), 10 * pair(3, 4)),
            ("P-384, four tables of 4 + 5 teeth", 53, 43, 10 * col, plain([7, 8, 7, 7]), 4 * pair(4, 5)),
            ("P-521, four tables of 4 + 5 teeth", 78, 58, 20 * col, plain([7, 7, 7, 6]), 4 * pair(4, 5))):
        print("  %s: %d, %d, %.0f, %d, %.2f" % (what, a, b, saved, 3 * b, new / old))


for part in (parabola, carries, halves, lookups, signs, counts):
    part()
