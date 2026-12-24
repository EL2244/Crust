#!/usr/bin/env python3
"""P-384 in eight limbs of 48 bits with IFMA: ten starting constants of accumulators that fix the signs in the one-step fold and vanish modulo p.
Two arrangements, a Karatsuba multiplication and a schoolbook squaring, are followed exactly: a value is a polynomial in atoms (limbs, low halves
of products, low bits that are cut off) with an interval, and the number that one run gives it."""
import math
import random
from fractions import Fraction as Q

P, N, X, Z = 2**384 - 2**128 - 2**96 + 2**32 - 1, 8, 2**48, 2**32
lg = lambda x: f"2^{math.log2(x):.2f}"
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
plus = lambda a, b, s=1: {m: c for m in {*a, *b} if (c := a.get(m, 0) + s * b.get(m, 0))}


class Lane:
    def __init__(g, check): g.atoms, g.memo, g.check = [], {}, check
    def atom(g, lo, hi): g.atoms.append((lo, hi)); return {(len(g.atoms) - 1,): Q(1)}
    def once(g, key, make): return g.memo[key] if key in g.memo else g.memo.setdefault(key, make())
    def const(g, c): return Value(g, c, {(): Q(c)} if c else {}, c, c)
    def limbs(g, numbers, most): return [Value(g, x, g.atom(0, most), 0, most) for x in numbers]


class Value:
    def __init__(v, g, n, poly, lo, hi):
        a = b = 0
        for m, c in poly.items():
            ends = [c]
            for i in m: ends = [x * y for x in (min(ends), max(ends)) for y in g.atoms[i]]
            a, b = a + min(ends), b + max(ends)
        v.g, v.n, v.poly, v.lo, v.hi = g, n, poly, max(lo, math.ceil(a)), min(hi, math.floor(b))
        assert v.lo <= n <= v.hi or not g.check
    def need(v, lo, hi): assert lo <= v.lo and v.hi <= hi or not v.g.check
    def __add__(v, w): return Value(v.g, v.n + w.n, plus(v.poly, w.poly), v.lo + w.lo, v.hi + w.hi)
    def __sub__(v, w): return Value(v.g, v.n - w.n, plus(v.poly, w.poly, -1), v.lo - w.hi, v.hi - w.lo)
    def __lshift__(v, k): return Value(v.g, v.n << k, plus({}, v.poly, 2**k), v.lo << k, v.hi << k)
    def __mod__(v, m): return v.g.once((id(v), m), lambda: (v, Value(v.g, v.n % m, v.g.atom(0, m - 1), 0, m - 1)))[1]
    def shr(v, k, signed=False):
        v.need(-2**63 * signed, 2**(64 - signed) - 1)
        return Value(v.g, v.n >> k, plus({}, plus(v.poly, (v % 2**k).poly, -1), Q(1, 2**k)), v.lo >> k, v.hi >> k)
    def madd(v, half, x, y):
        """plus the low (0) or high (1) 52 bits of x y"""
        x.need(0, 2**52 - 1); y.need(0, 2**52 - 1)
        low, whole = v.g.once((id(x), id(y)), lambda: (x, y, v.g.atom(0, 2**52 - 1)))[2], {}
        for m, c in x.poly.items():
            whole = plus(whole, {tuple(sorted(m + n)): d for n, d in y.poly.items()}, c)
        if half: return v + Value(v.g, x.n * y.n >> 52, plus({}, plus(whole, low, -1), Q(1, 2**52)), x.lo * y.lo >> 52, x.hi * y.hi >> 52)
        return v + Value(v.g, x.n * y.n % 2**52, low, 0, 2**52 - 1)


def column(x, half, u, w, c):
    """x plus the low halves of column c of u w, or the high halves of column c - 1; w = None squares, with u a pair (limbs, doubled limbs)"""
    k = c - half
    if w is None: pairs = [(u[2 * i != k][i], u[0][k - i]) for i in range(len(u[0])) if i <= k - i < len(u[0])]
    else: pairs = [(u[i], w[k - i]) for i in range(len(u)) if 0 <= k - i < len(u)]
    for a, b in pairs: x = x.madd(half, a, b)
    return x


def top(x, h): return x + h + (h % 2**20 << 32)      # x + (1 + z) h, but for h >> 20, which starts the high halves of the next column


def karatsuba(g, a, b, k):
    """h_j, column 8 + j with (1 + z) h_6 and (1 + z) h_7 added to h_0 and h_1, and s_j, columns j and 8 + j.  P, R: products of the halves; M: of their sums."""
    part = {"P": (a[:4], b[:4]), "R": (a[4:], b[4:]), "M": ([x + y for x, y in zip(a, a[4:])], [x + y for x, y in zip(b, b[4:])])}
    col, K, h, s = lambda x, half, name, c: column(x, half, *part[name], c), g.const, [None] * N, [None] * N
    for i in range(4): h[4 + i] = col(col(K(k[4 + i]), 1, "R", 4 + i) << 4, 0, "R", 4 + i)
    for i in range(4):
        y = col(h[5 + i].shr(20, True) if i in (1, 2) else K(k[i]), 1, "M", 4 + i)
        p4 = col(K(-k[i] if i in (1, 2) else 0), 1, "P", 4 + i)
        gamma = col(y, 1, "R", i) - p4
        kappa = col(y, 1, "M", i) - gamma if i else p4
        y = col(top(gamma << 4, h[6 + i]) if i < 2 else gamma << 4, 0, "M", 4 + i)
        h[i] = col(y, 0, "R", i) - col(h[4 + i], 0, "P", 4 + i)
        s[i] = col(h[i] + (col(K(k[7 + i] if i in (1, 2) else 0), 1, "P", i) << 4), 0, "P", i)
        s[4 + i] = col(y + (kappa << 4), 0, "M", i) - s[i]
    return h, s


def square(g, a, _, k):
    u, K, h = (a, [x + x for x in a]), g.const, [None] * N
    for j in range(7, -1, -1):
        x = column(h[5 + j].shr(20, True) if j in (1, 2) else K(k[j]), 1, u, None, 8 + j) << 4
        if j < 2: x = top(x, h[6 + j])
        h[j] = column(x + K(16 * k[j] if j in (1, 2) else 0), 0, u, None, 8 + j)
    return h, [column(h[j] + (column(K(k[7 + j] if j in (1, 2) else 0), 1, u, None, j) << 4), 0, u, None, j) for j in range(N)]


def fold(h, s):
    """c_j = s_j + h_(j-2), v_j = (c_j >> 32) + h_(j-2) - h_j; limb j is four bytes of c_j, two of v_j, and v_(j-1) >> 16; v_7 >> 16 joins column 8"""
    h, s, limb, up = list(h), list(s), {}, {}
    for j in (7, 0, 1, 2, 3, 4, 5, 6):
        c = s[j] + h[j - 2] if j > 1 else s[j]
        v = (c.shr(32, True) + h[j - 2] if j > 1 else c.shr(32, True)) - h[j]
        limb[j], up[j] = c % Z + (v % 2**16 << 32), v.shr(16)
        if j == 7: h[0], s[0] = h[0] + up[7], s[0] + up[7]
    return [limb[0]] + [limb[j] + up[j - 1] for j in range(1, N)]


def reduced(w, delta):
    """A reduced basis of the vectors k with sum w_i k_i = 0 modulo p, and its Gram-Schmidt vectors."""
    n, inv = len(w), pow(w[0], -1, P)
    B = [[P * (c == 0) for c in range(n)]] + [[(c == r) - (w[r] * inv % P) * (c == 0) for c in range(n)] for r in range(1, n)]
    def gram():
        s, mu = [], []
        for b in B:
            m = [Q(dot(b, t)) / dot(t, t) for t in s]
            mu.append(m); s.append([Q(x) - sum(c * t[i] for c, t in zip(m, s)) for i, x in enumerate(b)])
        return s, mu
    k, (s, mu) = 1, gram()
    while k < n:
        for i in range(k - 1, -1, -1):
            if q := round(mu[k][i]):
                B[k] = [a - q * b for a, b in zip(B[k], B[i])]
                mu[k] = [a - q * (mu[i][c] if c < i else c == i) for c, a in enumerate(mu[k])]
        if dot(s[k], s[k]) >= (delta - mu[k][k - 1]**2) * dot(s[k - 1], s[k - 1]): k += 1
        else: B[k], B[k - 1] = B[k - 1], B[k]; s, mu = gram(); k = max(k - 1, 1)
    assert all(dot(b, w) % P == 0 for b in B) and math.prod(dot(t, t) for t in s) == P * P
    return B, s


def nearest(w, target):
    t, (B, s) = list(target), reduced(w, Q(99, 100))
    for b, u in zip(B[::-1], s[::-1]):
        q = round(dot(t, u) / dot(u, u)); t = [x - q * y for x, y in zip(t, b)]
    return [x - y for x, y in zip(target, t)]


def radius(w):
    """Every target lies within this distance, in each coordinate, of the lattice."""
    s = reduced(w, Q(99, 100))[1]
    return max(sum(abs(t[c]) for t in s) / 2 for c in range(len(w)))


def run(form, most, k, check, a=[0] * N, b=[0] * N):
    g = Lane(check)
    return form(g, g.limbs(a, most), g.limbs(b, most), k)


value = lambda limbs: sum(x << 48 * j for j, x in enumerate(limbs))
print(f"by counting alone: 384 / 10 = {384 / 10:.1f} and 384 / 9 = {384 / 9:.1f} free bits a constant")
random.seed(1)
GAP, ROOM = 2**52, 2**46                                # h_j is wanted GAP below h_(j-2), so that no v_j is negative; a constant may move by ROOM
for name, form, most in (("Karatsuba multiplication", karatsuba, 4 * (X + 2**44 - 1)), ("schoolbook squaring", square, X + 2**42)):
    w = [value([x.n for x in fold(*run(form, most, [int(i == j) for j in range(10)], False))]) % P for i in range(10)]
    h, want = run(form, most, [0] * 10, False)[0], {}
    for j in range(N): want[j] = (want[j - 2] + h[j - 2].lo if j > 1 else -2**44 * (j == 0)) - h[j].hi - GAP
    target = [0] * 4 + [want[j] // 16 for j in range(4, 8)] + [0, 0]
    now = run(form, most, target, False)[0]
    for j in range(4): target[j] = int(want[j] - now[j].poly.get((), 0)) // 16
    k = nearest(w, target)
    moved = max(abs(x - y) for x, y in zip(k, target))
    assert dot(w, k) % P == 0 and moved <= ROOM
    for trial in range(40):
        a, b = ([random.choice((0, most)) if trial % 2 else random.randint(0, most) for _ in range(N)] for _ in "ab")
        r = fold(*run(form, most, k, True, a, b))
        for x in r: x.need(0, X + 2**42)
        assert (value([x.n for x in r]) - value(a) * value(a if form == square else b)) % P == 0
    try: fold(*run(form, most, [0] * 10, True)); raise SystemExit("constants of zero are accepted")
    except AssertionError: pass
    print(f"{name}: ten constants, room {lg(ROOM)}, moved by at most {lg(moved)}; any target is within {lg(radius(w))} of a solution; "
          f"with nine of the ten, within {lg(min(radius(w[:i] + w[i + 1:]) for i in range(10)))} at best")
