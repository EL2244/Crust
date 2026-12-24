#!/usr/bin/env python3
"""Operand sizes and operation counts for P-521 in eleven limbs on 52-bit multipliers."""
import random
from fractions import Fraction as Q

P, N, M = 2**521 - 1, 11, 2**64
POS = [379 * f % 521 for f in range(N)]                 # limb f has weight t^f, t = 2^379
W = [min((q - p) % 521 for q in POS if q != p) for p in POS]
ABOVE = [(f + 7) % N for f in range(N)]
BELOW = [(f + 4) % N for f in range(N)]
assert pow(2, 379 * 11, P) == 2 and all((POS[f] + W[f]) % 521 == POS[ABOVE[f]] for f in range(N))
UNIT = [2**w + 2**13 - 1 for w in W]
value = lambda x: sum(v << p for v, p in zip(x, POS)) % P
print("positions", POS)
print("widths   ", W)

# The merge by a multiply-add needs every high sum below 2^w.
column = [sum(UNIT[i] * UNIT[(f - i) % N] * (2 if i > f else 1) for i in range(N)) for f in range(N)]
most = min(Q(2**(52 + W[f]), column[f]) for f in range(N))
print(f"merge by multiply-add: every high sum is below 2^w while the product of the factors' bounds is below {float(most):.3f} units")

# Linear forms in the limbs, as dictionaries.
add = lambda u, v, s=1: {i: c for i in {*u, *v} if (c := u.get(i, 0) + s * v.get(i, 0))}
window = lambda d: {d: 1} if d >= 0 else {d + N: 2}


def leaves(T, v, rows, depth):
    """The pairs (matrix entry, vector entry) that are multiplied."""
    if not depth:
        return [(T(r - j), v[j]) for r in range(rows) for j in range(len(v))]
    h = (max(len(v), rows) + 1) // 2
    d = [add(v[i], v[h + i], -1) if h + i < len(v) else v[i] for i in range(h)]
    return (leaves(T, d, h, depth - 1) + leaves(lambda k: add(T(k), T(k - h)), v[h:], h, depth - 1)
            + leaves(lambda k: add(T(k), T(k + h)), v[:h], rows - h, depth - 1))


show = lambda u: " + ".join(f"{c if c > 1 else ''}a{i}" for i, c in sorted(u.items()))
for depth in (0, 1, 2):
    pairs = leaves(window, [{i: 1} for i in range(N)], N, depth)
    size = lambda u: sum(c * 2**W[i] for i, c in u.items())
    top = max(size(u) for u, _ in pairs)
    which = sorted({show(u) for u, _ in pairs if size(u) == top})
    print(f"{depth} levels: {len(pairs)} limb products; largest matrix entry {Q(top, 2**48)} * 2^48 for limbs of 2^w ({'; '.join(which)}); "
          f"limbs of 3 * 2^w give {Q(3 * top, 2**52)} of 2^52; limbs must stay below {float(Q(2**52, top)):.2f} * 2^w")

# One level at 512 bits: the bias enters through the upper word of a double-word shift by 47.
need = 2**47 + 2**15                                     # the largest limb that is subtracted
assert all(W[f + 6] == 47 and W[BELOW[f]] == 47 for f in range(5))
c = -(-need // 2**17)
print(f"bias by a double-word shift: a multiple of 2^17 that is at least 2^47 + 2^15; the least is 2^47 + 2^{(c * 2**17 - 2**47).bit_length() - 1}")


class Lane:
    """One lane of a vector unit. Counts operations and checks that factors fit 52 bits."""
    def __init__(self): self.n = {}
    def op(self, k, x): self.n[k] = self.n.get(k, 0) + 1; return x % M
    def add(self, x, y): return self.op("add", x + y)
    def sub(self, x, y): return self.op("add", x - y)
    def shl(self, x, s): return self.op("shift", x << s)
    def shr(self, x, s): return self.op("shift", x >> s)
    def mask(self, x, w, more): return self.op("mask", x % 2**w + more)
    def madd(self, half, acc, x, y):
        assert 0 <= x < 2**52 and 0 <= y < 2**52
        return self.op("madd", acc + (x * y >> 52 if half else x * y % 2**52))

    def columns(self, parts, start):
        """Sums of t^shift x y on top of start; a low sum begins with the shifted high sum that belongs to it."""
        twice = {}
        def column(f, half, acc):
            for k, (x, y, shift) in enumerate(parts):
                for i in range(len(x)):
                    for j in range(len(y)):
                        if (i + j + shift) % N == f:
                            if i + j + shift >= N and (k, i) not in twice: twice[k, i] = self.add(x[i], x[i])
                            acc = self.madd(half, acc, twice[k, i] if i + j + shift >= N else x[i], y[j])
            return acc
        hi = [column(f, 1, start[ABOVE[f]] >> 52 - W[f]) for f in range(N)]
        return [column(f, 0, self.shl(hi[BELOW[f]], 52 - W[BELOW[f]])) for f in range(N)]

    def carry(self, v, bias):
        c = [self.shr(v[f], W[f]) for f in range(N)]
        return [self.add(self.mask(v[f], W[f], bias[f] << W[f]), c[BELOW[f]]) for f in range(N)]


def schoolbook(g, a, b, start): return g.columns([(a, b, 0)], start)


def ordinary(g, a, b, start):
    """a = A + t^6 B, b = C + t^6 D:  a b = (1 + t^6) (A C + t^6 B D) - t^6 (A - B) (C - D)."""
    less = lambda x: [g.sub(x[j], x[j + 6]) if j < 5 else x[j] for j in range(6)]
    w = g.columns([(a[:6], b[:6], 0), (a[6:], b[6:], 6)], [0] * N)
    n = g.columns([(less(a), less(b), 6)], [-s % M for s in start])
    return [g.sub(g.add(w[k], w[k - 6] if k >= 6 else g.add(w[k + 5], w[k + 5])), n[k]) for k in range(N)]


BIAS = [1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0]                 # in units of 2^w: limbs 0 to 4 exceed limbs 6 to 10
LIFT = [2**10] * N                                       # keeps every column above zero; a multiple of 32, so that it can start a high sum
START = [(LIFT[f] - BIAS[f] << W[f]) - LIFT[BELOW[f]] for f in range(N)]
assert (value(START) + value([BIAS[f] << W[f] for f in range(N)])) % P == 0
ends = [((BIAS[f] << W[f]) - BIAS[BELOW[f]], (BIAS[f] + 1 << W[f]) + 2**13) for f in range(N)]
random.seed(1)
for name, form in (("schoolbook", schoolbook), ("ordinary Karatsuba, one level", ordinary)):
    for trial in range(2000):
        pick = lambda: [max(0, random.choice(e) if trial % 2 else random.randint(*e)) for e in ends]
        a, b, g = pick(), pick(), Lane()
        r = g.carry(form(g, a, b, START), BIAS)
        assert value(r) == value(a) * value(b) % P and all(lo <= x <= hi for x, (lo, hi) in zip(r, ends))
    print(f"{name}: {sum(g.n.values())} operations {g.n}")


# The transposed form at one level: v = (v0, v1), s = T0 (v0 - v1), and the result is (s + (T0 + T1) v1, -s + (T0 + T2) v0).
# A high sum that begins with -s is not negative at the end: each of its terms is matched by one with factors at least as large.
RAISE = [2**47 + 2**17] * 5 + [0] * 6                    # the bias of v and of the result
low = [(LIFT[f] << W[f]) - LIFT[BELOW[f]] - RAISE[f] for f in range(N)]
assert (value(low) + value(RAISE)) % P == 0
top = [sum(UNIT[(f - j) % N] * (2 if j > f else 1) * (UNIT[j] + RAISE[j]) for j in range(N)) // 2**52 + 6 * (f > 5) for f in range(N)]


def transposed(g, a, v):
    t = {d: a[d] if d >= 0 else g.add(a[d + N], a[d + N]) for d in range(-5, N)}
    u = {e: g.add(t[e], t[e - 6]) if e else g.madd(0, a[0], a[5], 2) for e in range(N)}
    u.update({e - N: g.add(u[e], u[e]) for e in range(7, N)})
    def on(half, acc, M, x):
        for j, y in enumerate(x): acc = [g.madd(half, z, M[k - j], y) for k, z in enumerate(acc)]
        return acc
    d, both = [g.sub(v[j], v[j + 6]) if j < 5 else v[5] for j in range(6)], []
    for half, start in enumerate((low, [0] * N)):
        s = on(half, start[:6], t, d)
        both.append(on(half, s, u, v[6:]) + on(half, [g.sub(start[k] + start[k + 6], s[k]) for k in range(5)], {k: u[k + 6] for k in range(-5, 5)}, v[:6]))
    lo, hi = both
    for f in range(N):
        assert hi[f] <= top[f]
        lo[ABOVE[f]] = g.madd(0, lo[ABOVE[f]], hi[f], 2**(52 - W[f])) if top[f] < 2**W[f] else g.add(lo[ABOVE[f]], g.shl(hi[f], 52 - W[f]))
    c = [g.shr(lo[f], W[f]) + RAISE[ABOVE[f]] for f in range(N)]      # a double-word shift adds the bias
    return [g.add(g.mask(lo[f], W[f], 0), c[BELOW[f]]) for f in range(N)]


for trial in range(2000):
    pick = lambda more: [m + (random.choice((0, 0, q, random.getrandbits(8))) if trial % 2 else random.randint(0, q)) if trial else m + q for m, q in zip(more, UNIT)]
    a, v, g = pick([0] * N), pick(RAISE), Lane()
    r = transposed(g, a, v)
    assert value(r) == value(a) * value(v) % P and all(m <= x <= m + q for x, m, q in zip(r, RAISE, UNIT))
print(f"transposed Karatsuba, one level: {sum(g.n.values())} operations {g.n}; {sum(top[f] < 2**W[f] for f in range(N))} merges by multiply-add")
