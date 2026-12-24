#!/usr/bin/env python3
"""Figures for proofs/serac-key-move.md. Run from code/calc: python3 variants/serac_key_move.py

1. The vector that moves, and the terms of its check and of its masks.
2. A rule of the profile that passes the tests of size on each set of members.
3. What a shift of Gamma_0 does to the test, by integration over the log-ratio, the coin and the gap.
4. One late read of a helper's blocks beside f corrupt places, on values at full size.
5. A repair from a cell that is false in Gamma_0, and then a bare load.
6. A bare load whose mask is read at other points than the stored sharing, in GR(2^17, 8).
7. Counts along a chain.
"""
import random
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb, exp, log2, pi, prod, sqrt

Q = 8380417
P = 330 * 2**17 * Q + 1
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + text)


print("1. The vector")
size = (1280 * 17 + 1280 * 23 + 128 * 49) // 8
check("it has %d bytes with no fill" % size, size == 7184)
eps1 = max(Fraction(ceil(1280 / w), 2**256) + Fraction(1280, Q**11) + Fraction(128, P**6) for w in range(3, 9))
check("log2 eps_1 is at most %.2f for points of 3 to 8 bits" % (log2(eps1.numerator) - log2(eps1.denominator)), eps1 < Fraction(1, 2**242))
refP, refQ = Fraction(2**64 % P, 2**64), Fraction(2**23 - Q, 2**23)
check("a value modulo P is lost with chance under 2^-265, and modulo q under 2^-320", refP**17 < Fraction(1, 2**265) and refQ**33 < Fraction(1, 2**320))
check("128 * 2^-265 + 1280 * 2^-320 is under 2^-257.9", log2(128 * 2.0**-265 + 1280 * 2.0**-320) < -257.9)

print("2. A rule for each f and each number of members")
b, r, r2, beta, stages = 18, 11, 10, 196, 2
worst_open, worst_window, fine, calls = 10**9, 1.0, True, {}
for f in range(1, 9):
    N, T = 3 * f + 1, 2 * f + 1
    n0 = comb(N, f)
    fine &= n0 < 2**23 and n0 * (2**26 - 1) + 8 < P
    n = 1536 // stages
    cut = [x * n // T for x in range(T + 1)]
    for j in range(T):
        opened = sum(cut[x + 1] - cut[x] for x in range(T) if (j - x) % T <= T // 2)
        worst_open = min(worst_open, stages * opened)
    fine &= all(any((j - x) % T <= T // 2 and (l - x) % T <= T // 2 for x in range(T)) for j in range(T) for l in range(T))
    up = ceil(Fraction((f + 1) * 2**(23 - b)) - Fraction(Q, 2**b))
    down = f + 1 + 16
    worst_window = min(worst_window, (Q - up - down - 32 * beta) / Q)
    for M in range(N - f, N + 1):
        kappa = M - 2 * f
        fine &= 1 <= kappa <= min(M - 2 * f, f + 1) and N + kappa <= 256 and T <= M and f + 1 <= M and N - (kappa + 1) >= f
        g1, g2 = M // 2, M - M // 2      # two groups of preparers, by rank; an anchor is a set of kappa inside one of them
        fine &= all(max(a, M - f - a) >= kappa for a in range(M - f - g2, g1 + 1) if 0 <= a <= M - f)
        shapes = [a for a in range(kappa + 2) if max(a, kappa + 1 - a) >= kappa]      # members of a set B in the first group
        held = max(sum(comb(g1 - 1, a - 1) * comb(g2, kappa + 1 - a) for a in shapes if a >= 1), sum(comb(g1, a) * comb(g2 - 1, kappa - a) for a in shapes if a <= kappa))
        calls[N, M] = held * comb(N - kappa - 1, f)      # one call of F for each key that it holds and each seed whose set misses B
check("sizes, points, slots, dealers, anchors in two groups and common blocks pass for f = 1 to 8", fine and 5 <= r <= 13 and 4 <= r2 <= min(r, b + 4))
check("the keys for covers of a working key take a place up to %.0f million calls of F with 25 members, and %.0f million at any size" % (calls[25, 25] / 1e6, max(calls.values()) / 1e6), max(calls.values()) < 2e8)
check("each signer opens %d places or more" % worst_open, worst_open >= 768)
check("the window holds a share %.5f of the residues or more" % worst_window, worst_window > 0.999)

print("3. A shift of Gamma_0, at the scale 480 and a shift of length 650")
k, nu = 480, 650.0
D = k * Q / 2**17
L = 2**17 / (9 * D)
level = 9.05 * 843 / (3 * D)
B = nu / (3 * D)
sigma = sqrt(9 * D * D + 1.7 * D * D + 32 * 1183**2)


def tail(y):
    """The chance that the coin, as a share of the circle, is y or more."""
    if y <= 0:
        return 1.0
    if y <= 0.5:
        return exp(-y * L)
    return exp(-L / 2) * max(0.0, 1 - (y - 0.5) * 2**12)


def passes(start):
    """The chance that start plus the coin lies in [0, 33/64) modulo 1."""
    s = start % 1.0
    return sum(tail(m - s) - tail(m + 33 / 64 - s) for m in (0, 1))


def lean(shift):
    rate = mean = 0.0
    steps, gaps = 1600, 32
    for i in range(steps):
        u = -8 + 16 * (i + 0.5) / steps
        wgt = exp(-u * u / 2) / sqrt(2 * pi) * 16 / steps
        theta = -(2 * (3 * D * u) * nu + nu * nu) / (18 * D * D)
        p = sum(passes((theta - level) / L - (g + 0.5) / gaps / 64 - shift) for g in range(gaps)) / gaps
        rate += wgt * p
        mean += wgt * p * 3 * D * u
    return rate, (mean / rate + nu) / sigma


r0, l0 = lean(0.0)
check("with no shift the test passes with %.3f and the lean is %.5f deviations" % (r0, abs(l0)), abs(l0) < 1e-4 and 0.9 < r0 < 0.93)
none = nu / sigma
print("     with no test the lean is %.4f" % none)
base = 0.5 - level / L
for cells in (-1, 0, 1):
    rate, l = lean(base + cells / 64)
    print("     the edge %+d cells from the mass of the coin: rate %.2f, lean %.2f, %d times that with no test" % (cells, rate, abs(l), round(abs(l) / none)))
rate, l = lean(base)
check("a shift that is fixed once gives a lean over 0.5 at a rate over 0.2", abs(l) > 0.5 and rate > 0.2)
check("49 g is a unit modulo P, so each shift is reached", all((49 * (330 * 2**16 // kk)) % P for kk in (320, 384, 480)))

print("4. One late read of a helper")
ROOT = 1753
PW = [pow(ROOT, 2 * i + 1, Q) for i in range(256)]


def ev(a):
    out = []
    for x in PW:
        s = 0
        for c in reversed(a):
            s = (s * x + c) % Q
        out.append(s)
    return out


def back(v):
    inv = [pow(x, Q - 2, Q) for x in PW]
    cur, out, n1 = list(v), [], pow(256, Q - 2, Q)
    for _ in range(256):
        out.append(sum(cur) * n1 % Q)
        cur = [c * y % Q for c, y in zip(cur, inv)]
    return out


def at_zero(points):
    s = 0
    for x, y in points:
        num = den = 1
        for z, _ in points:
            if z != x:
                num, den = num * -z % Q, den * (x - z) % Q
        s += y * num * pow(den, Q - 2, Q)
    return s % Q


def solve(rows, rhs):
    m = [list(a) + [y] for a, y in zip(rows, rhs)]
    for c in range(5):
        p = next(i for i in range(c, 6) if m[i][c])
        m[c], m[p] = m[p], m[c]
        iv = pow(m[c][c], Q - 2, Q)
        m[c] = [x * iv % Q for x in m[c]]
        for i in range(6):
            if i != c and m[i][c]:
                t = m[i][c]
                m[i] = [(x - t * y) % Q for x, y in zip(m[i], m[c])]
    return [m[i][5] for i in range(5)]


def play(f, read, rng):
    s1 = [[rng.randint(-4, 4) % Q for _ in range(256)] for _ in range(5)]
    s2 = [[rng.randint(-4, 4) % Q for _ in range(256)] for _ in range(6)]
    A = [[[rng.randrange(Q) for _ in range(256)] for _ in range(5)] for _ in range(6)]
    e1, e2 = [ev(a) for a in s1], [ev(a) for a in s2]
    t = [[(sum(A[i][j][x] * e1[j][x] for j in range(5)) + e2[i][x]) % Q for x in range(256)] for i in range(6)]
    c = [0] * 256
    for x in rng.sample(range(256), 49):
        c[x] = rng.choice((1, Q - 1))
    ec = ev(c)
    core = [[[rng.randrange(Q) for _ in range(f + 1)] for _ in range(256)] for _ in range(6)]
    point = lambda poly, x: sum(a * pow(x, d, Q) for d, a in enumerate(poly)) % Q
    cs2 = [back([u * v % Q for u, v in zip(ec, e)]) for e in e2]
    opened = [[(core[i][x][0] - 16 * cs2[i][x]) % Q for x in range(256)] for i in range(6)]
    lines = list(range(1, f + 1)) + ([3 * f + 1] if read else [])
    guess = [[at_zero([(j, point(core[i][x], j)) for j in lines]) for x in range(256)] for i in range(6)]
    i16 = pow(16, Q - 2, Q)
    g2 = [[u * pow(v, Q - 2, Q) % Q for u, v in zip(ev([(guess[i][x] - opened[i][x]) * i16 % Q for x in range(256)]), ec)] for i in range(6)]
    g1 = [solve([[A[i][j][x] for j in range(5)] for i in range(6)], [(t[i][x] - g2[i][x]) % Q for i in range(6)]) for x in range(256)]
    return g2 == e2 and [[g1[x][j] for x in range(256)] for j in range(5)] == e1


rng = random.Random(1)
for f in (1, 3, 8):
    check("f = %d: one opened low part and the read give the key; with the blocks erased they do not" % f, play(f, True, rng) and not play(f, False, rng))

print("5. A false cell, a repair and a load, on Gamma modulo P")


def weights(xs, x0):
    """Lagrange weights at x0 modulo P."""
    return [prod(x0 - z for z in xs if z != x) * pow(prod(x - z for z in xs if z != x), -1, P) % P for x in xs]


def mul6(a, b):
    """A product in F_P[X]/(X^6 - 7)."""
    t = [0] * 11
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i + j] += x * y
    return [(t[i] + 7 * (t[i + 6] if i < 5 else 0)) % P for i in range(6)]


def joined(cell, coin):
    """Comb of a cell: six residues of the blinding value, then 128 values."""
    out, power = list(cell[:6]), coin
    for v in cell[6:]:
        out = [(x + v * y) % P for x, y in zip(out, power)]
        power = mul6(power, coin)
    return out


def repair(f, rng):
    N = 3 * f + 1
    lines = rng.sample(range(1, N + 1), N)
    cheaters, u, honest = lines[:f], lines[f], lines[f + 1:2 * f + 2]      # cheaters and honest are the 2f + 1 new parties, and u is left out
    gamma, want = [rng.randrange(P) for _ in range(128)], rng.randrange(1, P)
    M = []
    for _ in range(134):
        a = [[0] * (f + 1) for _ in range(f + 1)]
        for i in range(f + 1):
            for j in range(i, f + 1):
                a[i][j] = a[j][i] = rng.randrange(P)
        M.append(a)
    cell = lambda x, y: [sum(c * pow(x, i, P) * pow(y, j, P) for i, row in enumerate(a) for j, c in enumerate(row)) % P for a in M]
    offset = [(g - a[0][0]) % P for g, a in zip(gamma, M[6:])]
    sources, signers = [cheaters[0]] + honest[:f], [u] + honest[:f]
    lam, lay = weights(sources, 0), weights(signers, 0)
    cells = {j: cell(j, u) for j in sources}
    cells[cheaters[0]][6] = (cells[cheaters[0]][6] + want * pow(lam[0] * lay[0], -1, P)) % P      # fixed before the coin, and its hash is listed
    coin = [rng.randrange(P) for _ in range(6)]
    passing = [joined(cells[j], coin) == joined(cell(j, u), coin) for j in sources]
    S = {j: [(o + v) % P for o, v in zip(offset, cell(j, 0)[6:])] for j in honest}
    S[u] = [(o + sum(w * cells[j][6 + v] for w, j in zip(lam, sources))) % P for v, o in enumerate(offset)]
    mask = [[rng.randrange(P) for _ in range(f + 1)] for _ in gamma]
    O = {j: [(S[j][v] - sum(c * pow(j, e, P) for e, c in enumerate(mask[v]))) % P for v in range(128)] for j in S}
    star = lambda x: [sum(w * O[j][v] for w, j in zip(weights(signers, x), signers)) % P for v in range(128)]
    signed = f + sum(star(j) == O[j] for j in S)
    moved = [(m[0] + d - g) % P for m, d, g in zip(mask, star(0), gamma)]
    return signed >= 2 * f + 1 and moved == [want] + [0] * 127, passing == [False] + [True] * f


for f in (1, 3, 8):
    plays = [repair(f, rng) for _ in range(3)]
    check("f = %d: with no check ring 2f + 1 sign and Gamma_0 alone moves by the picked value; the check ring refuses this cell and passes the others" % f, all(a and b for a, b in plays))

print("6. Points that change, on one element of s1")
MOD = 2**17


def mul(a, b):
    """A product in Z[z]/(2^17, z^8 + z^4 + z^3 + z + 1)."""
    t = [0] * 15
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i + j] += x * y
    for i in range(14, 7, -1):
        for e in (4, 3, 1, 0):
            t[i - 8 + e] -= t[i]
    return tuple(x % MOD for x in t[:8])


bits = lambda n: tuple((n >> i) & 1 for i in range(8))
plus = lambda a, b, s=1: tuple((x + s * y) % MOD for x, y in zip(a, b))
unit = lambda a: any(x & 1 for x in a)
ZERO, ONE = bits(0), bits(1)


@cache
def inv(a):
    y = ONE
    for _ in range(7):      # a^254, the inverse modulo 2
        y = mul(mul(y, a), mul(y, a))
    for _ in range(5):
        y = mul(y, plus((2,) + (0,) * 7, mul(a, y), -1))
    assert mul(a, y) == ONE
    return y


def basis(x, at, zeros):
    """The value at x of the polynomial with the value 1 at 'at' and these zeros."""
    num = den = ONE
    for z in zeros:
        num, den = mul(num, plus(x, z, -1)), mul(den, plus(at, z, -1))
    return mul(num, inv(den))


def total(terms):
    x = ZERO
    for u, w in terms:
        x = plus(x, mul(u, w))
    return x


def load(f, turn, rng):
    """Gives whether two honest messages show the element, and whether another element gives the same view."""
    N = 3 * f + 1
    draw = lambda: tuple(rng.randrange(MOD) for _ in range(8))
    new = {j: bits(j) for j in range(1, N + 1)}      # points of the mask
    old = {j: bits((j - 1 + turn) % N + 1) for j in new}      # points of the stored sharing
    C = tuple(sorted(rng.sample(sorted(new), f)))
    honest = [j for j in new if j not in C]
    s, piece, delta = draw(), {U: draw() for U in combinations(sorted(new), f)}, draw()
    nodes = [bits(128 + i) for i in range(f)]
    free = [draw() for _ in nodes]
    S = {j: total([(s, basis(old[j], ZERO, nodes))] + [(x, basis(old[j], n, [ZERO] + [m for m in nodes if m != n])) for x, n in zip(free, nodes)]) for j in new}
    phi = {(U, j): basis(new[j], ZERO, [new[e] for e in U]) for U in piece for j in honest if j not in U}
    sent = lambda S, piece: {j: plus(S[j], total((piece[U], phi[U, j]) for U in piece if j not in U), -1) for j in honest}
    O = sent(S, piece)
    # The cheaters read O, their own points and all pieces but that of C.
    a = {j: basis(old[j], ZERO, [old[c] for c in C]) for j in new}
    y = {j: plus(plus(O[j], total((piece[U], phi[U, j]) for U in piece if U != C and j not in U)),
                 total((S[c], basis(old[j], old[c], [ZERO] + [old[e] for e in C if e != c])) for c in C), -1) for j in honest}
    shown = False
    for j, l in combinations(honest, 2):
        det = plus(mul(a[j], phi[C, l]), mul(a[l], phi[C, j]), -1)
        if unit(det):
            shown = mul(plus(mul(y[j], phi[C, l]), mul(y[l], phi[C, j]), -1), inv(det)) == s
            break
    other = {j: plus(S[j], mul(delta, a[j])) for j in new}      # a sharing of s + delta with the same points at C
    return shown, all(other[c] == S[c] for c in C) and sent(other, {**piece, C: plus(piece[C], delta)}) == O


for f in (1, 2, 3):
    check("f = %d: with points turned by one line two messages of a load give the element; with one list a moved element gives the same view" % f,
          all(load(f, 1, rng) == (True, False) and load(f, 0, rng) == (False, True) for _ in range(3)))

print("7. Counts")
places = 25 * 36525 * 86400 / 532
check("a century of terms of nine minutes among 25 has 2^%.1f places, under 2^28" % log2(places), places < 2**28)
check("25 machines at 2^20 attempts a second at each of three places enter 2^%.1f in a century" % log2(75 * 2**20 * 36525 * 86400), 75 * 2**20 * 36525 * 86400 < 2**58)
cells = (places * 75 * 2, places**2 * 2)      # two slots for each sender, on three committees for each key or at all places
check("the century among 25 has 2^%.1f slots for ML-KEM if only neighbours meet and 2^%.1f if any two do" % tuple(map(log2, cells)),
      2**31.1 < cells[0] < 2**34.4 and 2**52.4 < cells[1] < 2**55.3)
kem = [log2(4 * 2.0**-128 * n) for n in cells]
check("4 Q_h 2^-256 on these two counts is 2^%.1f and 2^%.1f at 2^128 calls" % tuple(kem), kem[0] < -91 and kem[1] < -70)
raise SystemExit(1 if bad else 0)
