#!/usr/bin/env python3
"""Figures and plays of proofs/glaze-lasting-samples-state.md: lost marks, false marks and repeats on samples.
Run: python3 glaze_lasting_samples_state.py   (from code/calc/variants; needs mpmath and numpy; about two minutes)

Logarithms are base 2. Bounds are rounded up, chances of attacks down. Plays run on the true P and Q unless a line says model.
"""
import random
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, floor, log2

import mpmath as mp
import numpy as np

from _lasting_samples import C, P, Q
from lasting_pool_rows import weights, width

mp.mp.prec = 300
L2 = lambda x: float(mp.log(x, 2))
two = lambda x: mp.mpf(2) ** x
up = lambda x: ceil(round(x * 10, 6)) / 10
down = lambda x: floor(round(x * 10, 6)) / 10
rng, bad = random.Random(1), []


def hold(what, ok, shown=""):
    bad.append(not ok)
    print("ok  " if ok else "FAIL", what, shown)


# 1. Lost marks
def pair(F, sharp=True):
    """Lemma 1: the chance of the first stop on digits for one pair. a, b, e count known columns among 12-19, 0-7 and 8-11."""
    out = two(-100)
    for a in range(9):
        for b in range(9):
            for e in range(5):
                i = a + b + e
                if i <= F:
                    linear = two(-131 + 11 * (e + min(a, b))) if sharp else two(11 * i - 131.99)
                    out += comb(8, a) * comb(8, b) * comb(4, e) * (two(-5 * (20 - i)) + (F + 1) * min(1, max(linear, two(7 - 11 * (20 - i)))))
    return out


sweep = lambda F: sum(comb(20, i) * (1 - two(-11)) ** i * two(-11 * (20 - i)) for i in range(F + 1))
to64 = lambda F: sum(comb(20, i) * (mp.mpf(31) / 32) ** i * two(-5 * (20 - i)) for i in range(F + 1))
digit = lambda x, c: (x >> 11 * c) & 2047


def residue(F):
    """Proposition 4 (c): columns 11, 10 and pairs (c, 12 + c) are swept, then a residue r is guessed. Returns log2 of the chance, after a test of points."""
    b = max(0, min(8, (F - 2) // 2))
    I = [11, 10][:min(F, 2)] + list(range(b)) + list(range(12, 12 + b))
    low_bit, m = 132 - 11 * min(F, 2), 2 ** (11 * b)
    for _ in range(50):
        x0 = rng.randrange(2 ** 220)
        k0, low = (x0 >> 132) % m, x0 % m
        top = ((x0 % 2 ** 132) >> low_bit << low_bit) + 2 ** low_bit - 1 if F else Q - 1
        y = top - (top - 10239 * k0 - low) % m                  # the low word at k is y - 10,239 k
        ks = [k0, 2 ** 88 - m + k0] + [k0 + m * rng.randrange(2 ** 88 // m) for _ in range(20)]
        for k in ks:
            x = (k << 132) + y - 10239 * k
            assert 0 <= x < 2 ** 220 and x % Q == y % Q and all(digit(x, c) == digit(x0, c) for c in I)
    return 88 - 11 * b - 11 * (20 - len(I))


@lru_cache(None)
def four(n, F, left):
    """Proposition 4 (d): sweeps that may stop s steps early, while the product of the numbers s stays at most 4."""
    return mp.mpf(1) if n == 0 else max(mp.mpf(s) / 2048 * four(n - 1, F, left // s) + ((1 - mp.mpf(s) / 2048) * four(n - 1, F - 1, left) if F else 0) for s in range(1, left + 1))


PAIRS = 9 * 16
print("1. F | a pair: Lemma 1; with all points of a claim in one slice | all pairs at 17 of 25: one set-up; cap | sweeps to 64 digits | attacks: all digits; a residue; four points")
for F in (0, 1, 2, 4, 8, 12, 13, 14, 15, 16, 19, 20):
    p = two(-100) if F == 0 else pair(F)
    print(F, "|", up(L2(p)), ";", up(L2(pair(F, False))), "|", up(L2(PAIRS * p)), ";", up(L2(PAIRS * p * 2 ** 10)), "|", down(L2(to64(F))), "|", down(L2(sweep(F))), ";", residue(F), ";", down(L2(four(20, F, 4))))
hold("no attack passes the bound for a pair, and sweeps to 64 digits lie within one bit of it up to F = 12:",
     all(max(sweep(F), two(residue(F)), four(20, F, 4), to64(F)) <= pair(F) for F in range(21)) and all(L2(pair(F) / to64(F)) < 1 for F in range(1, 13)),
     round(max(L2(pair(F) / to64(F)) for F in range(1, 13)), 2))
kmul = lambda a, b: [(sum(a[i] * b[n - i] for i in range(n + 1)) + 2 * sum(a[i] * b[n + 5 - i] for i in range(n + 1, 5))) % P for n in range(5)]
kadd = lambda a, b, s=1: [(x + s * y) % P for x, y in zip(a, b)]
join = lambda d: [sum(d[4 * i + j] << 11 * j for j in range(4)) % P for i in range(5)]


def false_proof():
    """A witness with F_4 not zero, and U_0 to U_3 picked so that the check holds at four joined digits."""
    d, c = [rng.randrange(-1024, 1024) for _ in range(20)], rng.randrange(20)
    xs = rng.sample(range(-1024, 1024), 5)
    at = [join(d[:c] + [x] + d[c + 1:]) for x in xs]
    rnd = lambda n: [[rng.randrange(P) for _ in range(5)] for _ in range(n)]
    F, M, mu, zero = rnd(5), rnd(3), rnd(3), [0] * 5
    poly = [F[4]]
    for r in at[:4]:
        poly = [kadd(a, b, -1) for a, b in zip([zero] + poly, [kmul(r, x) for x in poly] + [zero])]
    U = [kadd(kadd(kadd(F[e], M[e] if e < 3 else zero), mu[e - 1] if e else zero), poly[e], -1) for e in range(4)]

    def solved(D):
        pw, v = [[1, 0, 0, 0, 0]], zero
        for _ in range(4):
            pw.append(kmul(pw[-1], D))
        for e in range(5):
            v = kadd(v, kmul(F[e], pw[e]))
        for t in range(3):
            v = kadd(kadd(v, kmul(kadd(M[t], kmul(D, mu[t])), pw[t])), kmul(U[t + 1], pw[t + 1]), -1)
        return v
    return all(solved(r) == U[0] for r in at[:4]) and solved(at[4]) != U[0]


passed = sum(false_proof() for _ in range(100))
hold("a false proof passes at four chosen points; control, not at a fifth:", passed == 100, "%d of 100 trials" % passed)
ROWS = {"no lever": (48, 3), "A": (47, 8), "B": (57, 8), "C": (67, 8), "A'": (70, 8), "B'": (85, 8), "C'": (99, 8)}
print("pools whose last chunk at Upload holds a place outside the groups:", [(k, g) for k, (m, h) in ROWS.items() for g in range(1, 65) if (m + h + 10 * g - 1) // 28 * 28 < m + h])
void = lambda n: next(F for F in range(1, 21) if n * pair(F) >= 1)
print("void from F =", void(PAIRS), "after one set-up and", void(PAIRS << 10), "at the cap; with the coarser count", next(F for F in range(1, 21) if PAIRS * pair(F, False) >= 1))
top = (2 ** 220 - 1) // Q
hold("k runs over 0 .. 2^88, and 10,239 k stays under 2^132:", top == 2 ** 88 and Q == 2 ** 132 - 10239 and 10239 * top < 2 ** 132, "log2 of the largest k %.1f, and of 10,239 times it %.1f" % (log2(top), log2(10239 * top)))
B, N, QM = 3, 8, 2 ** 15 - 5           # model: eight digits of three bits; columns 5-7 on top, 0-2 low, 3-4 between
worst, tight = 0, 0
for r in range(0, QM, 97):
    xs = np.arange(r, 2 ** (B * N), QM)
    digs = np.stack([(xs >> B * c) & 7 for c in range(N)], 1)
    for i in range(1, 5):
        for I in combinations(range(N), i):
            most = np.unique(digs[:, I].dot(8 ** np.arange(i)), return_counts=True)[1].max()
            a, b = sum(c >= 5 for c in I), sum(c <= 2 for c in I)
            worst = max(worst, most / 2 ** (10 - B * max(a, b)))
            if I == (4,):
                tight = max(tight, most)
hold("model: points of a false claim in a slice, over the bound of Lemma 1:", worst <= 1, "%.2f; control, the column under the top ones alone keeps %d of 513 points" % (worst, tight))
K2 = mp.binomial(2047 * 20, 2) / 63
proof = K2 * mp.mpf(P) ** -5 + two(-195.9) + mp.mpf(P) ** -5 + two(-240)
hold("errors of a proof for a hash call, under 2^-194.8:", proof < two(-194.8), round(L2(proof), 2))
hold("with hashed projections, under 2^-193.0:", proof + two(-193.5) < two(-193.0), round(L2(proof + two(-193.5)), 2))
test = 31 * K2 * mp.mpf(Q) ** -2
hold("tossed column tests of a run, under 2^-235:", test < two(-235), round(L2(test), 2))
rooms = (two(-132.6) + 1 / mp.mpf(Q) + test, two(-128.6) + 1 / mp.mpf(Q) + test, two(-194.2) + test + two(-319))
hold("error of a run at the printed constants and in classes A to C, and of a hash call in classes with a dash, under 2^-131.2, 2^-128.4 and 2^-193.5:",
     all(x < two(y) for x, y in zip(rooms, (-131.2, -128.4, -193.5))), [round(L2(x), 2) for x in rooms])
lam = two(96 - 129)
print("     salts of 16 bytes at 2^48 writes: log2 of m lambda, m lambda^2 / 2, m lambda^3 / 6; digits at the cap, F = 2 and 4:",
      [up(L2(x)) for x in (9 * lam, 9 * lam ** 2 / 2, 9 * lam ** 3 / 6, 9 * lam * PAIRS * 2 ** 10 * pair(2), 9 * lam ** 2 / 2 * PAIRS * 2 ** 10 * pair(4))])

# 2. One verdict tells the side of a digit
Q2, STEP, X = P * Q, P // 256, P // 2064
shifts = [STEP * (97 * t % 256) for t in range(256)]


def edge(lt, at):
    """A counter and a noise 0 < x <= X that put the one step of the key at the digit at, or None."""
    for t, s in enumerate(shifts):
        a = (lt + s) % P
        lo, hi = (-(-(P - a) // at), (P - a - 1) // (at - 1) if at > 1 else X) if at > 0 else (a // (1 - at) + 1, a // -at if at else X)
        if max(lo, 1) <= min(hi, X):
            return t, max(lo, 1)


def play(at):
    tries, os_, lts = 0, rng.randrange(Q2), None
    while True:
        tries += 1
        lts = [rng.randrange(Q2) for _ in range(20)]
        got = edge(lts[0] % P, at)
        if got:
            break
    t, x = got
    w = -(x + os_ - 2 ** 27) * pow(P, -1, 2 ** 28) % 2 ** 28 + 2 ** 28 * rng.randrange(2 ** 100)
    centre = (os_ + P * w + x) % Q2
    if (centre - 2 ** 27) % 2 ** 28:        # the sum wrapped at Q2: take w below the wrap
        w = -(x + os_ - Q2 - 2 ** 27) * pow(P, -1, 2 ** 28) % 2 ** 28 + 2 ** 28 * (-(-(Q2 - os_) // (P << 28)))
        centre = (os_ + P * w + x) % Q2
    key = lambda c, s, d: ((d * centre - (d * os_ - lts[c]) + s) % Q2 // P - d * w) % Q
    calm = [next(s for s in shifts if 1024 * x <= (l + s) % P < P - 1023 * x) for l in lts[1:]]
    ends = all(key(c + 1, s, -1024) == key(c + 1, s, 1023) == key(c + 1, s, 0) for c, s in enumerate(calm))
    low = key(0, shifts[t], -1024)
    side = all(key(0, shifts[t], d) == (low + (d >= at)) % Q for d in {-1024, max(at - 1, -1024), at, min(at + 1, 1023), 1023})
    return tries, ends and side and (centre - 2 ** 27) % 2 ** 28 == 0 and w < Q


runs = {at: [play(at) for _ in range(500 if at in (0, 1) else 20 if -8 < at < 9 else 1)] for at in range(-1023, 1024)}
hold("2. each threshold has its sample and counters, and all other columns stay still:", all(ok for v in runs.values() for _, ok in v),
     "%d of %d plays over %d thresholds" % (sum(ok for v in runs.values() for _, ok in v), sum(map(len, runs.values())), len(runs)))
hold("one label serves each threshold outside -7 .. 8; mean of trial nonces at 0 and 1 (bound 8.1):", all(v[0][0] == 1 for at, v in runs.items() if not -8 < at < 9) and P / (256 * X) < 8.1,
     [round(sum(t for t, _ in runs[a]) / 500, 1) for a in (0, 1)])
print("halves: 220 verdicts, 110 failures in the mean; single steps: %.1f verdicts and %.2f failures in the mean" % (20 * (sum(range(1, 2048)) + 2047) / 2048, 20 * 2047 / 2048))
CLASS = dict(A=(59, (19, 43 * 2 ** 45), (45, 197 * 2 ** 114), 47), B=(60, (18, 75 * 2 ** 42), (44, 43 * 2 ** 116), 57), C=(60, (18, 99 * 2 ** 40), (44, 33 * 2 ** 116), 67))
DASH = {"A'": CLASS["A"][:2] + ((45, 181 * 2 ** 114), 70), "B'": CLASS["B"][:2] + ((44, 165 * 2 ** 114), 85), "C'": CLASS["C"][:2] + ((44, 2 ** 121), 99)}
for name, (cut, nz, pm, rows) in {**CLASS, **DASH}.items():
    ph = mp.sqrt(width(nz) ** 2 + two(2 * cut) / 12)
    rest = 2 * ph * two(cut) / mp.sqrt(12) * 16
    total = Q / mp.sqrt(width(pm) ** 2 + rest ** 2 + mp.mpf(Q) ** 2 / (3 * 64 ** 2))
    hold("class %s, 17 signers: Q over the deviation of mask, grid and rounding, above the 48.5 of the play on Decode:" % name, total > 1 / mp.sqrt(1 / mp.mpf(100) ** 2 + 1 / mp.mpf(3 * 32 ** 2)), round(float(total), 1))

# 3. False marks and honest ends
WD, S_ER, S_DT, CE = C["W"], width(C["e"]), width(C["y"]), dict(P=Q, Q=P)


def miss(p, d):
    var = S_DT ** 2 + d * d * S_ER ** 2
    lam_, half = var / WD, two(C["cut"][p] - 1)
    run = lambda g: half if g == 0 else min(half, 1 / -mp.expm1(-g / lam_))
    return mp.mpf("2.001") * mp.e ** (-mp.mpf(WD) ** 2 / 2 / var) * (1 / (2 * half) + 1 / mp.mpf(CE[p])) * (run(1024 + d) + run(1024 - d))


PI = {p: sum(miss(p, d) for d in range(-1024, 1024)) / 2048 for p in "PQ"}
hold("3. a missed key in the mean over digits, under 2^-76.7 and 2^-71.4:", PI["P"] < two(-76.7) and PI["Q"] < two(-71.4), [round(L2(PI[p]), 2) for p in "PQ"])
PI = dict(P=two(-76.7), Q=two(-71.4))
tag = width(C["leaf"]) * mp.sqrt(32 ** 2 * sum((x - 32) ** 2 for x in range(64)) + sum(x * x for x in range(32)))
long_ = 2 * mp.mpf("1.0005") * 20 * 9984 * mp.e ** (-((two(23) - two(18)) / tag) ** 2 / 2)
hold("a long tag passes 2^23 - 2^18 in a set-up of a pair, under 2^-102:", long_ < two(-102), round(L2(long_), 2))
print("pool | places at Upload | all pairs of a session; all proofs of a call | one party and 24 partners at 2^32 starts; all 25 parties; log2 of the starts that void the first")
for name, s, places, calls in (("row 142, priced, no lever", 17, 48 + 3 + 20, 2), ("row 142, priced, class A", 17, 47 + 8 + 20, 2), ("25 signers at the caps, no lever", 25, 691, 64),
                               ("25 signers at the caps, class C'", 25, 747, 64), ("32 signers at the caps, class C'", 32, 747, 64)):
    one = lambda n, p: mp.mpf("1.007") * 20 * n * PI[p]
    life = 24 * (one(2 ** 10 * 8207 + 2 ** 32 * places, "Q") + one(2 ** 32 * calls * 577, "P") + two(10 - 102))
    print(name, "|", places, "|", up(L2(s * (s - 1) * one(places, "Q"))), ";", up(L2(s * min(s - 1, 16 if s < 32 else 31) * one(577, "P"))), "|", up(L2(life)), ";", up(L2(25 * life)), ";", down(32 - L2(life)))
hold("the places of one set-up, for a pair, under 2^-54:", mp.mpf("1.007") * 20 * 8207 * PI["Q"] < two(-54), round(L2(mp.mpf("1.007") * 20 * 8207 * PI["Q"]), 2))
leaf = mp.sqrt(64 * width(C["leaf"]) ** 2 + width(C["s"]) ** 2)
diff = 25 * 24 * 20 * 9984 * 2 * mp.mpf("2.001") / 2 * (mp.e ** (-(two(13) / leaf) ** 2 / 2) + mp.e ** (-(two(13) / mp.sqrt(32 * width(C["leaf"]) ** 2 + width(C["s"]) ** 2)) ** 2 / 2))
hold("a difference passes 14 bits among 25, by the subgaussian tail, under 2^-15:", diff < two(-15), round(L2(diff), 2))
mg, near = WD + 1024 * 2 ** 27, lambda n: min(min((97 * (a - b)) % 256, (97 * (b - a)) % 256) for a in range(n) for b in range(a))
hold("modulo Q a place bars shifts under 6 steps apart, and the first 29 lie 6 or more apart; bytes of counters in a set-up; control, the first 40:",
     2 * mg <= 6 * (P // 256) and near(29) >= 6 and near(40) < 6, (294 * 20 * 29 // 8, near(29), near(40)))
hold("20 R_s^2 at the cap, in bits; 2^12 dropped trials at 2.31 trials in the mean, under 2^-3000:", 4096 * log2(1 - 1 / 2.31) < -3000, (round(log2(20) + 20, 1), round(4096 * log2(1 - 1 / 2.31))))

# 4. Repeats
mu = 1 / (32 * mp.sqrt(2 * mp.pi)) * (1 + two(-20))
rank = mp.mpf("2.1") * (2 * mu) ** 23 * mp.mpf("2.4") ** 7
hold("4. seven differences of 59 rows miss the rank 391 with under 2^-112:", rank < two(-112), round(L2(rank), 2))
er = 155 * (sum(weights(6)) + 70400)
hold("a sample less [os] reads its value: 2^27 + er < P / 2; a difference of two samples at P: 2^117 + 2 er < Q / 2:", 2 ** 27 + er < P // 2 and 2 ** 117 + 2 * er < Q // 2, round(log2(er), 1))


def solve(A, b, p):
    A = np.array([[int(v) % p for v in r] + [int(y) % p] for r, y in zip(A, b)], dtype=object if p >> 31 else np.int64)
    row, n = 0, A.shape[1] - 1
    for c in range(n):
        k = next((i for i in range(row, len(A)) if A[i, c]), None)
        if k is None:
            continue
        A[[row, k]] = A[[k, row]]
        A[row] = A[row] * pow(int(A[row, c]), -1, p) % p
        f = A[:, c].copy()
        f[row] = 0
        A[:, c:] = (A[:, c:] - np.outer(f, A[row, c:])) % p
        row += 1
        if row == len(A):
            break
    return row, A[:row, -1]


def proofs(k):
    g = np.random.default_rng(2)
    x = np.array([int(v) for v in g.normal(0, 200, 391)], dtype=object)
    mask = [rng.randrange(Q2) for _ in range(60)]
    sample = lambda i, w: ((mask[i] + Q * (w % P) + int(g.normal(0, 945827))) % Q2) >> 117
    runs_ = []
    for _ in range(k):
        G, y, e = np.rint(g.normal(0, 32, (59, 391))).astype(int).astype(object), [int(v) for v in g.normal(0, 3427648, 59)], rng.choice((1, -1))
        runs_.append((G, np.array(y, dtype=object) + e * G.dot(x), [sample(i, w) for i, w in enumerate(y + [e])]))
    cen = lambda v, m: (v + m // 2) % m - m // 2
    read = lambda a, b: [cen((((u - v) << 117) % Q2 + Q // 2) // Q, P) for u, v in zip(a, b)]
    ds = [read(runs_[0][2], r[2]) for r in runs_[1:]]
    e0 = next((d[59] // 2 for d in ds if d[59]), 1)
    A = np.concatenate([e0 * runs_[0][0] - (e0 - d[59]) * r[0] for d, r in zip(ds, runs_[1:])])
    b = np.concatenate([runs_[0][1] - r[1] - np.array(d[:59], dtype=object) for d, r in zip(ds, runs_[1:])])
    got, sol = solve(A, b, P)
    return got, got == 391 and [cen(v, P) for v in sol] in (list(x), list(-x))


hold("eight proofs on one leaf give all 391 values from listed bytes; control, seven reach the rank:", proofs(8)[1], proofs(7)[0])
for name, g_ in (("no lever, 18 groups", 18), ("class B, 24 groups", 24), ("class C, 64 groups", 64)):
    print("Check,", name, "| runs on one pool for 8,192 equations:", 2 + ceil(8192 / (5 * g_)))
print("Check on priced pools of two groups, three names:", ceil(8192 / 10) + 6, "| hashed weights, runs that fix the claims' vector:", {k: 1 + ceil((v[3] + 3) / 3) for k, v in CLASS.items()},
      "| hashed projections, repeats for 2,816 and 8,192 coefficients:", ceil(2816 / 70), ceil(8192 / 85), ceil(8192 / 99))
print("class A', runs that fix y - G ax:", ceil((70 + 6) / 3),
      "| another quotient moves X by under 2^%.1f, and six top bits of a uniform X with under 2^%.1f" % (log2(512 * 10239 * 31) + 59.3, log2(512 * 10239 * 31) + 59.3 + 7 - 132))


def check_model(k, n=64, r=8, groups=4, p=7681, q=2 ** 31 - 1):
    """Degree 64, rank 8: weights on the slots of a group and of one coin, lifted from p and read modulo q; unknown pads under a new beta in each run."""
    g = np.random.default_rng(3)
    root = next(z for z in (pow(a, (p - 1) // (2 * n), p) for a in range(2, 99)) if pow(z, n, p) == p - 1)
    V = np.array([[pow(root, (2 * s + 1) * j, p) for j in range(n)] for s in range(n)])
    mul = lambda a: np.array([[a[i - j] if i >= j else -a[n + i - j] for j in range(n)] for i in range(n)]) % q
    A = [np.concatenate([mul(g.integers(0, q, n)) for _ in range(r)], 1) for _ in range(r)]
    comp = np.eye(5, k=-1, dtype=object)
    comp[:, 4] = [3, 1, 0, 0, 0]
    power = [np.eye(5, dtype=object)]
    for _ in range(4):
        power.append(power[-1].dot(comp) % q)
    coins, rows = (n * r - 20 * groups) // 4, []
    for run in range(k):
        for j in range(groups):
            coin, beta = (run * groups + j) % coins, sum(int(c) * m for c, m in zip(g.integers(0, q, 5), power)) % q
            slots = list(range(4 * coin, 4 * coin + 4)) + list(range(4 * coins + 20 * j, 4 * coins + 20 * j + 20))
            for lane in range(5):
                w = np.zeros(n * r, dtype=np.int64)
                w[slots] = g.integers(0, p, len(slots))
                lin = sum(((w[n * s:n * s + n].dot(V) % p).astype(object).dot(A[s].astype(object))) for s in range(r)) % q
                pads = [0] * (10 * groups)
                pads[10 * j + lane], pads[10 * j + 5:10 * j + 10] = 1, list(beta[lane])
                rows.append(list(lin) + pads)
    return solve(rows, [0] * len(rows), q)[0]


hold("model at degree 64 and rank 8, four groups: 28 runs fix share and pads (552 unknowns); control, 27 runs:", check_model(28) == 552, check_model(27))
for name, (cut, nz, pm, rows) in CLASS.items():
    bound, cb = 155 * (sum(weights(nz[0])) + nz[1]) + 2 ** (cut - 1) + 2 ** 18, 5
    gain, need = 2 ** (cb - 1) - 1, 0
    while bound >= gain ** need // 2:
        need += 1
    good = True
    for _ in range(200):
        ph, base = rng.randrange(-bound, bound), rng.randrange(Q)
        mid, half = 0, bound
        for _ in range(need):
            m = min(gain * Q // (2 ** (cb + cut + 1) * half), 2 ** (132 - cut) - 1)
            seen = ((((base + 2 ** (cut + 1) * m * ph) % Q << cb) // Q - (base << cb) // Q) * Q >> cb) - 2 ** (cut + 1) * m * mid
            seen = (seen + Q // 2) % Q - Q // 2
            mid, half = mid + (2 * seen + 2 ** (cut + 1) * m) // (2 ** (cut + 2) * m), max(Q // (2 ** (cb + cut + 1) * m) + 2, 1)
            if Q < 2 ** (cb + cut) * m:
                break
        good &= mid == ph
    hold("class %s, the only honest signer of 17: log2 of the bound on a phase, and further runs that read it from the top bits:" % name, good, (round(log2(bound), 1), need))
print("all checks pass" if not any(bad) else "a check fails")
