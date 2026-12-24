"""One lasting key of the engine over modules, with each of its four rules dropped (proofs/moulin-engine-modules.md, section 9).

Run: python3 attacks-moulin-modules-lasting.py   (about four minutes)

Real: the moduli p0 to p3 and P, the noise of samples, the rounding of products, challenges and the width of masks. The rank and the degree are small, as each line says, so the instances hide nothing but show the algebra exactly.
The adversary holds the shares of all parties but one in parts 1 and 4, and no share in part 2. Checks and proofs are not modelled, so the controls of part 1 send true sums.
1. No check before Multiply: false sums of samples make the rounded products of k squares show s_j / 2^r modulo 1. At rank 64 one such reading takes one ciphertext of 64 samples.
2. One common string in two sessions: the difference of two samples is that of their phases, and with both opened squares it gives both sources.
3. No share of zero on the stored shares, and more than T - |C| honest signers, for the set C of all cheaters: a public combination of their samples cancels the key and shows this combination of the phases. If a weight passes 2^51, a phase follows, and so the key.
4. A response on the lasting key under a mask from Chain(3): passing sessions average the mask away. The response less the known parts reads a small value.
"""
import cmath
import functools
import math
import random
from fractions import Fraction

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, WHOLE

p0, p1, p2, p3 = 2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103
Q1 = p0 * p1 * p2 * p3
rnd, OVER_P = random.Random(11), pow(P, -1, Q1)
add = lambda *xs: [sum(t) for t in zip(*xs)]
neg = lambda x: [-a for a in x]
centre = lambda v, m: (v + m // 2) % m - m // 2
near = lambda x, y: [a + centre(b - a, P) for a, b in zip(x, y)]
gauss = lambda d, w: [round(rnd.gauss(0, 1) * 2**20) * w // 2**20 for _ in range(d)]
uniform = lambda d, m: [rnd.randrange(m) for _ in range(d)]


def mul(x, y):
    d, out = len(x), [0] * len(x)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[(i + j) % d] += a * b * (1 if i + j < d else -1)
    return out


def inner(a, x):
    return [v % Q1 for v in add(*map(mul, a, x))]


def solve(rows, right, p):
    A = [[v % p for v in r] + [b % p] for r, b in zip(rows, right)]
    for c in range(len(A)):
        k = next(r for r in range(c, len(A)) if A[r][c])
        A[c], A[k] = A[k], A[c]
        A[c] = [v * pow(A[c][c], -1, p) % p for v in A[c]]
        A = [r if r is A[c] else [(u - r[c] * v) % p for u, v in zip(r, A[c])] for r in A]
    return [r[-1] for r in A]


def shifts(vectors, j, c, d):
    """Elements D_i, each 0 modulo p0, with the sum of D_i A_i equal to c P at entry j and 0 elsewhere."""
    k, unit = len(vectors), [[int(u == v) for u in range(d)] for v in range(d)]
    rows = list(zip(*[[x for e in range(k) for x in mul(unit[v], vectors[i][e])] for i in range(k) for v in range(d)]))
    right, out = [c * P * (e == j and u == 0) for e in range(k) for u in range(d)], [0] * (k * d)
    for p in (p1, p2, p3):
        out = [(s + Q1 // p * pow(Q1 // p, -1, p) * v) % Q1 for s, v in zip(out, solve(rows, right, p))]
    return [out[i * d:(i + 1) * d] for i in range(k)]


def ds(ct, cu, a, b, x, y):
    return [(-u - v) % Q1 for u, v in zip(add(mul(ct, inner(b, x)), mul(cu, inner(a, x))), inner(a, [inner(r, b) for r in y]))]


def sample(a, share, d):
    noise = gauss(d, int(7.66 * P))
    u = [(v + e) % Q1 for v, e in zip(inner(a, share), noise)]
    return [(v - centre(v, p0)) % Q1 for v in u], [e - centre(v, p0) for e, v in zip(noise, u)]


def key_of(k, d):
    """The key as a sum of 25 small values, and the shares of it and of minus its square at the honest party and at the others."""
    s, others = [[sum(round(rnd.gauss(0, 4.2)) for _ in range(25)) for _ in range(d)] for _ in range(k)], [uniform(d, Q1) for _ in range(k)]
    own, square, rest = [add(x, neg(y)) for x, y in zip(s, others)], [[0] * k for _ in range(k)], [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            rest[i][j] = rest[j][i] = uniform(d, Q1)
            square[i][j] = square[j][i] = neg(add(mul(s[i], s[j]), rest[i][j]))
    return s, own, others, square, rest


def reading(k, d, bits, key, j, r, false):
    """k squares in one run of the honest party, each under a uniform mask modulo P. The sum of its messages, less what the adversary knows, is s_j / 2^r modulo 1."""
    _, own, others, square, rest = key
    vectors, total = [[uniform(d, Q1) for _ in range(k)] for _ in range(k)], [0] * d
    moved = [[v * pow(2, -1, Q1) % Q1 for v in D] for D in shifts(vectors, j, p0 * round(Q1 / (P * 2**r * p0)), d)] if false else [[0] * d] * k
    for a, D in zip(vectors, moved):
        (mine, ph), (theirs, pc) = sample(a, own, d), sample(a, others, d)
        ct, ow = add(mine, theirs, D), mul(ph, ph)
        sent = [(2 * 2**bits * (v * OVER_P % Q1) + Q1) // (2 * Q1) % 2**bits for v in add(ds(ct, ct, a, a, own, square), neg(ow), near(gauss(d, 2**126), add(ow, uniform(d, P))))]
        known = add(neg(ds(ct, ct, a, a, others, rest)), neg(mul(ct, ct)), mul(add(pc, D), add(pc, D)), mul([2 * v for v in D], add(mine, inner(a, others))))
        total = [t + x * Q1 - 2**bits * (v * OVER_P % Q1) for t, x, v in zip(total, sent, known)]
    return [-t * P % (Q1 * 2**bits) / (Q1 * 2**bits) for t in total]


def early(k, d, entries, times, false, bits=48):
    """Reads eight bits of each coefficient, from the lowest, by the mean of several readings on the circle. Messages have 48 bits, as at 17 signers."""
    rnd.seed(1000 * k + times)
    key, right = key_of(k, d), 0
    for j in entries:
        v = [0] * d
        for r in range(1, 9):
            mean = add(*[[cmath.exp(2j * math.pi * (x - u / 2**r)) for x, u in zip(reading(k, d, bits, key, j, r, false), v)] for _ in range(times)])
            v = [u + 2**(r - 1) * (z.real < 0) for u, z in zip(v, mean)]
        right += sum(centre(u, 256) == x for u, x in zip(v, key[0][j]))
    return right == len(entries) * d, "%d of %d coefficients" % (right, len(entries) * d)


def slots(x):
    root = pow(7, (P - 1) // (2 * len(x)), P)
    return [sum(a * pow(root, (2 * s + 1) * i, P) for i, a in enumerate(x)) % P for s in range(len(x))]


def one_string(fresh, k=4, d=16):
    s, a = key_of(k, d)[0], [uniform(d, Q1) for _ in range(k)]
    (c1, x), (c2, y) = sample(a, s, d), sample([uniform(d, Q1) for _ in range(k)] if fresh else a, s, d)
    gap = slots([centre(u - v, Q1) for u, v in zip(c1, c2)])
    right = sum((u * u - v * v + w * w) * pow(2 * w, -1, P) % P == u for u, v, w in zip(slots(x), slots(y), gap))
    return right == d, "%d of %d" % (right, d)


def no_pads(padded, k=4, d=16):
    """2 of 3 with all three signing. The weighted shares L_i f(i) have 1, 2 and 3 as a relation."""
    s, slope, a, z = key_of(k, d)[0], [uniform(d, Q1) for _ in range(k)], [uniform(d, Q1) for _ in range(k)], [[uniform(d, Q1) for _ in range(k)] for _ in range(3)]
    pad = {1: list(map(add, z[0], z[1])), 2: [add(neg(u), v) for u, v in zip(z[0], z[2])], 3: [neg(add(u, v)) for u, v in zip(z[1], z[2])]}
    out = {i: sample(a, [[(w * (u + i * v) + padded * e) % Q1 for u, v, e in zip(*row)] for row in zip(s, slope, pad[i])], d) for i, w in ((1, 3), (2, -3), (3, 1))}
    right = sum(centre(u + 2 * v + 3 * w, Q1) == x + 2 * y + 3 * t for u, v, w, x, y, t in zip(*(out[i][0] for i in out), *(out[i][1] for i in out)))
    return right == d, "%d of %d" % (right, d)


def weights(honest, idle):
    """The factors of the key in the weighted shares of the honest signers beside T - 1 cheaters, of whom those in idle do not sign, as coprime integers over one denominator."""
    w = {i: math.prod(Fraction(h, h - i) for h in honest if h != i) * math.prod(Fraction(c - i, c) for c in idle) for i in honest}
    scale = Fraction(math.lcm(*(x.denominator for x in w.values())), math.gcd(*(x.numerator for x in w.values())))
    return {i: int(x * scale) for i, x in w.items()}, scale


def large_weights(padded, T, n, honest, idle=(), k=4, d=16):
    """T - 1 cheaters and several honest signers. A weighted honest share is c_i sk / scale plus a known term. So c_j x_i - c_i x_j is c_j ph_i - c_i ph_j over the integers, which gives ph_i modulo c_i."""
    s, corrupt = key_of(k, d)[0], [i for i in range(1, n + 1) if i not in honest][:T - 1]
    flat, line = sum(s, []), [uniform(k * d, Q1) for _ in range(T - 1)]
    share = lambda i: [functools.reduce(lambda acc, c: (acc + c) * i % Q1, column[::-1], 0) + v for v, column in zip(flat, zip(*line))]
    lag = lambda xs, i, at: math.prod((at - x) * pow(i - x, -1, Q1) for x in xs if x != i) % Q1
    held, (c, scale), S = {j: share(j) for j in corrupt}, weights(honest, idle), sorted({*honest, *corrupt} - {*idle})
    cut = lambda v: [v[e * d:(e + 1) * d] for e in range(k)]
    pads = [uniform(k * d, Q1) for _ in honest[1:]]
    own = {i: cut([(lag(S, i, 0) * v + padded * e) % Q1 for v, e in zip(share(i), pad)]) for i, pad in zip(honest, pads + [neg(add(*pads))])}
    known = {i: cut([sum(col) % Q1 for col in zip(*[[w * v for v in held[j]] for j in corrupt for w in [lag(S, i, 0) * lag([0] + corrupt, j, i) % Q1]])]) for i in honest}
    top, rows, right = max(c, key=lambda i: abs(c[i])), [], []
    bezout, g = {}, abs(c[top])
    for j in honest:        # the sum of bezout_j c_j is 1 modulo c_top
        if j != top:
            new = math.gcd(g, c[j])
            u = pow(c[j] // new, -1, g // new) if g > new else 0
            bezout, g = {i: x * ((new - u * c[j]) // g) for i, x in bezout.items()} | {j: u}, new
    for _ in range(k):
        a = [uniform(d, Q1) for _ in range(k)]
        x = {i: add(sample(a, own[i], d)[0], neg(inner(a, known[i]))) for i in honest}
        ph = [centre(sum(bezout[j] * centre(c[j] * x[top][e] - c[top] * x[j][e], Q1) for j in bezout), abs(c[top])) for e in range(d)]
        rows += map(list, zip(*[mul([int(u == v) for u in range(d)], a[e]) for e in range(k) for v in range(d)]))
        right += [(u - v) * scale.numerator * pow(scale.denominator * c[top], -1, Q1) for u, v in zip(x[top], ph)]
    got = sum(centre(u, p3) == v for u, v in zip(solve(rows, right, p3), flat))
    return got == k * d, "%d of %d coefficients, at a weight of 2^%.1f" % (got, k * d, math.log2(abs(c[top])))


def wrong_bits(times, trials=4 * 10**6):
    """The chance that a bit is read falsely at rank 64 and 48 bits, where a reading carries the sum of 64 roundings, taken as normal."""
    noise = np.random.default_rng(times).normal(0, math.sqrt(64 / 12) * P / 2**48, (times, trials))
    return (np.cos(2 * np.pi * noise).sum(axis=0) < 0).mean()


width = lambda m: 13.2 * math.hypot(*WHOLE.signing.chain_weights(m))
needed = lambda m, z: (width(m) * z / (0.5 * math.sqrt(32)))**2


def averaged(m, step=20000, most=700000, parts=4):
    """Four parts of degree 128 of a lasting value from Small, each answer ch x + mask under a challenge of the final check and a mask of the width of Chain(m)."""
    rng, twist = np.random.default_rng(4), np.exp(1j * np.pi * np.arange(128) / 128)
    wave, top, bottom, n = lambda x: np.fft.fft(x * twist), 0, 0, 0
    x = np.rint(rng.normal(0, 4.2, (parts, 128)))
    while n < most:
        ch = wave(np.stack([WHOLE.toss.challenge(bytes(64), rng.bytes(64)) for _ in range(step)]))[:, None]
        answer = ch * wave(x) + wave(np.rint(rng.normal(0, width(m), (step, parts, 128))))
        top, bottom, n = top + (ch.conj() * answer).sum(axis=0), bottom + (np.abs(ch)**2).sum(axis=0), n + step
        right = int((np.rint((np.fft.ifft(top / bottom) / twist).real) == x).sum())
        if right == x.size:
            break
    return right == x.size, "%d of %d values after %d answers" % (right, x.size, n)


SMALL, LARGE = (17, 25, (1, 2, 3, 5, 7, 14, 17, 20, 25), (6, 12, 13, 16, 18, 19, 22, 24)), (67, 100, (4, 24, 54, 71, 83, 97))
KEY, SHOW = ("the secret shows", "it stays hidden"), ("they show", "they stay hidden")
K.table([("event", "4. answers on a lasting secret under masks from Chain(3)", lambda: averaged(3), KEY),
         ("event", "4. from Chain(2)", lambda: averaged(2, 500), KEY),
         ("control", "4. a check of scale: from Chain(14), the masks of lasting values", lambda: averaged(14), KEY),
         ("event", "1. false sums, rank 1, degree 16, one reading a bit", lambda: early(1, 16, [0], 1, True), KEY),
         ("event", "1. rank 4, degree 8, one reading a bit", lambda: early(4, 8, range(4), 1, True), KEY),
         ("event", "1. rank 64, degree 1, nine readings a bit, four entries", lambda: early(64, 1, range(4), 9, True), KEY),
         ("control", "1. true sums, rank 4, degree 8", lambda: early(4, 8, range(4), 1, False), KEY),
         ("control", "1. true sums, rank 64, degree 1", lambda: early(64, 1, range(2), 9, False), KEY),
         ("event", "2. one string in two sessions: the sources", lambda: one_string(False), SHOW),
         ("control", "2. fresh strings", lambda: one_string(True), SHOW),
         ("event", "3. no pads, 2 of 3, nobody corrupt: a sum of phases", lambda: no_pads(False), SHOW),
         ("control", "3. with pads", lambda: no_pads(True), SHOW),
         ("event", "3. no pads, 17 of 25, 16 cheaters, of whom eight sign beside nine honest signers, one session", lambda: large_weights(False, *SMALL), KEY),
         ("control", "3. with a share of zero among the honest signers", lambda: large_weights(True, *SMALL), KEY),
         ("event", "3. no pads, 67 of 100, 66 cheaters and six honest signers, one session", lambda: large_weights(False, *LARGE), KEY),
         ("control", "3. with a share of zero among the honest signers", lambda: large_weights(True, *LARGE), KEY)])
print("4. the rule (width z / (0.5 sqrt 32))^2 for an even chance: %d and %d answers for 512 values (z = 3.2) at the widths %d and %d, 2^%.1f for 16,384 values (z = 4.1) at the first, and 2^%.1f at Chain(14)" % (
    round(needed(3, 3.2), -4), round(needed(2, 3.2), -2), width(3), width(2), math.log2(needed(3, 4.1)), math.log2(needed(14, 4.1))))
squares = sum(j == k for j, k in WHOLE.layout.build("batch", 32).pairs)
print("1. falsely read bits among the 131,072 of the key, at 5, 7, 9 and 11 readings a bit: %s" % ", ".join("%.1f" % (2**17 * wrong_bits(n)) for n in (5, 7, 9, 11)))
print("1. failed batches of 32 at nine readings a bit, on squares alone: at most 64 * 8 * 9 / %d = %d" % (squares, round(64 * 8 * 9 / squares)))
