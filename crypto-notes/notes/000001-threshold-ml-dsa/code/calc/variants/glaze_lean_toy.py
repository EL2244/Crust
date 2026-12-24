#!/usr/bin/env python3
"""Runs behind sections 6 and 7 of proofs/glaze-lean.md: the bound of Lemma J1 on small primes, what a kept trial shows
(Lemma J2), fractions against the cuts (Lemma J3), the bound on z, and one mask toward seven verifiers. Each has a control.
Run: python3 glaze_lean_toy.py   (from code/calc/variants; needs numpy, scipy, sympy; a few minutes)
"""
import math
import random

import numpy as np
from scipy.stats import ortho_group
from sympy.ntheory import sqrt_mod

P, R = 240 * 8380417 * 2 ** 13 + 1, 4101
centred = lambda v: (v % P) - P if v % P > P // 2 else v % P


def one_row(p, s, w, dmax, b0, t, n, count, rng):
    """The exact largest mean of F over all masks, for vectors with no short multiple, against the bound at this w."""
    k = np.arange(p)
    kc = np.where(k > p // 2, k - p, k)
    f = np.fft.fft(sum(np.exp(-(k + i * p) ** 2 / (2 * w * w)) for i in (-2, -1, 0, 1)))
    g = np.arange(-12 * s, 12 * s + 1)
    mass = np.exp(-g ** 2 / (2 * s * s))
    v = np.zeros(p)
    np.add.at(v, g % p, mass / mass.sum())
    char = np.fft.fft(v).real
    c = w * math.sqrt(2 * math.pi) / p
    tail, q, top = math.exp(-t * t / 2) * (1 + c), 1 - dmax * t / (math.pi * s), t * p / (math.pi * s)
    second = lambda x, a=1: c + a * w / (s * x) + (x / p + 1 / (s * math.sqrt(2 * math.pi))) / q + tail
    first = 1 / (dmax + 1) + c + tail
    worst, bad = 0.0, 0
    for i in range(count):
        if n == 1:
            x = np.array([i + 1])
        else:
            d = rng.integers(1, 3 * dmax, n) if i % 3 else np.full(n, rng.integers(1, 2 * dmax))
            size = b0 * math.exp(rng.uniform(-1.5, 2.5))
            y = rng.normal(size=n)
            y = np.rint(y / np.linalg.norm(y) * size).astype(np.int64)
            x = np.array([int(a) * pow(int(b), -1, p) % p for a, b in zip(y, d)])
        if any(np.linalg.norm(kc[(d * x) % p]) < b0 for d in range(1, dmax + 1)):
            continue
        bad += 1
        prod = np.ones(p)
        for xi in x:
            prod = prod * char[(k * xi) % p]
        worst = max(worst, np.fft.ifft(f * prod).real.max())
    return bad, worst, max(first, second(b0), second(top)), max(second(b0), second(top)), max(first, second(b0, 0), second(top, 0))


print("1. Lemma J1, one row: prime, s, w, d_max, length, entries | vectors | largest mean | bound | controls: without 1/(d_max + 1), without w/sX")
rng = np.random.default_rng(1)
for a in ((12289, 24, 40, 4, 30, 3, 1, 6144), (12289, 24, 40, 4, 30, 3, 2, 4000), (12289, 24, 40, 4, 30, 3, 4, 3000),
          (12289, 40, 150, 9, 20, 3, 1, 6144), (12289, 40, 150, 9, 20, 3, 3, 4000), (40961, 32, 400, 2, 60, 3, 3, 1500)):
    bad, worst, *bounds = one_row(*a, rng)
    print("   %d, %d, %d, %d, %d, %d | %d | %.4f | %s" % (*a[:5], a[6], bad, worst, " | ".join("%.4f %s" % (x, "holds" if worst <= x else "fails") for x in bounds)))

rng = np.random.default_rng(21)


def toss():
    o = ortho_group.rvs(257, random_state=rng)
    ot = np.floor(o * 2 ** 14 + rng.random(o.shape)).astype(np.int64)
    o1 = (ot + rng.integers(0, 32, o.shape)) // 32
    return o, ot, o1, ot - 32 * o1


def cuts(name, b, ds, leans, ranges, reps, count):
    """Directions with denominator d, lined up with k to a given degree, read modulo P against the ranges of the cuts."""
    tried = inside = wrapped = 0
    for _ in range(reps):
        o, ot, o1, o2 = toss()
        k = rng.normal(size=257)
        k = np.floor(k / np.linalg.norm(k) * (b - 20)).astype(np.int64)
        along = o.T @ k
        along /= np.linalg.norm(along)
        rows = [k @ m for m in ((ot,) if len(ranges) == 1 else (o1, o2))]
        for d in ds:
            inv = pow(d, -1, P)
            for u in leans:
                x = rng.normal(size=(count, 257))
                x -= np.outer(x @ along, along)
                x = u * along + math.sqrt(1 - u * u) * x / np.linalg.norm(x, axis=1)[:, None]
                y = np.rint(x * d * 4092).astype(np.int64)
                for true in zip(*[y @ w for w in rows]):
                    v = [centred(int(t) * inv) for t in true]
                    tried += 1
                    if all(abs(a) <= c for a, c in zip(v, ranges)):
                        inside += 1
                        wrapped += any(a * d != t for a, t in zip(v, true))
    print("   %s: %d tried, %d in range, %d through a wrap" % (name, tried, inside, wrapped))


print("2. Lemma J3, fractions against the cuts, in exact integers")
D, D1 = 2 ** 21, 11 ** 5
ONE, TWO = D * 1130059 + D // 2, [D1 * (11 ** 6 // 2) + D1 // 2, 32 * D1 * (3 * 11 ** 4 // 2) + 3 * 11 ** 6 // 2]
LEANS = (0, 0.5, 0.773, 0.99, -0.99, 1.0)
cuts("one cut, d = 2 and 3", 45600, (2, 3), LEANS, [ONE], 10, 2000)
cuts("control, 22 plain bits, d = 3", 45600, (3,), LEANS, [2 ** 42 + D // 2], 4, 2000)
cuts("control, d = 4 and 5", 45600, (4, 5), LEANS, [ONE], 4, 2000)
cuts("two cuts, d = 2 to 32", 56000, range(2, 33), LEANS, TWO, 6, 400)
cuts("control, two cuts, d = 150", 56000, (150,), (0, 0.5), TWO, 6, 20000)
print("   norms of the second matrix", [round(np.linalg.norm(toss()[3], 2)) for _ in range(5)], "; largest entry", max(abs(toss()[3]).max() for _ in range(3)))

print("3. Lemma J2, with normal values in units of the deviation of v")
N = 200000
m, g, big = 44, 14, 2.0
for reject in (1, 0):
    square, drawn = [], 0
    while len(square) < 1500000:
        v, y, sign = rng.normal(size=(N, m)), rng.normal(size=(N, m)) * g, rng.choice([-1, 1], N)
        z = y + sign[:, None] * v
        drawn += N
        keep = ((z * z).sum(1) <= 1.05 ** 2 * m * g * g) & (abs(z).max(1) <= 4 * g)
        if reject:
            keep &= rng.random(N) < np.exp((v * v).sum(1) / (2 * g * g)) / (big * np.cosh((z * v).sum(1) / g ** 2))
        w = rng.normal(size=(N, m))
        t, t0 = (z * v).sum(1) / np.linalg.norm(v, axis=1) / g, (z * w).sum(1) / np.linalg.norm(w, axis=1) / g
        square += list((t * t - t0 * t0)[keep])
    print("   signed, %s: mean square along v less that along a fresh direction %.3f +- %.3f; trials %.2f"
          % ("with rejection" if reject else "control, no rejection", np.mean(square), np.std(square) / len(square) ** 0.5, drawn / len(square)))
lean = []
while len(lean) < 600000:
    v, y = rng.normal(size=(N, m)), rng.normal(size=(N, m)) * g
    z = y + v
    keep = ((z * z).sum(1) <= 1.05 ** 2 * m * g * g) & (rng.random(N) < np.exp((v * v).sum(1) / (2 * g * g)) / (big * np.cosh((z * v).sum(1) / g ** 2)))
    lean += list(((z * v).sum(1) / np.linalg.norm(v, axis=1) / g)[keep])
print("   control, a fixed sign: lean %.3f +- %.3f" % (np.mean(lean), np.std(lean) / len(lean) ** 0.5))
N, m, g, big = 100000, 101, 60, 8.0
for reject in (1, 0):
    lean, drawn = [], 0
    while len(lean) < 300000:
        v, y = rng.normal(size=(N, m)), rng.normal(size=(N, m)) * g
        z = y + v
        drawn += N
        keep = ((z * z).sum(1) <= 1.05 ** 2 * m * g * g) & (abs(z).max(1) <= 4 * g)
        if reject:
            keep &= np.log(rng.random(N)) < ((y * y).sum(1) - (z * z).sum(1)) / (2 * g * g) - math.log(big)
        lean += list(((z * v).sum(1) / np.linalg.norm(v, axis=1) / g)[keep])
    print("   no sign, %s: lean %.3f +- %.3f; trials %.2f" % ("with rejection" if reject else "control, no rejection", np.mean(lean), np.std(lean) / len(lean) ** 0.5, drawn / len(lean)))

print("4. The bound on z at the true sizes: a direction whose norm wraps modulo P, against an honest one")
rng = np.random.default_rng(5)
random.seed(5)
for m, s, g in ((101, 32, 60), (44, 256, 14)):
    sigma = g * s * R

    def short(a):
        mat = np.rint(rng.normal(size=(m, 257)) * s).astype(np.int64).astype(object)
        y = np.rint(rng.normal(size=m) * sigma).astype(np.int64).astype(object)
        return 400 * sum(centred(int(t)) ** 2 for t in y + mat.dot(np.array(a, dtype=object))) <= 441 * m * sigma * sigma

    def unit(n):
        h = rng.normal(size=n)
        return [int(x) for x in np.rint(h / np.linalg.norm(h) * 4000)]

    def wrapped():
        a = unit(255)
        while True:
            u = random.randrange(P)
            t = (R * R - 40000 - sum(x * x for x in a) - u * u) % P
            if pow(t, (P - 1) // 2, P) == 1:
                return a + [u, sqrt_mod(t, P)]

    print("   %d rows: two long entries pass %d of 200; control, honest directions %d of 200" % (m, sum(short(wrapped()) for _ in range(200)), sum(short(unit(257)) for _ in range(200))))

print("5. One mask and sign toward seven verifiers")
rng = np.random.default_rng(3)
m, s, sigma = 44, 256, 14 * 256 * R


def seven(fresh):
    a = rng.normal(size=257)
    a = np.rint(a / np.linalg.norm(a) * 4096)
    y0, sign, zs, mats = np.rint(rng.normal(size=m) * sigma), rng.choice([-1, 1]), [], []
    for _ in range(7):
        mat = np.rint(rng.normal(size=(m, 257)) * s)
        y = np.rint(rng.normal(size=m) * sigma) if fresh else y0
        zs.append(y + sign * mat @ a)
        mats.append(mat)
    x = np.rint(np.linalg.lstsq(np.vstack([t - mats[0] for t in mats[1:]]), np.concatenate([t - zs[0] for t in zs[1:]]), rcond=None)[0])
    return bool((x == a).all() or (x == -a).all())


print("   the direction comes out %d times of 20; control, fresh masks: %d of 20" % (sum(seven(False) for _ in range(20)), sum(seven(True) for _ in range(20))))
