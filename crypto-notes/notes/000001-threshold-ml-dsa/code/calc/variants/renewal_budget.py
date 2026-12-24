#!/usr/bin/env python3
"""What a key on small groups keeps over several generations when fewer than T - 1 places are read (proofs/glaze-renewal.md, Lemmas R1 to R3 and the lists of changes).
Run: python3 renewal_budget.py   (from code/calc/variants; needs numpy, scipy, numba and mpmath; about four minutes)

Variances are in units of rho^2. A generation has N places, r of them read, M = N - r, m = N - T + 1 and the factor w on its variances.
"""
import importlib
import json
from fractions import Fraction as Fr
from functools import cache
from itertools import combinations, product
from math import comb, exp, lcm, log, log2, pi, sqrt

import mpmath as mp
import numpy as np

import _rime_earned as RE
import glaze_groups_prices as groups
import glaze_tossed_sizes as tossed
from _group_keys import KEYS, Key, windows
from _groups_tail import LN2, QA, ROWS, TAILS, row_budget
from glaze_joined_rows import BIG, TEST, TRIALS, centred, third_part

ladder = importlib.import_module("sampler").ladder  # Rime's sampler, from the folder that the modules above put on the path

checks, RHO, VALUES, VECTOR = [], ("0.7", "0.45"), 3840, 3840 * 2.0 ** -92.43 + 2.0 ** -118.1
theta = lambda v: 2 * mp.nsum(lambda x: mp.exp(-2 * mp.pi ** 2 * v * x * x), [1, 9])
iota = lambda v: mp.log1p(theta(v)) - mp.log1p(-theta(v))


def check(ok, text):
    checks.append(bool(ok))
    print(("ok    " if ok else "FAIL  ") + text, flush=True)


def less(k, z, w, rho):
    """The variance of a copy at the integers, less four squared steps."""
    return Fr(-(-k.alpha[z] * Fr(w) * Fr(rho) ** 2 * 1024 // 1) - 4, 1024) / Fr(rho) ** 2


def price(k, r, w=1, rho=None):
    v = lambda z: less(k, z, w, rho) if rho else k.alpha[z] * Fr(w)
    return sum(Fr(comb(k.m, z) ** 2 * k.omega[z], comb(k.n - r, z)) / v(z) for z in k.alpha)


inner = lambda k, r: sum(comb(k.n - r, z) * k.omega[z] for z in k.alpha)
edge = lambda k, w, rho: 2 * sum(comb(k.m - 1, z - 1) * k.omega[z] / less(k, z, w, rho) for z in k.alpha) / Fr(rho) ** 2  # squared length of e_x - e_x'

print("1. T of N, h | pi(r) in the worse part, for r = T - 1 down to 0")
for c in ((17, 25, 3), (17, 25, 4), (17, 25, 5), (13, 19, 3)):
    print("   %d of %d, %d | %s" % (*c, " ".join("%.3f" % max(price(KEYS[c], r, 1, x) for x in RHO) for r in range(c[0] - 1, -1, -1))))
check(all(abs(max(price(KEYS[17, 25, h], 16, 1, x) for x in RHO) - y) < 6e-6 for h, y in ((3, .99941), (4, .99938), (5, .99934))), "control: at r = T - 1 these are the printed budgets 0.99941, 0.99938 and 0.99934")
check(all(w * max(price(k, r, w, x) for x in RHO) <= max(price(k, r, 1, x) for x in RHO) for k in (KEYS[17, 25, 3], KEYS[17, 25, 4], KEYS[17, 25, 5], KEYS[13, 19, 3]) for r in range(k.t) for w in (Fr(5, 4), Fr(3, 2), 2, 3, 4, 8)),
      "at the factors 1.25 to 8 the price is at most pi(r) / w")

print("2. T of N, h | worst over r: inner copies; rank of the shifts | honest rests of T and of all N | one over the squared length of a shift by 2^-5, 1/4, 1/2 and 1 | log2: smoothing at 2^-5 and at 1/4; Lambda_emb; exact draws; failed draws")
for c in ((17, 25, 3), (17, 25, 4), (17, 25, 5), (13, 19, 3)):
    k = KEYS[c]
    n, rank, rests, e = inner(k, 0), max(comb(k.n - r, k.m) for r in range(k.t)) - 1, k.n * comb(k.n - 1, k.t - 1) + k.n, max(edge(k, 1, x) for x in RHO)
    room = [float(1 / (e * g * g)) for g in (Fr(1, 32), Fr(1, 4), Fr(1, 2), 1)]
    smooth = [mp.log(VALUES * rank * iota(x), 2) for x in room[:2]]
    emb = mp.log(VALUES * (n + 2 * k.n + rests) * iota(4) + VALUES * rank * iota(room[0]), 2)
    draws, fails = log2((n + k.n + rests) * VECTOR), log2((n + k.n + rests) * 2.0 ** -118)
    check(room[0] > 100 and smooth[0] < -2900 and emb < -73.5 and draws < -54.5 and fails < -92, "%d of %d, %d | %d; %d | %d | %s | %.0f, %.1f; %.1f; %.1f; %.1f" % (*c, n, rank, rests, ", ".join("%.3g" % x for x in room), *smooth, emb, draws, fails))
fits = lambda v1, v2, size=952: 3057 + 28 * sum(ladder(v1, 1)) + 32 * sum(ladder(v2, 1)) <= 8 * size
wide = [[int(less(k, z, w, x) * Fr(x) ** 2 * 1024 + 4) for x in RHO] for k in (KEYS[17, 25, h] for h in (3, 4, 5)) for z in k.alpha for w in (1, Fr(5, 4), Fr(3, 2), 2, 3, 4, 6, 8)]
top = max(map(max, wide))
check(all(fits(*v) for v in wide + [[8192, 8192], [8192 * 121] * 2]) and top <= 496 * 4 ** 12 and not fits(top, top, 680),
      "the sampler holds its fair bits at all variances up to w = 8 (largest %.3g squared steps) and at both dithers; control, strings of 680 bytes do not hold them" % top)
print("   the dither adds to the variance of a rest, over rho^2 in the second part: %s" % ", ".join("%.1e at D = %d" % (8 / d ** 2 / .2025, d) for d in (2520, 420, 12)))


def weights_on(k, s, x, w):
    """For each member of s, the sum of its weights on copies whose set lies in x."""
    return {i: sum(v for (z, _), v in k.rest(i, s, w).items() if set(z) <= x) for i in s}


print("3. Shifts, in exact fractions")
good = bad = True
for c in ((3, 5, 2), (4, 7, 2), (4, 7, 3), (5, 9, 3)):
    k = Key(*c, min(c[2], 3))
    for size in range(k.t, k.n + 1):
        w = k.weights(size)
        for s in combinations(range(k.n), size):
            for x in map(set, combinations(range(k.n), k.m)):
                got = weights_on(k, s, x, w)
                good &= all(got[i] == (Fr(1, len(x & set(s))) if i in x else 0) for i in s)
    s, w = tuple(range(k.t)), k.weights(k.t)
    bad &= all(sum(weights_on(k, s, set(x), w).values()) != 1 for d in (-1, 1) for x in combinations(range(k.n), k.m + d) if set(x) & set(s))
check(good and bad, "at 3 of 5, 4 of 7 (h = 2, 3) and 5 of 9, all sizes, sets and m-sets x: a member of x has the weight 1/t on copies inside x, and others have none; control, on one set of T the weights add up to another value than 1 for each set of m - 1 or m + 1 that meets it")
rng, good = np.random.default_rng(1), True
for c in ((17, 25, 3), (17, 25, 4), (17, 25, 5), (13, 19, 3)):
    k = KEYS[c]
    for size in (k.t, k.t + 4, k.n):
        w = k.weights(size)
        for _ in range(4):
            s, x = tuple(sorted(map(int, rng.choice(k.n, size, replace=False)))), set(map(int, rng.choice(k.n, k.m, replace=False)))
            got = weights_on(k, s, x, w)
            good &= all(got[i] == (Fr(1, len(x & set(s))) if i in x else 0) for i in s)
check(good, "the same on 48 random pairs of the printed classes, for T, T + 4 and N signers")


def looks(k, r):
    """Rows of weights of the summed honest rests of all sets, on the copies whose window misses the read places, with deviations and a flag for inner copies."""
    read = set(range(r))
    cp = [(z, x) for a in range(1, k.m + 1) for z in combinations(range(k.n), a) for x in windows(z, k.h) if not read & set(x)]
    at, rows = {c: a for a, c in enumerate(cp)}, []
    for size in range(k.t, k.n + 1):
        w = k.weights(size)
        for s in combinations(range(k.n), size):
            v = np.zeros(len(cp))
            for i in set(s) - read:
                for c, y in k.rest(i, s, w).items():
                    if c in at:
                        v[at[c]] += float(y)
            rows.append(v)
    return np.array(rows), np.sqrt([float(k.alpha[len(z)]) for z, _ in cp]), np.array([not read & set(z) for z, _ in cp]), np.array([len(z) == 1 for z, _ in cp])


def left(a, rows):
    _, s, vt = np.linalg.svd(rows, full_matrices=False)
    seen = vt[s > 1e-9 * s.max()]
    a = a - seen.T @ (seen @ a)
    return float(a @ a)


def kept(k, plan, inside=False):
    """The variance of the key given all sets of all generations. The first holds the key, which is the mean of its single copies times M / m."""
    parts = []
    for r, w in plan:
        rows, sd, flag, one = looks(k, r)
        keep = flag if inside else flag | True
        parts.append((rows[:, keep] * sd[keep] * sqrt(w), one[keep] * sd[keep] * sqrt(w) / k.m))
    width = sum(p[0].shape[1] for p in parts)
    a, out, at = np.append(parts[0][1], np.zeros(width - len(parts[0][1]))), [], 0
    for rows, _ in parts:
        block = np.zeros((len(rows), width))
        block[:, at:at + rows.shape[1]] = rows
        out.append(a - block)
        at += rows.shape[1]
    return left(a, np.vstack(out))


print("4. T of N, h | for r = T - 1 down to 0, with the first r places read: one over pi(r); the variance that the key keeps, with other copies handed out; with all hidden copies kept")
good = True
for c in ((3, 5, 2), (4, 7, 2), (4, 7, 3), (5, 9, 3)):
    k, out = Key(*c, min(c[2], 3)), []
    for r in range(k.t - 1, -1, -1):
        x = 1 / float(price(k, r)), kept(k, [(r, 1)], True), kept(k, [(r, 1)])
        good &= x[0] <= x[1] * (1 + 1e-9) <= x[2] * (1 + 1e-8) and (r < k.t - 1 or abs(x[0] / x[2] - 1) < 1e-8)
        out.append("%.2f; %.2f; %.2f" % x)
    print("   %d of %d, %d | %s" % (*c, " | ".join(out)))
check(good, "the key keeps at least one over pi(r), and exactly this at r = T - 1")
k = Key(4, 7, 3, 3)
plans = [[(3, 2), (3, 2)], [(3, 1.5), (1, 1.5), (0, 1.5)], [(1, 1), (1, 1), (1, 1)], [(0, 2), (3, 2), (2, 2)], [(3, 1), (3, 1)], [(3, 1.5), (2, 1), (2, 1)]]
got = [(float(sum(price(k, r, Fr(w)) for r, w in p)), kept(k, p)) for p in plans]
check(all(v >= 1 / b - 1e-9 for b, v in got) and all(v >= 1 for b, v in got[:4] if b <= 1) and sum(b <= 1 for b, _ in got) == 4 and max(v for _, v in got[4:]) < 0.75,
      "4 of 7, h = 3, plans of (r, w) | budget; variance kept: %s (the last two are controls)" % " | ".join("%s: %.2f; %.2f" % (p, *x) for p, x in zip(plans, got)))

print("5. One coefficient, by exact sums")
mp.mp.dps = 60


def lattice(step, v1=3, v2=3, reach=9):
    """2 of 3 with nobody read: three single copies and three for pairs. The spread of the log-ratio of the mass of s on one orbit to the Gaussian of Lemma R2, and the bound."""
    n, span, beta = [mp.mpf(x) for x in (".5", -1, 2, 0, "1.5", -2)], int(reach / step), [mp.mpf(2) / 3] * 3 + [mp.mpf(1) / 3] * 3
    var = [v1] * 3 + [v2] * 3
    prec, ratio = sum(b * b / v for b, v in zip(beta, var)), []
    for s in range(-3, 4):
        total = 0
        for a, b in product(range(-span, span + 1), repeat=2):
            d = (a * step, b * step, s - (a + b) * step)  # shifts of the pairs 01, 02 and 12
            y = [n[0] + d[0] + d[1], n[1] + d[0] + d[2], n[2] + d[1] + d[2], n[3] + d[0], n[4] + d[1], n[5] + d[2]]
            total += mp.exp(-sum(x * x / (2 * v) for x, v in zip(y, var)))
        ratio.append(mp.log(total) + prec * (s + sum(b * x / v for b, x, v in zip(beta, n, var)) / prec) ** 2 / 2)
    return max(ratio) - min(ratio), 2 * iota(1 / (step * step * (mp.mpf(2) / v1 + mp.mpf(2) / v2)))


x, y, z = lattice(mp.mpf(1)), lattice(mp.mpf(1) / 2, reach=18), lattice(mp.mpf(1), 0.4, 0.4, 6)
check(0 < x[0] <= x[1] and y[0] <= y[1] < 1e-24 and z[0] > 0.2, "shifts by 1 and by 1/2 at the variance 3: spread %.1e and %.1e, bound %.1e and %.1e; control, integer shifts at the variance 0.4: %.2f" % (x[0], y[0], x[1], y[1], z[0]))


def summed(c1, c2, v, grid=32):
    """The masses of a_1 + a_2 near its centre, for a_i the nearest integer to c_i plus a dither of variance v on the grid."""
    one = []
    for c in (c1, c2):
        m = {}
        for j in range(-int(14 * sqrt(v) * grid) - 1, int(14 * sqrt(v) * grid) + 2) if v else (0,):
            a = int(mp.floor(c + mp.mpf(j) / grid + mp.mpf(1) / 2))
            m[a] = m.get(a, 0) + (mp.exp(-(mp.mpf(j) / grid) ** 2 / (2 * v)) if v else 1)
        one.append(m)
    return [sum(p * one[1].get(t - a, 0) for a, p in one[0].items()) for t in range(-2, 4)]


def moved(e, v):
    a, b = (summed(mp.mpf("0.3") + x, mp.mpf("0.41") - x, v) for x in (0, e))
    return max(abs(mp.log(p / q)) if p and q else mp.inf * (p != q) if p or q else 0 for p, q in zip(a, b))


got = [moved(mp.mpf(7) / 32, v) for v in (2, 1, 0.05, 0)] + [moved(mp.mpf(1) / 200, 2)]
check(got[0] <= 4 * iota(1) and got[1] <= 4 * iota(0.5) and got[2] > 0.5 and got[3] == mp.inf and got[4] > 1e-4,
      "two rests that move by 7/32 against each other: the log-mass of their sum moves by %.1e and %.1e at the variances 2 and 1 (bounds %.1e, %.1e); controls: %.2f at 0.05, another value with no dither, %.1e for a move off the grid"
      % (got[0], got[1], 4 * iota(1), 4 * iota(0.5), got[2], got[4]))
cov = lambda big, p: (1 / big + (1 / p - 1 / big), 1 / big + (p / (big - p)) ** 2 * (1 / p - 1 / big), 1 / big - p / (big - p) * (1 / p - 1 / big))
check(all(cov(big, p) == (1 / p, 1 / (big - p), 0) for big, p in ((Fr(7, 10), Fr(1, 7)), (Fr(1, 2), Fr(49, 100)))) and 1 / Fr(9, 10) < 1 / Fr(7, 10), "a split look has the variances 1/p and 1/(P - p) and no covariance; for p > P the added variance is negative")
check(all(lcm(*range(1, m + 1)) // np.gcd(lcm(*range(1, m + 1)), 2520) == (11 if m > 10 else 1) for m in range(2, 13)) and 4 * lcm(*range(1, 8)) <= 2520 < 4 * lcm(*range(1, 9)), "L is 1 up to m = 10 and 11 at m = 11, 12; four times lcm(1 .. m) stays under 2,520 up to m = 7")

print("6. Printed rows with up to T' honest signers: row | Q_a (Z - 1), as printed and with up to T' | log2 tails; terms K < -40 | Lambda_s + Lambda_z | bits added to the loss | G; Q_a (Z' - Z) | log2 ratio for f_3, as printed and with up to T' | log2 of the union over rests")
many = lambda r: type("Many", (type(r),), dict(__slots__=(), honest=property(lambda s: range(s.signers - s.t + 1, s.signers + 1))))(*r)
TAIL = {161: -93.43, 162: -93.20, 163: -93.24, 164: -92.43}
diverges = cache(lambda v: centred.divergence((v, 0)))


def attempt(r):
    """The price of the samplers of an attempt, as glaze_groups_rows.py takes it."""
    env, (v1, v2, v0), (c1, c2) = centred.S[3], r.variances, r.sizes
    env["n0"][r] = c1 * diverges(v1) + (c2 - 256) * diverges(v2) + 256 * diverges(v0) + 2 * 2.0 ** -118.1
    return max(env["asked_price"]([r]), 2.0 ** -80.8)


for r in [x for x in ROWS if x.no in (141, 142, 143, 144, 145, 147, 149)] + TAILS[:4]:
    b, level, old, new = row_budget(r), r.level / 1000, list(r.honest), range(r.honest[0], r.signers + 1)
    own = lambda h: h * QA * attempt(r) + comb(h, 2) * QA * 1792 * 2.0 ** -105.1 + h * QA / r.k * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + 2.0 ** -87.3)
    z, tails, mass = (b.total(level, r.chain, old), b.total(level, r.chain, new)), [b.tails(level, r.chain, h) for h in new], {h: tossed.mass(r, h) for h in new}
    more = (own(new[-1]) - own(old[-1]) + 3 * 2.0 ** -13 * (new[-1] - old[-1])) / LN2
    scale, toss, third = max(tossed.mass(r, h) for h in old), groups.added(many(r)), (-third_part(r), -third_part(many(r)))
    check(z[0] == z[1] <= 0.274 and max(t[0] for t in tails) < -190 and max(t[1] for t in tails) < -240 and more < 0.08 and max(mass.values()) < 180 and toss < 0.01 and third[1] <= 12.4,
          "%d | %.4f; %.4f | %.0f; %.0f | %.4f | %.3f | %.1f, as printed %.1f; %.4f | %.2f; %.2f | %s" % (r.no, *z, max(t[0] for t in tails), max(t[1] for t in tails), own(new[-1]), more, max(mass.values()), scale,
                                                                                              toss, *third, "%.1f" % (TAIL[r.no] + log2(r.n / r.m)) if r.no in TAIL else "ahead"))
r = ROWS[3]._replace(b5=20000)
check(max(row_budget(r).tails(r.level / 1000, r.chain, h)[0] for h in range(1, 18)) > -190, "control: at B = 0.2 the tails pass 2^-190")

print("7. The lasting engine key at 25 places, by the number of read places")
one = (1 + mp.mpf(2) ** -11) ** 31
phi = lambda f, n: min(1 + n * (one ** f - 1), mp.mpf(n) ** (mp.mpf(1) / 11) * (1 + one ** 11) ** (mp.mpf(f) / 11))
x = [max(phi(r, (25 - r) * s) for r in range(17)) for s in (1, 2 ** 10)]
proofs = lambda k, h, t: QA * h / k * (557 * (20 * (t - 1) + 1) + 20 * (t - 1) * 21) * 2.0 ** -99.7
check(x[0] < 3.6 and x[1] < 7.2 and phi(16, 9) < 3.5 and max(r * (25 - r) for r in range(17)) == 156, "phi is under %.2f after one set-up and %.2f at 2^10; control, %.2f at 16 reads; pairs of a cheater and an honest verifier: 156 at most, for 144" % (x[0], x[1], phi(16, 9)))
check(proofs(9, 17, 17) < 0.002 and proofs(4, 25, 17) + 0.0017 < 0.008 and round(proofs(3, 9, 17), 5) == 0.00255, "proofs on samples add %.4f nat on blocks of nine at 17 signers and %.4f on blocks of four at 25, beside 0.0016 for set-ups at the cap; control, %.5f, which lasting_samples_prices.py prints as 0.0026"
      % (proofs(9, 17, 17), proofs(4, 25, 17), proofs(3, 9, 17)))

print("8. Rime with earned responses, 17 of 25 on fives: bits lost on MLWE at 2^44 attempts of each holder, with 9, 13, 17 and 25 holders; with 25 holders at 2^42.5")
rows = {1: json.load(open("_rime_earned_rows.json"))["narrower|two|17|25|groups 5"], 2: json.load(open("_earned_keys_rows.json"))["17|25|5|2|two"]}
for w, r in rows.items():
    at = lambda g, la=None: RE.exact(dict(r, N=16 + g, lu=r["lu"] + 2 * (g > 9), at=tuple(r["at"][:-1]) + (r["lu"] + 2 * (g > 9),)), la)["mlwe"]
    x = [at(g) for g in (9, 13, 17, 25)] + [at(25, 42.5)]
    check(abs(x[0] - 2) < 0.1 and x[3] < 6, "w = %d: %s; %.1f (control: 2.0 as printed)" % (w, ", ".join("%.1f" % y for y in x[:4]), x[4]))
print("%d of %d checks hold" % (sum(checks), len(checks)))
raise SystemExit(not all(checks))
