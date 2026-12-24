"""Checks of the lemmas on exact weights for all challenges: full masks, the table, the mirror, the missing residue and one round for degree 4.

Run: python3 pooled_mirror_lemmas.py   (seconds). Parts 2 to 7 each have a control that must fail. Part 1 has none, and the control of part 8 must return a printed figure."""
from fractions import Fraction
from itertools import product
from math import exp, expm1, log, log2, pi, sqrt
import random
from mpmath import mp, mpf, binomial, factorial, floor, nint, power, zeta

mp.prec = 300
P = 524243 * 2 ** 53 + 1
G = 16 * mp.log(2) / P                     # one residue, on a circle of 16 ln 2
UE, S, B, N0, R_, T = (P - 1) // 512, mp.log(2) / 32, 50, 6, 6, 17
TABLE = [int(nint(power(2, B - mpf(j) / 32))) for j in range(32)]
ERR = [t / power(2, B - mpf(j) / 32) - 1 for j, t in enumerate(TABLE)]
rng, ok = random.Random(1), True


def check(name, good):
    global ok
    ok = ok and bool(good)
    print(("ok   " if good else "FAIL ") + name)


d = 4 * 25987052716151763
x = d * d * G / 16
check("1. delta = %d residues; delta^2/16 meets a whole number of residues within 2^%.1f" % (d, log2(abs(x - nint(x)) / x)), abs(x - nint(x)) / x < 2 ** -53 and abs(d * G * 4096 - 1) < 2 ** -40)


def spline(r, x):
    return sum((-1) ** i * binomial(r, i) * (x - i) ** (r - 1) for i in range(r + 1) if x > i) / factorial(r - 1) if 0 < x < r else mpf(0)


def ripple(r, err):
    """Largest relative error of the tilted sum of r uniform steps on the comb of the table, with no other smoothing, on a grid of 1/64 step."""
    kap = (mp.expm1(S) / S) ** r
    return max(abs(sum(spline(r, a + n) * mp.exp(S * (a + n)) * (1 + err[(j - n) % 32]) for n in range(r)) / kap - 1) for j in range(32) for a in (mpf(2 * i + 1) / 128 for i in range(64)))


bound = lambda r: 2 * (S / (2 * mp.pi)) ** r * zeta(r)
e6, e4, flat = ripple(6, ERR), ripple(4, ERR), ripple(6, [0] * 32)
E = float(bound(6) + 2 ** -B + 2 ** -54)
check("2. six uniform steps: ripple 2^%.2f with an exact table, under the bound 2^%.2f; 2^%.2f with the table, under e = 2^%.2f" % (log2(flat), log2(bound(6)), log2(e6), log2(E)), flat < bound(6) and e6 < E < 2 ** -47.5 and max(map(abs, ERR)) < 2 ** -B)
check("   control: four steps give 2^%.1f" % log2(e4), e4 > 2 ** -34)

inv = lambda a: pow(a, -1, P)
half = inv(2)
WALSH = [sum(TABLE[j] * (-1) ** bin(m & ~j & 31).count("1") for j in range(32)) * inv(32) % P for m in range(32)]      # T[j] = sum of c_m times the product of the signs in m; a bit is (1 + sign)/2


def kit(bits, sigma):
    """The values of an exp kit by its products: carriers hold a0a1, a2a3, f1, V0, F1, V1, sigma, Z and three products with the top bits."""
    a = [2 * b - 1 for b in bits[:5]]
    low = [1, a[0], a[1], a[0] * a[1]]; high = [1, a[2], a[3], a[2] * a[3]]
    f0, f1 = (sum(WALSH[i + 4 * j + 16 * t] * low[i] * high[j] for i in range(4) for j in range(4)) % P for t in (0, 1))
    v0 = (f0 + a[4] * f1) % P
    f = (1 + bits[5] * (half - 1)) * (1 + bits[6] * (half * half - 1)) % P
    z = v0 * f % P * sigma % P
    return z, z * bits[7] % P, z * bits[8] % P, z * bits[7] * bits[8] % P


def weight(y, z, R):
    """The public factors on the four values. Returns sigma times the weight modulo P, and lambda."""
    y1, scale = 16 * y // P, mpf(P) / (4 * R)
    real = power(2, mpf(16 * y - y1 * P) / P - B - N0) * scale
    m = int(floor(real))
    cell = [(z[0] - z[1] - z[2] + z[3]), (z[1] - z[3]), (z[2] - z[3]), z[3]]
    return m * 2 ** y1 * sum(c * pow(2, 16 * (i > y1 // 4) - 4 * i, P) for i, c in enumerate(cell)) % P, m / real, scale


def trial(t, R=30):
    bits = [rng.randrange(2) for _ in range(9)]; sigma = rng.choice((1, -1)); j = sum(b << i for i, b in enumerate(bits))
    n = int(t / G)
    w, lam, scale = weight((n + UE * j) % P, kit(bits, sigma), R)
    w = w * sigma % P
    return abs(w / (lam * scale * mp.exp(n * G - N0 * mp.log(2)) * (1 + ERR[j % 32])) - 1), lam


top = 12 * mp.log(2) - S
runs = [trial(t) for t in [mpf(rng.random()) * top for _ in range(3000)] + [G * 3] * 300 + [top - 3 * G] * 300]
check("3. the kit gives lambda W (1 + e_j) within 2^%.0f on the whole range, with lambda over 1 - 2^%.1f" % (log2(max(r[0] for r in runs)), log2(1 - min(r[1] for r in runs))), max(r[0] for r in runs) < 2 ** -60 and min(r[1] for r in runs) > 1 - 2 ** -8)
check("   control: under zero and over 13 ln 2 some draws fail", max(trial(-mpf(1) / 2)[0] for _ in range(200)) > 0.4 and max(trial(13.5 * mp.log(2))[0] for _ in range(200)) > 0.4)

p, U, n = 577, 18, 5      # p = 2^n U + 1; the line has R = 8 U residues on a circle of 4R


def masses(L, v, s, su, signs, levels, turn=True):
    """Counts of each outcome over sign and point, given all openings v and the cheaters' shifts. None marks a pattern out of order."""
    R, out, ends = 8 * U, {}, [sum(L[:i + 1]) for i in range(len(L))]
    for sg in signs:
        for w in range(-R // 2 + su, R // 2 + su):      # the point is u = R/2 + sigma w, or R/2 + w if it does not turn
            def above(i):
                rho = (v[i] - (sg * (R // 2 - ends[i]) + (w if turn else sg * w)) + U - s[i]) % p      # v = sigma (u - S_i) - U + rho + s
                return None if rho == p - 1 else ((min(v[i] // U, 31) - rho // U) % 32 < 16) == (sg == 1)
            if levels == 1:
                a = [above(i) for i in range(len(L))]
                k = "miss" if None in a else (a.count(True) if a == sorted(a, reverse=True) else None)
            else:
                a = [above(1), above(3)]
                k = "miss" if None in a else None if a == [False, True] else 4 if a[1] else (lambda b: "miss" if b is None else 2 * a[0] + b)(above(2 * a[0]))
            out[k] = out.get(k, 0) + Fraction(1, len(signs))
    return out


def sweep(lo, hi, signs, levels, times=150):
    worst, crossed = 0, 0
    for _ in range(times):
        L = [rng.randrange(lo, hi) for _ in range(4)]
        m = masses(L, [rng.randrange(p - 1) for _ in range(4)], [rng.randrange(U // 2) for _ in range(4)], rng.randrange(U // 2), signs, levels)
        worst = max(worst, *[m.get(k, 0) - L[k] for k in range(4)], *[L[k] - m.get(k, 0) - m.get("miss", 0) for k in range(4)]); crossed += m.get(None, 0) > 0
    return worst, crossed


w1, w2 = sweep(28, 31, (1, -1), 1), sweep(28, 31, (1, -1), 2)
check("4. the mirror on a circle of 577: each mass meets its length within %s residues on one level and %s on two, and no pattern is out of order" % (w1[0], w2[0]), w1[0] <= 2 and w2[0] <= 2 and w1[1] == w2[1] == 0)
check("   control: one sign only errs by %s residues; lengths under the zone give an excess of %s" % (sweep(28, 31, (1,), 1)[0], sweep(2, 8, (1, -1), 1)[0]), sweep(28, 31, (1,), 1)[0] >= 10 and sweep(2, 8, (1, -1), 1)[0] >= 4)
fixed = lambda su, turn: masses([29] * 4, [100, 200, 300, 400], [0] * 4, su, (1, -1), 1, turn)[0]
check("   control: when the cheaters' inputs to the point go from 0 to 8, the first mass moves by %s if the point turns with the sign and by %s if it does not" % (fixed(8, True) - fixed(0, True), fixed(8, False) - fixed(0, False)), abs(fixed(8, True) - fixed(0, True)) <= 1 and fixed(0, False) - fixed(8, False) >= 7)


def inner(signs, times=200):
    """The offset is uniform between two ends that do not turn with the sign, and three weights follow a margin."""
    worst = 0
    for _ in range(times):
        L = [rng.randrange(28, 34) for _ in range(3)]; lo, first = -rng.randrange(20), 20
        ends = [first + sum(L[:i]) for i in range(4)]; hi = ends[3] + 20 + rng.randrange(20)
        v, s, out = [rng.randrange(p - 1) for _ in range(4)], [rng.randrange(U // 2) for _ in range(4)], [Fraction(0)] * 6
        for sg, o in product(signs, range(lo + 1, hi + 1)):
            rho = [(v[i] - sg * (o - ends[i]) + U - s[i]) % p for i in range(4)]
            a = [((v[i] // U - rho[i] // U) % 32 < 16) == (sg == 1) for i in range(4)]
            out[5 if p - 1 in rho else a.count(True)] += Fraction(1, len(signs))
        want = [first - lo] + L + [hi - ends[3]]
        worst = max(worst, *[out[i] - want[i] for i in range(5)], *[want[i] - out[i] - out[5] for i in range(5)])
    return worst


check("   inside a group the five masses meet their lengths within %s residue; control, one sign: %s" % (inner((1, -1)), inner((1,))), inner((1, -1)) <= 1 and inner((1,)) >= 10)


def ratio(extra):
    """The opened value over a uniform one, for a mask on p - 1 residues and a further uniform value on [0, extra)."""
    c = [0] * p
    for rho, a in product(range(p - 1), range(extra)):
        c[(123 + rho + a) % p] += 1
    return [Fraction(x * p, (p - 1) * extra) - 1 for x in c]


z = ratio(9)
check("5. the missing residue under a further uniform value on 9 points: mean 0, least ratio %.3f, mean square %.2e under 1/(9 (p - 1))" % (1 + min(z), sum(x * x for x in z) / p), sum(z) == 0 and min(z) > -Fraction(1, 8) and sum(x * x for x in z) / p <= Fraction(1, 9 * (p - 1)))
check("   control: with no further value one residue never opens", min(ratio(1)) == -1)
print("   with no further value the factor P/(P - 1) on 7 and on 16 openings of 2^68 nonces costs %.2f and %.2f bits" % tuple(o * 2 ** 68 / (P - 1) / log(2) for o in (7, 16)))

n0, n1, n2, A, A4 = 253227 * 2 ** 46, 1003772 * 2 ** 32, 2087518 * 2 ** 15, 33454, 80      # the row 87, 17 of 25
two = lambda X, V: (n0 + n1 * X + n2 * (8 * X * X - V) + A4 * ((8 * X * X - 3 * V + A * X) ** 2 - 6 * V * V - A * A * X * X)) % P


def hermite(x, v, first=1):
    h = [first, first * x % P]
    for i in range(1, 4):
        h.append((x * h[i] - i * v * h[i - 1]) % P)      # He_{i+1} = x He_i - i v He_{i-1}
    return h


def one(X, V, sigma, drop=False):
    r, rv = rng.randrange(P), rng.randrange(P)
    kept, pub = hermite(r, rv * inv(8), sigma), hermite(X - r, (V - rv) * inv(8))
    a = [n0, n1, 8 * n2, 16 * A * A4, 64 * A4]
    return sum(a[m] * int(binomial(m, i)) * kept[i] * pub[m - i] for m in range(5) for i in range(m + 1) if not (drop and i == 3)) % P


cases = [(rng.randrange(-20000, 20000), rng.randrange(6 * 10 ** 6, 2 * 10 ** 7), rng.choice((1, -1))) for _ in range(500)]
check("6. degree 4 in one round: sigma P_k from five prepared values and two openings, 500 cases", all(one(X, V, sg) == sg * two(X, V) % P for X, V, sg in cases))
check("   control: without the third value it fails", all(one(X, V, sg, True) != sg * two(X, V) % P for X, V, sg in cases))

QA, QS, vd = 2.0 ** 68, 2.0 ** 64, float(R_ * T * S * S / 12)


def low(v, w, more):
    """log2 of Chernoff's bound on a weight under w, at the largest variance; 0.04 covers the room in the shells, lambda and the fine parts."""
    return -((-log(w) - 0.72 * v - more / 2 - 0.04) / sqrt(1.44 * 1.01 * v + more)) ** 2 / 2 / log(2)


cross = lambda v, K, R, circle, zone, b, more: log2(3 * K * zone * circle / 2 ** b) + low(v, zone * circle * R / 2 ** b, more)
least = lambda *row: next(b for b in range(9, 40) if row[4] * row[3] * row[2] < 2 ** (b - 1) and cross(*row[:5], b, row[5]) < -141)
print("7. n_0 and log2 of a weight under its range; least top bits, with the sign bit, for Cross under 2^-141 at four, five and six low signs")
good = True
for name, v, K, R, circle, n_0 in (("87 narrower, K 6", .043, 6, 15.8, 8, 6), ("87 narrower, K 8", .043, 8, 18.6, 4, 6), ("87 narrower, K 12", .043, 12, 24.4, 4, 6), ("87 narrower, K 16", .043, 16, 30, 4, 6), ("87 narrower, K 20", .043, 20, 35.5, 4, 6), ("87 narrower, K 24", .043, 24, 40.2, 4, 6), ("87 narrower, K 32", .043, 32, 51, 4, 6),
                                   ("87 narrower, triples, K 8", .062, 8, 22.3, 8, 7), ("87 narrower, triples, K 12", .062, 12, 28.2, 8, 7), ("87 narrower, triples, K 24", .062, 24, 44.3, 4, 7), ("87, K 12", .093, 12, 36, 8, 8), ("87, K 24", .093, 24, 51.5, 8, 8),
                                   ("65, 7 of 10, K 8", .054, 8, 20.7, 8, 6), ("65, 7 of 10, K 12", .054, 12, 26.6, 4, 6),
                                   ("87 narrower, triples, K 16", .062, 16, 35, 4, 7), ("87, K 16", .093, 16, 41, 8, 8), ("87, K 32", .093, 32, 62, 8, 8), ("65, 7 of 10, K 16", .054, 16, 32, 4, 6)):
    out = log2(K) + low(v, 2.0 ** -n_0, vd); good = good and out < -141
    print("  %s, circle %dR: %d, %.0f; %s" % (name, circle, n_0, out, ", ".join("%d" % least(v, K, R, circle, z, vd) for z in (2.1, 1.55, 1.3))))
check("each range holds", good)
print("   The mirrored steps, at four and six low signs: " + "; ".join("%s %s" % (name, ", ".join("%d" % least(v, K, R, c, z, 0) for z in (2.1, 1.3))) for name, v, K, R, c in (("87 narrower, K 16", .043, 16, 31, 4), ("K 32", .043, 32, 51, 4), ("triples", .062, 16, 35, 4), ("87, K 32", .093, 32, 65, 4), ("65, 7 of 10", .054, 16, 32, 4), ("65, 13 of 19", .197, 64, 182, 8), ("65, 17 of 25", .324, 128, 555, 8))))
check("   control: one bit under the least on the second row gives 2^%.0f" % cross(.043, 8, 18.6, 4, 2.1, 12, vd), cross(.043, 8, 18.6, 4, 2.1, 12, vd) > -125)
ta, t1 = QS * E * E, (1 + 1 / 0.03) * QA * E * E
cost = lambda a, r, m: a * r + 192 * log(2) / a + expm1(a / 4096) / (a / 4096) * 2 ** -5 + 0.14 + m
best = min(range(200, 8193, 20), key=lambda a: cost(a, 0.51 * (ta + t1), 0))
print("8. log2 T_a %.1f, T_1 %.1f; order %d; loss %.2f bit" % (log2(ta), log2(t1), best, cost(best, 0.51 * (ta + t1), 2 ** -12) / log(2)))
old = min(cost(a, 0.51 * ((2 ** -10.2 + 2 ** -10.3) ** 2 + 2 ** -22.6), 6 * QA / P) for a in range(200, 8193, 20)) / log(2)
check("   control: the terms of the pick on 87, 17 of 25 return %.2f bit, printed 0.88" % old, abs(old - 0.88) < 0.02)
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
