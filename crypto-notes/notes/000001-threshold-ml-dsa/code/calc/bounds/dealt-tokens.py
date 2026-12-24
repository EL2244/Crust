"""Attempts for one pass under dealt tokens: the counts of proofs/dealt-tokens.md, from its opening to section 4, and of
ideas/walls/dealt-tokens.md, and the one-token rule on real challenges of proofs/lower-bounds/reject-gauss.md.

Run:  python3 dealt-tokens.py      (about two minutes)

Lower bounds take the constants of reject-gauss.md and reject-checked.md at the reference widths, and must lie at or above
the printed figure. Rules are counts that a test attains, for shifts of one length nu = b0 sqrt(T) unless a line names real
challenges, and must round to the printed figure. A party's ratio R of the centred density to the true one is
exp(nu X + nu^2/2) for a standard normal X under the centred density, and a cut at k clips it where X > k.
"""
import contextlib
import io
import random
import runpy
import sys
from decimal import Decimal
from itertools import combinations
from math import comb, exp, expm1, factorial, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from _matched_tables import hermite, integrals
from mpmath import mp, mpf
from scipy.optimize import brentq, minimize
from scipy.special import log_ndtr, ndtr

N, TAU, EPS = 256, 49, 2.0 ** -64
failed, count = [], 0


def report(holds, name, x):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + f"{name}: {x:.4g}")
    if not holds:
        failed.append(name)


at_least = lambda name, x, printed, slack=0.06: report(printed <= x < (1 + slack) * printed, f"{name}, at least {printed:g}", x)
at_most = lambda name, x, printed, slack=0.04: report((1 - slack) * printed < x <= printed, f"{name}, at most {printed:g}", x)
digit = lambda printed: 10.0 ** Decimal(str(printed)).normalize().as_tuple().exponent  # the place of the last digit that is not zero
about = lambda name, x, printed: report(abs(x - printed) <= min(digit(printed) / 2, printed / 40), f"{name}, about {printed:g}", x)

# b0 by condition 7 of reject-gauss.md, at the weights 11/28 and 17/28: the least value over the corners of the line of hard pairs
CURVE = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]
W1, W2 = 11 / 28, 17 / 28
B0 = min((TAU * 1280 * r1 ** 2 / 124000 ** 2 / W1) ** (W1 / 2) * (TAU * 1536 * r2 ** 2 / 24500 ** 2 / W2) ** (W2 / 2) for r2, r1 in CURVE)
KS = np.arange(5.0, 8.6, 0.01)
gamma = lambda j, h: (1 - 2 * j * TAU * W1 / 5 / (N * h)) ** W1 * (1 - 2 * j * TAU * W2 / 6 / (N * h)) ** W2
level = lambda k, j: k + k / (k * k + 2) if j == 1 else k * (1 + j / (k * k + j)) ** (1 / j)
gain = lambda k, eps=EPS: sqrt(eps) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
kappa = lambda t, k: min(2.0, level(k, 1) * sqrt(gamma(1, 1) * t) * B0)
one_party = lambda t, eps=EPS: max(kappa(t, k) + 2 * log(1 - gain(k, eps)) for k in KS if gain(k, eps) < 1)


def theorem_2(t, f):
    r = total = 1.0
    for i in range(f + 1):
        r = max([0.0] + [r * ((1 - y) ** 2 * exp(kappa(t, k)) - 1) for k in KS if (y := gain(k) * max(1, r ** -0.5)) < 1])
        total += comb(t, i + 1) * r
        if r == 0:
            break
    return total


def theorem_3(t, f):
    h = t - f
    joint = max(min(2 * j, level(k, j) * sqrt(gamma(j, h) * h * t) * B0) + 2 * log(1 - gain(k)) for j in (1, 2, 3) for k in KS if gain(k) < 1)
    return exp(f * one_party(t) + joint)


def theorem_5(t, nu):
    best = 0.0
    for k1 in np.arange(-2, 2, 0.05):
        p1 = ndtr(-k1)
        psi1, s = ndtr(nu - k1) / p1, 1.0
        for i in range(1, t + 1):
            s = sqrt(psi1) * (s - sqrt(EPS / p1 ** (i - 1))) - sqrt(EPS / p1 ** i)
        if s <= 0:
            continue
        for k in np.arange(k1 + 0.05, 9, 0.025):
            p = ndtr(-k)
            ratio, delta = sqrt(ndtr(nu - k) / p / psi1), lambda a, b: sqrt(EPS / p ** a / p1 ** b)
            r = total = s * s
            for i in range(t):
                y = ratio * (sqrt(r) - delta(i, t - i)) - delta(i + 1, t - i - 1)
                if y <= sqrt(r):
                    break
                r = y * y - r
                total += comb(t, i + 1) * r
            best = max(best, total)
    return best


def unseen(t, nu):
    """The last bound of section 4: no view holds a token, the simulation is g times the centred density, joint error t EPS."""
    e, best = t * EPS, 0.0
    for c in np.arange(0.1, 3.6, 0.1):
        for k in np.arange(4, 8.6, 0.05):
            tail = ndtr(-k)
            mean = exp(-nu * nu / 8) * ndtr(nu / 2 - k) / tail * exp((t - 1) * (c * nu / 2 - nu * nu / 8))
            low = mean * (1 - sqrt(e)) - sqrt(exp((t - 1) * c * c) / tail * e)
            for z in (2.5, 3, 3.5, 4, 5) if low > 0 else ():  # the last weight is cut z deviations above its mean
                high = (exp(t * c * nu) * (1 + sqrt(e)) ** 2 + 2 * exp(t * (c * c / 2 + c * nu)) * sqrt(e) * (1 + sqrt(e))
                        + exp(t * c * c / 2 + z * c * sqrt(t)) * e)
                best = max(best, (t * low * low - (t - 1) * high) / (1 + (t - 1) * ndtr(-z)))
    return best


# Means over X > k, under the centred density, of (1 - e^(-a nu (X - k)))^2 at a = 1/2 (the error of a cut) and a = 1, and of the deficit itself
part = lambda nu, k, a: np.exp(a * nu * k + (a * nu) ** 2 / 2) * ndtr(-k - a * nu)
error = lambda nu, k: ndtr(-k) - 2 * part(nu, k, 0.5) + part(nu, k, 1)
deficit = lambda nu, k: ndtr(-k) - part(nu, k, 1)
deficit_2 = lambda nu, k: ndtr(-k) - 2 * part(nu, k, 1) + part(nu, k, 2)


def cut(nu, eps):
    """ln of the constant of a cut whose error is eps."""
    k = brentq(lambda k: log(error(nu, k) / eps), 2, 12)
    return k * nu + nu * nu / 2


own_coins = lambda t, h, nu: exp(t * cut(nu, EPS / h))


def token_error(t, f, n, k0, k1, at_will=False):
    """At most n tokens, with the weight eta^i on each set of i holders. A plain party keeps with chance min(1, g R), and a
    holder with min(1, (g R - 1)+ / eta). For f = None all follow the rule, and the error is exact for one response beside the
    states and tokens of the other t - 1 parties. Else it is the error of the t - f honest responses over max(p, p'), to second
    order in the deficits, in the worst play of f cheaters. They keep on a share of the lists in which they hold i tokens. Up to
    the mass g^f of honest play a keep adds error and leaves max(p, p'), and past it no keep left raises the mean error.
    So the worst play fills the mass g^f by falling error. With at_will, holders keep and the other cheaters follow the rule."""
    nu = B0 * sqrt(t)
    g, eta = exp(-nu * k0 - nu * nu / 2), expm1(nu * (k1 - k0))
    if f is None:
        plain, held = 1 - deficit(nu, k0), deficit(nu, k0) - deficit(nu, k1)
        e = sum(comb(t - 1, i) * held ** i * plain ** (t - 1 - i) * error(nu, k1 if i < n else k0) for i in range(n + 1))
        return e / sum(comb(t, i) * held ** i * plain ** (t - i) for i in range(n + 1))
    h, d1, d2 = t - f, deficit(nu, k0), deficit_2(nu, k0)
    uncovered = lambda m: sum(comb(h, m) * comb(m, j) * comb(h - m, m - j) * d2 ** j * d1 ** (2 * m - 2 * j) for j in range(m + 1)) / 4
    left = lambda k: h * error(nu, k0) if k == 0 else h * error(nu, k1) + (uncovered(k + 1) if k < h else 0)
    lists = [(left(n - i), comb(f, i) * eta ** i * (g ** (f - i) if at_will else 1)) for i in range(min(f, n) + 1)]
    if at_will:
        return sum(e * w for e, w in lists) / sum(w for e, w in lists)
    total, rest = 0.0, g ** f
    for e, w in sorted(lists, reverse=True):
        total, rest = total + e * min(w, rest), rest - min(w, rest)
    return total / g ** f


def tokens(t, f, n):
    """The least count, with its n and levels. The level k1 runs over offsets from the cut for own coins."""
    nu, best = B0 * sqrt(t), (float("inf"),)
    for k1 in cut(nu, EPS / (1 if f is None else t - f)) / nu - nu / 2 + np.geomspace(1e-5, 0.6, 80):
        k0 = brentq(lambda k0: log(token_error(t, f, n, k0, k1) / EPS), 0.5, k1)
        eta = expm1(nu * (k1 - k0))
        best = min(best, (sum(comb(t, i) * eta ** i for i in range(n + 1)) * exp(t * (nu * k0 + nu * nu / 2)), n, k0, k1))
    return best


def capped_inputs(t, f):
    """Each weight is cut at a cap, and one joint cut leaves room for f inputs at the cap. The real density over the simulated
    one is min(a, b), for the joint cut a and the product b of the capped weights, so the error is at most the sum of the two
    errors. With no joint cut the rule is the local test."""
    nu, h = B0 * sqrt(t), t - f
    if f == 0:
        return exp(cut(nu * sqrt(t), EPS))
    joint = (f * cut(nu, EPS * s / h) + cut(nu * sqrt(h), EPS * (1 - s)) for s in np.arange(0.05, 1, 0.05))
    return min(exp(min(joint)), own_coins(t, h, nu))


def bands(t, nu, unit=0.1, n=640):
    """Thresholds dealt uniformly on the lists whose bands cost at most C in all. A party keeps if its ratio passes its
    threshold. Band i ends where the ratio is passed with chance exp(-start - (i + 1/2) unit). All follow the rule, and the
    error is exact for one response beside the states and thresholds of the other t - 1 parties."""
    best = float("inf")
    for start in (0.5, 0.75, 1.0):
        k = np.array([brentq(lambda k: -log_ndtr(-k - nu) - start - (i + 0.5) * unit, -9, 14) for i in range(n)])
        volume = np.diff(np.exp(nu * k + nu * nu / 2), prepend=0)
        mass = -np.diff(deficit(nu, k), prepend=1)
        pm, pv = np.eye(1, n)[0], np.eye(1, n)[0]
        for _ in range(t - 1):
            pm, pv = np.convolve(pm, mass)[:n], np.convolve(pv, volume)[:n]
        passes, total = np.cumsum(np.convolve(pm, mass)[:n]), np.cumsum(np.convolve(pv, volume)[:n])
        fine = np.convolve(pm, error(nu, k))[:n] <= EPS * passes
        best = min(best, (total / passes)[fine].min(initial=best))
    return best


def inverter(log_moment, centre):
    """Exact error and deficit of a cut at the level L, from the moments E R^s of the ratio, on the line Re s = centre."""
    s = centre + 1j * np.arange(0, 320, 0.5)
    weight = np.full(len(s), 0.5 / pi)
    weight[0] /= 2
    lm = log_moment(s)
    invert = lambda transform: lambda L: float(np.real(weight * transform * np.exp(lm - s * L)).sum())
    return invert(1 / s - 2 / (s + 0.5) + 1 / (s + 1)), invert(1 / s - 1 / (s + 1))


def spectra(n):
    rng = random.Random(1)
    for _ in range(n):
        c = np.zeros(N)
        c[rng.sample(range(N), TAU)] = rng.choices((-1, 1), k=TAU)
        yield np.abs(np.fft.fft(c * np.exp(1j * pi * np.arange(N) / N)))[1: N // 2 + 1] ** 2  # one root of each conjugate pair


def one_token_real(t, n=200):
    """One token as for f = None, key parts at (1.41, 6.3), with two levels that meet the error on each of n sampled challenges."""
    nu, rows = B0 * sqrt(t), []
    for x in spectra(n):
        moment = lambda s: -sum(m * np.log(1 - np.outer(s * s + s, t * r * r / w ** 2 * x)).sum(1) for m, r, w in ((5, 6.3, 124000), (6, 1.41, 24500)))
        rows.append((inverter(moment, 5.3 / nu), inverter(moment, 8 / nu)))

    def worst(l0, l1):
        out = 0
        for (e0, d0), (e1, d1) in rows:
            plain, held = 1 - d0(l0), d0(l0) - d1(l1)
            out = max(out, (plain * e1(l1) + (t - 1) * held * e0(l0)) / (plain * (plain + t * held)))
        return out

    best = float("inf")
    for k1 in np.arange(7.9, 8.5, 0.05):
        l1 = k1 * nu + nu * nu / 2
        if worst(6.2 * nu, l1) < EPS:
            l0 = brentq(lambda l0: log(worst(l0, l1) / EPS), 4.6 * nu, 6.2 * nu, xtol=1e-6)
            best = min(best, (1 + t * expm1(l1 - l0)) * exp(t * l0))
    return best


# Masked sums: M(e) >= (E q^2 - sqrt(e) |T^-1 (q^2 - E q^2)|) / E q(Z + B)^2 for each polynomial q. A search picks q.
def triple(i, j, k):
    s, odd = divmod(i + j + k, 2)
    return 0.0 if odd or s < max(i, j, k) else sqrt(factorial(i) * factorial(j) * factorial(k)) / (factorial(s - i) * factorial(s - j) * factorial(s - k))


PRODUCTS = np.array([[[triple(i, j, k) for j in range(14)] for i in range(14)] for k in range(27)])


def least_m(b, rho2, log_e):
    best = 1.0
    for j in range(2, 15):
        p = PRODUCTS[1:2 * j - 1, :j, :j] * (rho2 ** (-np.arange(1, 2 * j - 1) / 2) * 2 ** (log_e / 2))[:, None, None]
        shift = np.array([[comb(a, i) * b ** (a - i) * sqrt(factorial(i) / factorial(a)) if i <= a else 0 for i in range(j)] for a in range(j)])
        gram = shift @ shift.T

        def value(c):
            pc = p @ c
            v = pc @ c
            top, bottom = c @ c - np.linalg.norm(v), c @ gram @ c
            slope = (2 * c - 2 * (v @ pc) / np.linalg.norm(v)) / bottom - top * 2 * (gram @ c) / bottom ** 2
            return -top / bottom, -slope

        root = np.polynomial.hermite_e.hermeroots([0] * j + [1]).max()
        start = np.array([np.polynomial.hermite_e.hermeval(-root, [0] * i + [1]) / sqrt(factorial(i)) for i in range(j)])
        start /= np.linalg.norm(start)
        if value(start)[0] < 0:
            best = max(best, -minimize(value, start, jac=True, method="BFGS", options=dict(gtol=1e-10)).fun)
    return best


def banded(b, rho2, log_e, j=8, orders=30):
    """An upper end for M(e): a rule that drops on j - 1 bands of the score and keeps elsewhere, with its error. The bands start at the nodes of Gauss's
    rule, where they match 2j - 2 moments to first order. Gauss-Newton steps lower the damped error at a fixed pass rate, which rises in steps until the
    error passes e/2. The error sums the orders up to 30 at 80 digits and bounds the rest by E R^2 <= M^2 exp(b^2)."""
    b, rho, (nodes, weights) = mpf(b), mpf(rho2) ** 0.5, np.polynomial.hermite_e.hermegauss(j)
    slope, whole, err = mpf(nodes[-1]), integrals(-mp.inf, mp.inf, b, orders), 0
    ends = [x + s * b * (slope + x) * w / weights.sum() / (2 * mp.npdf(x)) for x, w in zip(nodes[1:], weights[1:]) for s in (-1, 1)]
    n = len(ends)
    kept = lambda: [whole[m] - mp.fsum(c) for m, c in enumerate(zip(*(integrals(low, high, b, orders) for low, high in zip(ends[::2], ends[1::2]))))]
    while err < mpf(2) ** (log_e - 1):
        for _ in range(25):
            now, system, right = kept(), mp.zeros(n + 1), mp.zeros(n + 1, 1)
            jacobian = mp.matrix([[(-1) ** k * mp.npdf(x - b) * rho ** m * h for m, h in enumerate(hermite(x, orders))] for k, x in enumerate(ends)])
            system[:n, :n], system[:n, n], system[n, :n] = jacobian[:, 1:] * jacobian[:, 1:].T, jacobian[:, 0], jacobian[:, 0].T
            right[:n, 0], right[n] = -jacobian[:, 1:] * mp.matrix([rho ** m * now[m] for m in range(1, orders + 1)]), mp.exp(-slope * b - b * b / 2) - now[0]
            step = mp.lu_solve(system, right)
            ends = [x + step[k] for k, x in enumerate(ends)]
            if mp.norm(step[:n, 0], mp.inf) < 1e-16:
                break
        now, slope = kept(), slope - 0.02
        err = (mp.fsum((rho ** m * now[m]) ** 2 for m in range(1, orders + 1)) + rho ** (2 * orders + 2) * mp.exp(b * b)) / now[0] ** 2
    assert ends == sorted(ends)
    return float(1 / now[0]), float(mp.log(err, 2))


def masked(t, f, b, variance, log_e):
    """Own coins on orthogonal shifts and on all angles, Theorem 4 (a) and (b), any test on free scores."""
    h = t - f
    rho2 = (1 - 2 * 1183 ** 2 / variance) / h
    m = least_m(b, rho2, log_e - log2(h))
    r = part_b = 1.0
    for i in range(f + 1):
        r *= least_m(b, rho2, log_e - log2(h) - log2(min(1, r))) - 1
        if r <= 0:
            break
        part_b += comb(t, i + 1) * r
    return (m ** t, least_m(b, rho2, log_e - 2 * log2(h)) ** t, sum(comb(t, i) * (m - 1) ** i for i in range(f + 2)), part_b,
            m ** f * least_m(b * sqrt(h), rho2, log_e))


room = lambda t, f, m: 1 / sum(comb(t, i) * (1 - 1 / m) ** i * m ** (i - t) for i in range(f + 2))

TS = (9, 13, 17)
print(f"b0 = {B0:.6f}\n\nHonest play, and all but one corrupt")
for t, bound, plain, token, real, band, seen, star, joint in zip(TS, (66, 1500, 60000), (75, 1900, 84000), (47, 620, 11600), (49, 660, 12600),
                                                                (31, 220, 1700), (10, 32, 101), (7.8, 16, 33), (4.5, 9, 18)):
    nu = B0 * sqrt(t)
    a, *rule = tokens(t, None, 1)
    at_least(f"T = {t}, Theorem 1", exp(t * one_party(t)), bound)
    about(f"T = {t}, plain cut", own_coins(t, 1, nu), plain)
    about(f"T = {t}, one token", a, token)
    about(f"T = {t}, one token, 200 real challenges", one_token_real(t), real)
    about(f"T = {t}, -log2 of its error beside T - 1 cheaters", -log2(token_error(t, t - 1, *rule)), 38)
    about(f"T = {t}, thresholds in bands", bands(t, nu), band)
    at_least(f"T = {t}, Theorem 5", theorem_5(t, nu), seen)
    at_least(f"T = {t}, no view holds a token", unseen(t, nu), star)
    about(f"T = {t}, joint cut", capped_inputs(t, 0), joint)

print("\nOther keys, eight cheaters")
about("nine of 17 hold the key", own_coins(9, 9, B0 * 3), 87)
about("nine parts add up to a hard key", own_coins(17, 9, B0 * sqrt(17) / 3), 43)

print("\nTable 1, T = 17")
nu, table = B0 * sqrt(17), {}
rules = {f: min(tokens(17, f, n) for n in range(f + 1, min(f + 5, 17))) for f in (0, 1, 2, 4, *range(8, 16))}  # one to four tokens more than f
for f, *printed in ((0, 16, 8800, 135000, 16, 18), (1, 129, 23500, 133000, 29, 34), (2, 640, 46200, 132000, 51, 63), (4, 6000, 95500, 129000, 157, 210),
                    (8, 43000, 121000, 121000, 1360, 2120), (16, 60000, 84000, 84000, 60000, 84000)):
    own = own_coins(17, 17 - f, nu)
    rule = rules[f][0] if f in rules else own
    table[f] = max(theorem_2(17, f), exp(17 * one_party(17)) if f == 16 else 0), rule, own, theorem_3(17, f), capped_inputs(17, f)
    for check, name, x, p in zip((at_least, about, about, at_least, about),
                                 ("tokens in view", "best rule with two levels", "own coins", "any test on free inputs", "hidden coin"), table[f], printed):
        check(f"f = {f}, {name}", x, p, **({"slack": 0.07} if check is at_least else {}))
about("f = 8, room under the bound of Theorem 1, with U/(1 - x)^2 in place of U", room(17, 8, exp(one_party(17))), 1.33)
at_least("T = 17, local tests", exp(max(17 * (kappa(17, k) + log(1 - gain(k))) + log(1 - 17 * gain(k)) for k in KS if 17 * gain(k) < 1)), 60000)
about("the same with the slack", exp(17 * one_party(17)) / table[8][0], 1.4)
about("f = 8, the best rule over the bound on tokens", table[8][1] / table[8][0], 2.8)
about("f = 1, own coins over the best rule", table[1][2] / table[1][1], 5.7)
at_most("f = 8 to 15, the largest gain of a rule on own coins, in percent", max(100 * (own_coins(17, 17 - f, nu) / rules[f][0] - 1) for f in range(8, 16)), 0.5, 0.3)
at_most("f = 1 to 8, hidden coin over the bound on tokens", max(capped_inputs(17, f) / theorem_2(17, f) for f in range(1, 9)), 1, 1)

print("\nTable 2, and two all-live rows beyond it: B, V and pass rates from specs/rime-wider.md and specs/all-live.md")
ROWS = (("ramp, 7 of 10", 7, 3, 0.0414, 66500000, 0.7794, 5.7, (4.7, 4.8, 4.7, 4.6, 3.0), (1.21, 1.24), 1.01),
        ("ramp, 13 of 19", 13, 6, 0.0419, 41600000, 0.8039, 17.1, (12.6, 13.3, 12.6, 11.9, 5.4), (1.35, 1.43), 1.01),
        ("ramp, 17 of 25", 17, 8, 0.0427, 33200000, 0.8092, 36.6, (24.1, 27.2, 24.1, 22.0, 7.8), (1.51, 1.66), 1.01),
        ("all-live, 17 of 25", 25, 16, 0.0447, 23337092, 0.8056, 222, (131, 155, 131, 105, 40), (1.70, 2.11), 1.01),
        ("all-live, stock, 5 of 9", 9, 4, 0.0863, 62471038, 0.6066, 90, (56, 59, 52, 49, 16), (1.71, 1.82), 1.11))
falls, apart = [], []
for name, t, f, b, variance, p, attempts, bounds, over, cap in ROWS:
    row, looser = masked(t, f, b, variance, -73), masked(t, f, b, variance, -64)
    about(f"{name}, table", p ** -t, attempts)
    for kind, x, printed in zip(("own coins", "own coins, all angles", "tokens (a)", "tokens (b)", "any test"), row, bounds):
        at_least(f"{name}, {kind}", x, printed)
    for kind, x, printed in zip("ab", row[2:4], over):
        at_most(f"{name}, table over ({kind})", p ** -t / x, printed, 0.06)
    at_most(f"{name}, gain over the best own coins under (a)", room(t, f, 1 / p), cap)
    falls += [1 - y / x for x, y in zip(row, looser)]
    apart.append(row[0] / row[3] - 1)
print(f"at 2^-64 the bounds fall by {min(falls):.2f} to {max(falls):.2f}; under (b) own coins and tokens lie {min(apart):.3f} to {max(apart):.3f} apart")
rho2 = (1 - 2 * 1183 ** 2 / 33200000) / 16
# One cheater among 17. The cap rises with M, so a bound on M gives its lower end and a rule its upper end. The second B is that of a ramp key at 17 of 25
# made for one cheater: at the row's V it goes with the root of the variance of a rest, which rime_wider_ramp.py minimises over the weights of estimates.
# Pieces are real Gaussians here (on a grid they need steps of 2^-11 or finer), and shifts are orthogonal and of full length, as Theorem 4 takes them.
with contextlib.redirect_stdout(io.StringIO()):
    optimum = runpy.run_path(str(Path(__file__).resolve().parent.parent / "variants" / "rime_wider_ramp.py"))["optimum"]
rest = {f: optimum(25, 17, f, [2, 3])["e"] for f in (1, 8)}
short = sqrt(rest[1] / rest[8])
about("a ramp key for one cheater, length of a rest over that of the row for eight", short, 0.33)
for name, b, low, high in (("at the B of the third row", 0.0427, 2.03, 2.06), ("on a key for one cheater", 0.0427 * short, 1.06, 1.07)):
    m, log_err = banded(b, rho2, -77)
    at_least(f"one cheater among 17, {name}, the cap from below", room(17, 1, least_m(b, rho2, -77)), low)
    report(log_err <= -77, f"one cheater among 17, {name}, a rule on seven bands meets the error 2^-77; log2 of its error", log_err)
    at_most(f"one cheater among 17, {name}, the cap from above", room(17, 1, m), high)

print("\nControls")
flat = inverter(lambda s: (s * s + s) * nu * nu / 2, 8 / nu)
report(abs(flat[0](8.2 * nu + nu * nu / 2) / error(nu, 8.2) - 1) < 1e-6, "the inversion returns the closed form at one length of shift", flat[0](8.2 * nu + nu * nu / 2))
report(all(row[0] <= row[1] and row[3] <= row[4] for row in table.values()), "no rule of Table 1 lies under its bound; rows", len(table))
at_will = max(token_error(17, f, *rules[f][1:], at_will=True) for f in (1, 2, 4, 8)) / EPS
report(at_will < 1, "corrupt holders who keep at will stay under the error at the levels of f = 1, 2, 4 and 8; share of the error", at_will)
at_will = token_error(17, 1, 3, 3.73, 8.3, at_will=True) / EPS
report(at_will > 1, "one such holder passes the error at three tokens and the levels 3.73 and 8.3; share of the error", at_will)
report(exp(17 * one_party(17, 2.0 ** -56)) < 30000, "Theorem 1 at the error 2^-56 falls under half of its count", exp(17 * one_party(17, 2.0 ** -56)))
m, log_err = banded(0.0427 * short, rho2, -77, 7)
report(m < least_m(0.0427 * short, rho2, -77) and log_err > -77, "a rule on six bands lies under the bound on M at 2^-77 and misses this error; log2 of its error", log_err)
even = lambda t, n, f: sum(comb(n - t, j) * comb(t - 1, n - t - j) / (n - t + 1 - j) ** 2 for j in range(n - t + 1)) / comb(n - f, n - t + 1)
holders = list(combinations(range(10), 4))
listed = sum(sum(i < 7 for i in u) ** -2 for u in holders if 0 in u) / sum(9 not in u for u in holders)
report(abs(listed / even(7, 10, 1) - 1) < 1e-9, "at 7 of 10 with one cheater a list of all holder sets returns the sum for a share under the even split", listed)
report(abs(rest[1] / even(17, 25, 1) - 1) < 1e-6 and rest[8] < even(17, 25, 8) / 6, "at 17 of 25 estimates leave this sum as it is for one cheater and cut it to a sixth for eight", rest[1])
report(least_m(0.0427, rho2 * 16 / 9, -110) > 1 / 0.8092, "at the error 2^-110 the bound on M passes the 1.236 of the table of 17 of 25", least_m(0.0427, rho2 * 16 / 9, -110))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(1 if failed else 0)
