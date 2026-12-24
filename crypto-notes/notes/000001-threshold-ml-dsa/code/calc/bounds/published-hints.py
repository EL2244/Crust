"""Figures for proofs/lower-bounds/published-hints.md and ideas/walls/published-hints.md, at the reference widths.

Run:  python3 published-hints.py              computes each figure and sets it beside the one in the text
      python3 published-hints.py --controls   shortens the key parts and changes the modulus and the weight of challenges;
                                              each check that these changes reach must then fail

Parts 1 to 3 evaluate the theorem of reject-gauss.md, Theorem 13 of reject-gap.md and the cuts of section 8, all in the
continuous Gaussian model, on the widths and the line of hard pairs that reject-gauss.md prints. Part 4 counts challenges
by their weight at one root, by a saddle point (an estimate) and on samples. Parts 5 and 6 put ML-DSA-65's sizes into the
conditions of the cited statements and leave out their terms in the security parameter. One count of part 5 is rough, as
source_error says. The counts at the best first width are in reject-widths.py.
"""
import functools
import sys
from math import ceil, e, exp, expm1, floor, lgamma, log, log1p, log2, log10, pi, sin, sqrt

import numpy as np
from scipy import integrate, optimize, special

from _gap_bounds import cuts, psi_squared

CONTROLS = "--controls" in sys.argv
SCALE = 0.8 if CONTROLS else 1
N, TAU, D, W_MIN, FIRST, SECOND = 256, 49, 2816, 11 / 140, 124000, 24500
LINE = [(a * SCALE, b * SCALE) for a, b in [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63)]]      # hard pairs (rho2, rho1)
NARROW, WIDE = LINE[1]                                             # the hard pair with the shortest shift
B0, GAMMA = 0.020277 * SCALE, 0.96465                              # rounded down, as in reject-gap-priced.py; the bounds take these
EXACT = sqrt(TAU * N * (5 * WIDE ** 2 / FIRST ** 2 + 6 * NARROW ** 2 / SECOND ** 2))      # the tests take this
STEPS, FINE = cuts(0.5), [k / 100 for k in range(400, 900)]        # cut-offs in steps of 0.05 and of 0.01
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
tail = lambda x: special.ndtr(-x)
V = lambda k: (k + 1 / k) / phi(k)
L = lambda k: k + k / (k * k + 2)
failed, count = [], 0


def holds(name, fact, moves=True):
    """A check that the controls do not reach is left out of their run."""
    global count
    if moves or not CONTROLS:
        count += 1
        print(("ok   " if fact else "FAIL ") + name)
        if not fact:
            failed.append(name)


def near(name, x, printed, digits, moves=True):
    """The text's figure is x at this many significant digits, rounded to the nearest."""
    unit = 10.0 ** (floor(log10(abs(printed))) - digits + 1)
    holds(f"{name}: {x:.6g} for {printed:g}", abs(x - printed) <= unit / 2, moves)


def least(name, x, printed):
    """The text's figure is a lower bound: at most x, and within 1% of it."""
    holds(f"{name}: {x:.6g}, at least {printed:g}", printed <= x < 1.01 * printed)


@functools.cache
def psi_norm(k):
    """The norm of psi in Theorem 13, by a faster quadrature than that of _gap_bounds.py, rounded up."""
    below = lambda y: exp(2 * special.log_ndtr(y) + y * y / 2) * sqrt(2 * pi)
    above = lambda y: phi(y) * (1 / phi(k) - exp(special.log_ndtr(-y) + y * y / 2) * sqrt(2 * pi)) ** 2
    ends = sorted({-40, -4, 0, k / 2, k - 1, k - 0.3, k})
    total = sum(integrate.quad(below, a, b, epsabs=0, epsrel=1e-10)[0] for a, b in zip(ends, ends[1:]))
    return sqrt((total + integrate.quad(above, k, k + 30, epsabs=0, epsrel=1e-10, points=[k + 0.3, k + 1, k + 4])[0]) * (1 + 1e-8))


def bound(t, eps, budget=0.0, q=1.0, b0=B0, gamma=GAMMA, ks=STEPS):
    """Attempts by Theorem 13 at the best cut-off. With budget 0 it is the key-free theorem."""
    x = lambda k: sqrt(eps) * (1 + sqrt(V(k))) + (sqrt(budget / (4 * q)) * (1 + psi_norm(k)) if budget else 0)
    return exp(max([0.0] + [t * (min(2, L(k) * sqrt(gamma * t) * b0) + 2 * log1p(-x(k))) for k in ks if x(k) < 1]))


def cut(b, k, levels):
    """On a shift of length b, keep z with chance min(1, ratio/M), for the ratio of the centred to the shifted density and
    M = exp(k b + b^2/2). With two levels, M = exp(b^2/2) on the side <z, shift> >= 0, where the ratio stays under it.
    The simulation is the centred density over M. Gives the pass chance and the squared Hellinger error."""
    low = exp(-k * b - b * b / 2)
    return (tail(k + b) + low * (0.5 - tail(k)) + (low if levels == 1 else exp(-b * b / 2)) / 2,
            tail(k + b) + low * tail(k) - 2 * sqrt(low) * exp(-b * b / 8) * tail(k + b / 2))


def edge(t, eps, levels=1):
    """The k at which the error is eps times the test's own pass chance."""
    b = EXACT * sqrt(t)
    return optimize.brentq(lambda k: log(cut(b, k, levels)[1] / cut(b, k, levels)[0] / eps), 0.01, 9.5)


def cut_one_length(t, eps, levels=1):
    """Row (c): attempts for a pass."""
    return cut(EXACT * sqrt(t), edge(t, eps, levels), levels)[0] ** -t


def cut_by_quadrature(b, k, side):
    """The test with two levels, from its rule, with the upper level where side * z >= 0."""
    target = lambda z: phi(z) * exp(-b * b / 2 - (0 if side * z >= 0 else k * b))
    kept = lambda z: min(phi(z - b), target(z))
    return [integrate.quad(f, -12, 12, points=[-k, 0])[0] for f in (kept, lambda z: (sqrt(kept(z)) - sqrt(target(z))) ** 2)]


def cut_every_challenge(t, eps):
    """Row (d): the cut with the moment bound of reject-gauss.md that holds for every challenge, at the best order s."""
    theta, best = [(5, t * WIDE ** 2 / FIRST ** 2), (6, t * NARROW ** 2 / SECOND ** 2)], []
    for s in range(1, 600):
        if (s * s + s) * max(v for _, v in theta) * TAU ** 2 >= 1:
            break
        moment = -sum(m * N / (2 * TAU) * log1p(-(s * s + s) * v * TAU ** 2) for m, v in theta)
        zeta = eps * (e * s) ** 2 / (1 + eps * (e * s) ** 2)
        best.append(-t * ((log(zeta) - moment) / s + log1p(-zeta)))
    return exp(min(best))


holds("the two quadratures of the norm of psi agree", all(abs(psi_norm(k) ** 2 / psi_squared(k) - 1) < 1e-6 for k in (1, 4, 5.5, 8)), False)
print("1. Caps: Tables 1 and 2 of section 8 and the rows of section 6; bounds at cut-offs in steps of 0.05")
for bits, a, b, c, d in [(64, (60940, 4), (32880, 4), (83710, 4), (1935000, 4)), (56, (22900, 4), (11290, 4), (31080, 4), (419200, 4)),
                         (48, (7838, 4), (3393, 4), (10490, 4), (85000, 3)), (40, (2359, 4), (834, 3), (3119, 4), (15730, 4)),
                         (32, (590, 3), (143, 3), (771, 3), (2545, 4)), (24, (108, 3), (8.1, 2), (142, 3), (331, 3)),
                         (20, (37, 2), None, (51, 2), (119, 3))]:
    q = 2.0 ** bits
    near(f"Q = 2^{bits}, T = 17, key-free", bound(17, 1 / q), *a)
    if b:
        near(f"Q = 2^{bits}, T = 17, split", bound(17, 1 / q, D, q), *b)
    else:
        holds(f"Q = 2^{bits}, T = 17, split: the bound allows one attempt", bound(17, 1 / q, D, q) == 1, False)
    near(f"Q = 2^{bits}, T = 17, cut on one length", cut_one_length(17, 1 / q), *c)
    near(f"Q = 2^{bits}, T = 17, cut for every challenge", cut_every_challenge(17, 1 / q), *d)
q = 2.0 ** 40
for t, a, b, c, none in [(3, 1.73, 1.59, 1.76, 2.21), (5, 3.30, 2.77, 3.43, 5.61), (9, 18.8, 12.5, 20.8, 66.9), (13, 173, 85.5, 207, 1536),
                         (25, 1212000, 195700, 2039000, 383300000)]:
    digits = 4 if t == 25 else 3
    near(f"Q = 2^40, T = {t}, key-free", bound(t, 1 / q), a, digits)
    near(f"Q = 2^40, T = {t}, split", bound(t, 1 / q, D, q), b, digits)
    near(f"Q = 2^40, T = {t}, cut on one length", cut_one_length(t, 1 / q), c, digits)
    near(f"Q = 2^64, T = {t}, key-free", bound(t, 2.0 ** -64), none, 4 if t >= 13 else 3)
near("a cap of 2^40 divides the key-free bound by", bound(17, 2.0 ** -64) / bound(17, 2.0 ** -40), 26, 2)
near("a cap of 2^32 divides it by", bound(17, 2.0 ** -64) / bound(17, 2.0 ** -32), 103, 3)
near("key-free over split at 2^64", bound(17, 2.0 ** -64) / bound(17, 2.0 ** -64, D, 2.0 ** 64), 1.85, 3)
near("key-free over split at 2^40", bound(17, 1 / q) / bound(17, 1 / q, D, q), 2.8, 2)


def released(rule, power):
    """The least count a of attempts at T = 17 that the rule gives for Q = 2^40 a^power."""
    a = 1.0
    for _ in range(60):
        a = rule(1 / (2.0 ** 40 * a ** power))
    return a


near("2^40 signatures, no announce round, key-free bound", released(lambda eps: bound(17, eps), 16 / 17), 15800, 3)
near("   cut on one length", released(lambda eps: cut_one_length(17, eps), 16 / 17), 22760, 4)
near("   every attempt charged, key-free bound", released(lambda eps: bound(17, eps), 1), 18040, 4)
near("   every attempt charged, cut on one length", released(lambda eps: cut_one_length(17, eps), 1), 26150, 4)

print("2. Budgets, weights of challenges and one width, at T = 17")
q, r = 2.0 ** 64, 2.0 ** 40
for nats, a, b in [(10, 41000, 29350), (44, 31570, 25750), (133, 25850, 22600), (2.0 ** -8, 150600, 35020)]:
    near(f"error {nats:g}/Q, key-free", bound(17, nats / q), a, 4)
    near(f"error {nats:g}/Q, split", bound(17, nats / q, D, q), b, 4)
near("a split up to a divergence of 1", bound(17, (1 + 1) ** 2 / q, D, q), 31070, 4)
for bits, printed in ((32, 33300), (44, 31800), (64, 30000)):
    near(f"a leak of {bits} bits charged as an error", bound(17, (1 + sqrt(bits * log(2))) ** 2 / q), printed, 3)
for weight, a, b in [(15.7, (46470, 4), (1467, 4)), (47.5, (51025, 5), (1715, 4))]:
    near(f"weight {weight:g}, Q = 2^64", bound(17, 1 / q, D / weight, q), *a)
    near(f"weight {weight:g}, Q = 2^40", bound(17, 1 / r, D / weight, r), *b)
print("   lower bounds, at cut-offs in steps of 0.01")
least("key-free, Q = 2^64", bound(17, 1 / q, ks=FINE), 60940)
least("key-free, Q = 2^40", bound(17, 1 / r, ks=FINE), 2359)
for weight, a, b in [(1, 32880, 834), (2, 36400, 980), (9, 43900, 1330), (32, 49400, 1630), (2 * TAU, 53300, None)]:
    least(f"weight {weight}, Q = 2^64", bound(17, 1 / q, D / weight, q, ks=FINE), a)
    if b:
        least(f"weight {weight}, Q = 2^40", bound(17, 1 / r, D / weight, r, ks=FINE), b)
least("a budget on the 1,536 coordinates of the error", bound(17, 1 / q, 6 * N, q, ks=FINE), 35900)
(a, b), (c, d) = LINE[2], LINE[3]
slope = log(d / b) / log(c / a)
same = exp((log(d) - slope * log(c)) / (1 - slope))                # the point of the line with one width on both blocks
least("one width on both blocks is hard from", same, 2.57)
one, two = (TAU * N * m * (floor(100 * same) / 100) ** 2 / s ** 2 for m, s in ((5, FIRST), (6, SECOND)))
w = one / (one + two)
x = bound(17, 1 / q, D, q, sqrt(one + two), (1 - 2 * TAU * w / 5 / N) ** w * (1 - 2 * TAU * (1 - w) / 6 / N) ** (1 - w), FINE)
holds(f"   the split bound at this width, rounded down: {x:.4g}, over 3,000,000", x > 3e6)

print("3. Splits on Gaussian key parts: one exponent for all parties, each with its worst budget, its own cut-off and the better form")


@functools.cache
def worst_party(level, q, steps=256, top=18):
    """The largest x_j over all budgets B_j at kappa = level sqrt(Gamma T) b0. On a step of the grid the first form reads the range
    of kappa at the lower end and the budget at the upper end, and the second form takes any B' of the grid up to the lower end.
    Cut-offs are rounded up to a multiple of 0.001, which lowers the counts by about 0.1%."""
    grid = [0.0] + [2 ** (i / steps) for i in range(-4 * steps, top * steps + 1)]

    def x(stretch_at, budget):
        need = level / (1 + stretch_at / 256) ** (W_MIN / 2)
        k = ceil(1000 * optimize.brentq(lambda k: L(k) - need, 1.5, 10) + 1e-6) / 1000      # a cut-off with L(k) >= need
        return sqrt(1 / q) * (1 + sqrt(V(k))) + sqrt(budget / (4 * q)) * (1 + psi_norm(k))
    worst, second = 0.0, float("inf")
    for low, high in zip(grid, grid[1:]):
        second = min(second, x(low, low + D))
        worst = max(worst, min(x(low, high), second))
    return max(worst, second)


def gaussian_keys(t, q, levels, steps=256):
    """Each level gives a bound. Those passed here lie near the best."""
    values = ((level * sqrt(GAMMA * t) * B0, worst_party(level, q, steps)) for level in levels)
    return exp(max(t * (kappa + 2 * log1p(-x)) for kappa, x in values if x < 1 and kappa <= 2))


near("Q = 2^40, T = 9", gaussian_keys(9, r, (5.69,)), 16.1, 3)
near("Q = 2^40, T = 13", gaussian_keys(13, r, (5.76, 5.764)), 136, 3)
least("Q = 2^40, T = 17", gaussian_keys(17, r, (5.76, 5.764)), 1690)
least("Q = 2^64, T = 17", gaussian_keys(17, q, (8.075, 8.08)), 55700)
coarse = gaussian_keys(17, r, (5.76, 5.764), 1)
holds(f"control, steps of a factor 2 cover the budgets at a loss: {coarse:.5g}, under 1690", coarse < 1690, False)

print("4. The weight |c(zeta)|^2 / tau of a challenge at one root")
tau = 39 if CONTROLS else TAU
near("largest weight", sin(tau * pi / 512) ** 2 / (tau * sin(pi / 512) ** 2), 47.5, 3)
square = 1 + 64 ** 2 / tau ** 2                                    # mean of the squared weights over 128 pairs, under the filter
near("mean square under the filter", square, 2.706, 4)
near("largest weight under the filter", 1 + sqrt(127 * (square - 1)), 15.7, 3)
choices = lgamma(N + 1) - lgamma(tau + 1) - lgamma(N + 1 - tau)
near("log2 of tries for the largest weight at one root", choices / log(2) + tau - log2(2 * N), 216, 3)
turns = np.exp(1j * pi * np.arange(2 * N) / N)                     # the powers of the root


def sums(x):
    """Row i: ln of the elementary symmetric sums of cosh(x Re zeta^j) over the places j >= i."""
    rows = np.full((N + 1, tau + 1), -np.inf)
    rows[:, 0] = 0
    for i in range(N - 1, -1, -1):
        rows[i, 1:] = np.logaddexp(rows[i + 1, 1:], rows[i + 1, :-1] + log(np.cosh(x * turns[i].real)))
    return rows


cumulant = lambda x: sums(x)[0, tau] - choices                     # ln of the mean of exp(x Re c(zeta))


def saddle(weight, h=1e-3):
    """The tilt, and log2 of the chance that the weight at one fixed root is at least this, by a saddle point in the plane."""
    radius = sqrt(tau * weight)
    x = optimize.brentq(lambda x: (cumulant(x + h) - cumulant(x - h)) / (2 * h) - radius, 0.01, 60)
    second = (cumulant(x + 10 * h) - 2 * cumulant(x) + cumulant(x - 10 * h)) / (100 * h * h)
    return x, (cumulant(x) - x * radius + log(radius / (x * second)) / 2) / log(2)


def tilted(weight, rng, runs=50000):
    """The same chance on challenges drawn with weight exp(x Re c(zeta)). The 512 turns c -> c X^j keep the distribution,
    so each draw counts by the mean of this weight over its turns. Gives hits, the chance and its standard error."""
    x = saddle(weight)[0]
    rows, left, value = sums(x), np.full(runs, tau), np.zeros(runs, complex)
    for i in range(N):
        a = x * turns[i].real
        take = (left > 0) & (rng.random(runs) < np.exp(log(np.cosh(a)) + rows[i + 1, left - 1] - rows[i, left]))
        value += take * np.where(rng.random(runs) < special.expit(2 * a), 1, -1) * turns[i]
        left -= take
    mean = np.concatenate([special.logsumexp(x * np.outer(v, turns).real, axis=1) for v in np.split(value, runs // 5000)]) - log(2 * N)
    terms = (np.abs(value) ** 2 >= tau * weight) * np.exp(cumulant(x) - mean)
    return int((terms > 0).sum()), terms.mean(), terms.std() / sqrt(runs)


rng, runs, roots = np.random.default_rng(1), 400000, []
for _ in range(runs // 20000):
    c = np.zeros((20000, N))
    np.put_along_axis(c, np.argpartition(rng.random((20000, N)), tau, axis=1)[:, :tau], rng.choice((-1.0, 1.0), (20000, tau)), axis=1)
    roots.append((np.abs(np.fft.fft(c * turns[:N], axis=1)) ** 2 / tau >= 9).sum(axis=1))
roots = np.concatenate(roots)                                      # for each challenge, the roots with a weight of 9 or more
kept = int((roots == 0).sum())
near(f"per cent of challenges with all weights under 9 ({kept} of {runs}, error {100 * sqrt(kept * (runs - kept) / runs) / runs:.3f})",
     100 * kept / runs, 99.0, 3)
near("log2 of the chance of weight 9 at one root, saddle point", saddle(9)[1], -13.6, 3)
near(f"   on the same samples, over all roots ({roots.sum() // 2} pairs of roots, error {roots.std() / sqrt(runs) / roots.mean() / log(2):.3f})",
     log2(roots.mean() / N), -13.6, 3)
near("log2 of the chance of weight 32 at one root, saddle point", saddle(32)[1], -61.6, 3)
for weight, printed in ((9, -13.6), (32, -61.6)):
    hits, chance, error = tilted(weight, rng)
    holds(f"   weight {weight} on tilted samples ({hits} of 50000): {log2(chance):.3f}, error {error / chance / log(2):.3f}, within 0.1 of {printed}",
          abs(log2(chance) - printed) < 0.1)

print("5. Proposition 4: the cited conditions at n = 256, rank 5 and six rows")
q, eta = (2 ** 31 - 1, 2) if CONTROLS else (8380417, 4)
n1, rows, lq, spread = 5 * N, 6 * N, log2(q), sqrt(eta * (eta + 1) / 3)
guess = lambda dev: log2(sum(exp(-i * i / (2 * dev * dev)) for i in range(-400, 401)))      # min-entropy of one coefficient
stock, shannon, minimum = n1 * log2(2 * eta + 1), n1 * log2(WIDE * sqrt(2 * pi * e)), n1 * guess(WIDE)
holds("q splits fully: q = 1 modulo 512", q % 512 == 1)
near("log2 q", lq, 23.0, 3)
near("bits of a stock key part", stock, 4058, 4)
near("   for each coefficient", stock / n1, 3.17, 3)
near("bits of a Gaussian key part, Shannon", shannon, 6020, 3)
near("   for each coefficient", shannon / n1, 4.7, 2)
near("bits of a Gaussian key part, min-entropy", minimum, 5096, 4)
near("   for each coefficient", minimum / n1, 4.0, 2)
near("Brakerski and Doettling, Theorem 1.1: dimension, stock", floor(stock / lq), 176, 3)
near("   Gaussian, by min-entropy", floor(minimum / lq), 221, 3)
lossiness = lambda s: -n1 * log1p(-4 * eta / (2 * eta + 1) * tail(sqrt(2 * pi) / (2 * s))) / log(2)      # stock part, noise exp(-pi x^2 / s^2)
near("   growth of the error at dimension 100", optimize.brentq(lambda s: lossiness(s) - 100 * lq, 0.05, 1e4) * sqrt(rows) if stock > 100 * lq else 1, 195, 3)
for name, norm, printed in (("largest", eta * sqrt(n1), (143, 13.3, 304)), ("typical", spread * sqrt(n1), (92, 12.7, 319))):
    near(f"   Theorem 4.1 at C gamma = 1, {name} norm", norm, printed[0], len(str(printed[0])))
    near("      bits for each dimension of the source", log2(2 * sqrt(n1) * norm), printed[1], 3)
    near("      dimension", floor(stock / log2(2 * sqrt(n1) * norm)), printed[2], 3)
x = lossiness(spread * sqrt(2 * pi / rows))
holds(f"   lossiness where the error has ML-DSA-65's width: {x:.1e} bits, near zero", x < 1e-6, False)
near("Lin and others, Theorem 1: bits for each rank", N * lq, 5888, 4)
near("   rank, stock (also Boudgoust and others, short secrets, Theorem 3.1)", stock / (N * lq), 0.69, 2)
near("   rank, Gaussian", minimum / (N * lq), 0.87, 2)
near("   Theorem 2: rank at a fully split q", 5 * lq / (N * log2(q + 1)), 0.02, 1, False)
for rank, printed in ((1, (10, 2)), (2, (235, 3)), (3, (5700, 2))):
    near(f"   deviation that meets the term at rank {rank}", q ** (rank / 5) / sqrt(2 * pi), *printed)
near("short secrets, Theorem 3.2: q must pass the power 256 of", eta * sqrt(N), 64, 2)
gamma = 2 ** (1 / 9) * N * q ** (4 / (9 * N))
near("module NTRU, Corollary 5.2: bits for each coefficient", log2(5 * gamma * log2(N)), 13.5, 3, False)
smooth = sqrt(N) * sqrt(log(2 * N * (1 + 2.0 ** 64)) / pi)          # smoothing width of the ring at 2^-64, canonical embedding
width = 2 ** 1.5 * (gamma * 5 * log2(N) * smooth) * N * sqrt(rows) * 5 * log2(N)
near("   log10 of the output error", log10(width), 12, 2, False)
holds(f"   as a deviation of coefficients: {width / sqrt(2 * pi * N):.2g}, over q", width / sqrt(2 * pi * N) > q, False)


def source_error(devs, entropy, rank, room):
    """Boudgoust, Jeudy, Tairi and Wen, Theorems 4.1 and 5.1: the largest deviation of the source's error at which the entropy
    passes the count by 'room' bits. Rough, and in favour of the reduction: their ball holds all of [I | Y] x, and the count
    here is the entropy of a normal vector with the variances of [I | Y] x, at the better order of the two blocks."""
    best = 0.0
    for order in (sorted(devs), sorted(devs, reverse=True)):
        own, rest = order[:6 + rank], order[6 + rank:]
        need = lambda s: sum(N * log2(sqrt((p * p + s * s * N * sum(v * v for v in rest)) * 2 * pi * e)) for p in own) - entropy + room
        if need(0) < 0:
            best = max(best, optimize.brentq(need, 0, 100))
    return best


for room in (192, 0):
    found = [max(source_error([spread] * 11, 11 * N * log2(2 * eta + 1), k, room),
                 source_error([WIDE] * 5 + [NARROW] * 6, N * (5 * guess(WIDE) + 6 * guess(NARROW)), k, room)) for k in (1, 2, 3, 4)]
    holds(f"general distributions, {room} bits of room: widest error of a source of rank 1 to 4: " + " ".join(f"{v:.3f}" for v in found) + ", under 0.1",
          max(found) < 0.1, False)
x = source_error([3000] * 11, 11 * N * log2(3000 * sqrt(2 * pi)), 1, 192)
holds(f"   control, key parts of deviation 3000 allow {x:.2f}, over 0.1", x > 0.1, False)
near("Micciancio, Theorem 3.1: dimension", floor(n1 / lq - 1), 54, 2)

print("6. Propositions 3 and 5: smoothing, one sign and exact hints")
dual = lambda s: expm1(N * log1p(2 * sum(exp(-pi * s * s * i * i) for i in range(1, 20))))      # epsilon at which Z^256 is smoothed at s
near("Hint-MLWE, log2 of (d + m) 2 epsilon at the narrow deviation, the theorem's form", log2(11 * 2 * dual(NARROW * sqrt(2 * pi) / sqrt(2))), -14.8, 3)
near("   with a wide rest", log2(11 * 2 * dual(NARROW * sqrt(2 * pi))), -43.2, 3)
least("the one-sided test at T = 17", (2 * exp(17 * B0 ** 2 / 2)) ** 17, 139000)
x = cut_one_length(17, 2.0 ** -64, 2)
near(f"a test with two levels at T = 17, error 2^-64, edge {edge(17, 2.0 ** -64, 2):.3f}, pass chance of a signer {x ** (-1 / 17):.3f}", x, 116, 3)
meets = lambda side: all(abs(u / v - 1) < 1e-6 for u, v in zip(cut(1, 2, 2), cut_by_quadrature(1, 2, side)))
holds("   its closed forms meet a quadrature of the rule at b = 1, k = 2; control, with the sides swapped they do not", meets(1) and not meets(-1), False)
for hints, printed in ((1, -84), (2, -60), (3, -36), (4, -13)):
    near(f"Alperin-Sheriff and Apon, Corollary 3.7: log2 of t n / q^(5 - t) at t = {hints}", log2(hints * N) - (5 - hints) * lq, printed, 2)
near("hints in Z_q that 192 bits can guess", 192 / lq, 8, 1)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
