"""Scores of Glaze with a widened latent (proofs/glaze-shaped.md): freedom from the key, the best score of a cheater, a kappa that is too small, opened nonces, and Lemmas W1 (c) and W2 (a), (b).

Run: python3 glaze_shaped_scores.py   (under a minute)
All values are real numbers in floating point. Scores are drawn in the basis of the roots, where kappa is diagonal, so no nonce and no signature is formed.
Opened nonces are normal vectors, and their covariance at a root is drawn at once from its Wishart distribution.
The shells and the comb are those of code/glaze/core/src/tables.rs. Q_a delta is the inversion integral of glaze_z.py, with the moments of Lemmas W1 and W3.
The sampled moments of a cheater and their envelope read one formula for the best radius, so their match tests the integral and not the lemma.
"""
import math
import os
import re

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfc, gammaln
from scipy.stats import ks_2samp

from _glaze_rows import table_3

TABLES = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "glaze", "core", "src", "tables.rs")).read()
array = lambda name: np.array([int(x) for x in re.search(r"pub const %s: \[\w+; \d+\] = \[(.*?)\];" % name, TABLES, re.S).group(1).replace(",", " ").split()])
LN2, P = math.log(2), 240 * 8380417 * 2 ** 13 + 1
UNIT, MARGIN, BETA, R1 = LN2 / (3 * 2 ** 37), 0.0038, 1 + 5 / 2 ** 12, 2.0 ** -14
LOW, HIGH, COMB, CHANCE = array("LOW") / 1024, array("HIGH") / 1024, array("COMB") * UNIT, np.array([1 / 32] * 31 + [1 / 1024] * 32)
LOG_CU = gammaln(128.5) - gammaln(128) - 0.5 * math.log(math.pi)
check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
constant = lambda B, t: 128.5 * math.log1p(t) - B * B / (2 * (1 + t))


# Freedom from the key.
def challenge(rng):
    """The squares of an admissible challenge at the roots, near the bound on their spread."""
    while True:
        c = np.zeros(256)
        c[rng.choice(256, 49, replace=False)] = rng.choice([-1.0, 1.0], 49)
        power = abs(np.fft.fft(c * np.exp(1j * np.pi * np.arange(256) / 256))[1:129]) ** 2
        if 44.5 < np.sqrt(((power - 49) ** 2).mean()) <= 44.76:
            return power


def scores(rng, kappa2, power, form, B, t, count=400000):
    """Scores of one rest. Each coordinate has a widening of its own, and the part of k on it grows with this widening."""
    k = np.sqrt(np.repeat(kappa2 * power / 256, 2))
    pad, ts = math.sqrt(B * B - k @ k), np.full(257, t)
    if form == "plain pad":
        ts[256] = 0
    if form == "pad widened on its own":
        ts[256] = 0.3
    if form == "flat form":
        ts[:256] = np.repeat(t * kappa2 / (B * B / 49 / 1.4), 2)
    k = np.append(k, pad) * np.sqrt((1 + ts) / (1 + t))
    draw = lambda g: -g @ k - (g * g) @ ts / 2 + np.log1p(ts).sum() / 2 - (k * k / (1 + ts)).sum() / 2
    return np.concatenate([draw(rng.normal(size=(50000, 257))) for _ in range(count // 50000)]), pad


def totals(B0, t, on_pad):
    """log2 of the chi-square distance between the sums of an exponential and one score, for no pad and for a third of B^2 on the pad."""
    x, w = np.linspace(-1.5, 1.5, 6001), np.linspace(0, 14 / B0, 2801)
    s, half = 1j * w, np.append(0.5, np.ones(2800))
    part = lambda b2, t, d: s * d / 2 * math.log1p(t) - d / 2 * np.log(1 + s * t) + s * s * b2 * (1 + t) / (2 * (1 + s * t)) - s * b2 / 2
    density = lambda pad2: (np.exp(part(B0 ** 2 - pad2, t, 256) + part(pad2, on_pad, 1) - 1j * np.outer(x, w)).real @ half) * w[1] / math.pi
    p, q = density(0.0), density(B0 ** 2 / 3)
    p, q = (np.exp(-x) * np.cumsum(np.exp(x) * np.where(q > 1e-9, y, 0)) * (x[1] - x[0]) for y in (p, q))
    return math.log2(((p - q)[q > 1e-9] ** 2 / q[q > 1e-9]).sum() * (x[1] - x[0]))


# Cheaters. square is None if the square reads the radius of the product. Else it gives the radius that the square reads, from the lower end of the shell.
def best(x, t, low, high, square=None):
    """The largest value of rho x - t rho'^2 / 2 that the relation admits in this shell."""
    if square:
        return np.where(x > 0, high, low) * x - t * square(low) ** 2 / 2
    r = np.clip(x / t, low, high)
    return r * x - t * r * r / 2


def cheater(s, B, t, square=None, margin=MARGIN, dither=True):
    """ln E exp(s a+) for one cheater, by Gauss-Legendre sums between the kinks."""
    nodes, weights = np.polynomial.legendre.leggauss(120)
    sg, terms = math.sqrt(math.pi / 2) * BETA * B * 2.0 ** -14 * dither, []
    for low, high, chance in zip(LOW, HIGH, CHANCE):
        cuts = [-0.9, 0.0, 0.9] if square else [-0.9, min(t * low / BETA / B, 0.9), min(t * high / BETA / B, 0.9), 0.9]
        spans = [(a, b) for a, b in zip(cuts, cuts[1:]) if b - a > 1e-15]
        u = np.concatenate([(a + b) / 2 + (b - a) / 2 * nodes for a, b in spans])
        lw = np.concatenate([np.log((b - a) / 2 * weights) for a, b in spans]) + LOG_CU + 127 * np.log1p(-u * u)
        g = (np.exp((s * high * sg) ** 2 / 2) * erfc(-s * high * sg / math.sqrt(2)) + np.exp((s * low * sg) ** 2 / 2) * erfc(s * low * sg / math.sqrt(2))) / 2
        e = np.outer(s, best(BETA * B * u, t, low, high, square)) + lw
        top = e.real.max(1)
        terms.append(math.log(chance) + np.log(g) + top + np.log(np.exp(e - top[:, None]).sum(1)))
    top = np.array(terms).real.max(0)
    return top + np.log(np.exp(np.array(terms) - top).sum(0)) + s * (constant(B, t) + margin)


def honest(s, B, t): return s * constant(B, t) - 128.5 * np.log(1 + s * t) + s * s * B * B / (2 * (1 + s * t)) + (s * s - s) * R1 * R1 / 2


def lack(T, B, t, near, square=None):
    """log2 of Q_a delta as a function of the level, for one honest signer and T - 1 cheaters, on the line through the saddle point for a level near this one."""
    f = lambda s: honest(s, B, t) + (T - 1) * cheater(s, B, t, square)
    g = 9.2 / (B * math.sqrt(T))
    s = np.linspace(max(2, 0.6 * g), 1.6 * g, 21).astype(complex)
    w = np.linspace(0, 14 / (B * math.sqrt(T)), 281)
    s = s[np.argmin((f(s) - s * near - np.log(s * (s - 1))).real)].real + 1j * w
    r = np.exp((1 - s) * LN2)
    log = f(s) + np.log(np.exp(np.outer(s, COMB)).mean(1) * r / (2 * (1 - r) * s))

    def at(level):
        e = log - s * level
        y = np.exp(e - e[0].real).real
        return (e[0].real + math.log((y.sum() - y[0] / 2 - y[-1] / 2) * w[1] / math.pi)) / LN2 + 72
    return at


# Opened nonces.
def line(rng, d, more, count, roots=4096):
    """count nonces on d polynomials, in units of Sigma, with the variance 1 + more on the line of the rest. Gives the mean squared overlap of the top eigenvector with this line."""
    A = np.tril(rng.normal(size=(roots, d, d)) + 1j * rng.normal(size=(roots, d, d)), -1) / math.sqrt(2)
    A[:, range(d), range(d)] = np.sqrt(rng.gamma(count - np.arange(d), size=(roots, d)))
    A[:, 0] *= math.sqrt(1 + more)
    return (abs(np.linalg.eigh(A @ A.conj().transpose(0, 2, 1))[1][:, 0, -1]) ** 2).mean()


# Lemmas W1 (c) and W2 (a) by integrals over matrices.
def matrices(rng, t, centre=True, d=8, m=3):
    """A ring of degree d and m polynomials. Gives the log mass after the tilt less ln phi_Sigma(y + c x), and pairs of ln M_phi by matrices and by the formula."""
    ring = lambda v: np.array([[v[(i - j) % d] * (1 if i >= j else -1) for j in range(d)] for i in range(d)])
    gauss = lambda A, b: -np.log(np.linalg.eigvals(A)).sum() / 2 + b @ np.linalg.solve(A, b) / 2
    dev = rng.uniform(1, 3, m)
    X = np.vstack([ring(rng.normal(size=d) * 0.2) for _ in range(m)])
    S = np.diag(np.repeat(dev ** 2, d))
    G, R = X.T @ np.linalg.inv(S) @ X, ring(rng.normal(size=d))
    R = R.T @ R
    w, V = np.linalg.eigh((1 + t) * G / 0.9 + R * 0.3 * np.trace(G) / np.trace(R))
    K = V @ np.diag(np.sqrt(w)) @ V.T
    Ki, c = np.linalg.inv(K), rng.choice([-1.0, 0, 1.0], d)
    k = np.append(K @ c, math.sqrt(0.05))
    F, Sn = np.hstack([(1 + t * centre) * X @ Ki, np.zeros((m * d, 1))]), S - (1 + t) * X @ Ki @ Ki @ X.T
    Sni, Ct, y = np.linalg.inv(Sn), (d + 1) / 2 * math.log1p(t) - k @ k / (2 * (1 + t)), rng.multivariate_normal(-X @ c, S)
    mass = lambda z: z * Ct + gauss((1 + z * t) * np.eye(d + 1) + F.T @ Sni @ F, F.T @ Sni @ y - z * k) - y @ Sni @ y / 2 - np.linalg.slogdet(Sn)[1] / 2
    target = -(y + X @ c) @ np.linalg.solve(S, y + X @ c) / 2 - np.linalg.slogdet(S)[1] / 2
    U, white = np.linalg.eigh(G + 0.37 * K)[1], np.diag(1 / np.repeat(dev, d))      # a basis in which G and kappa are diagonal
    Y = white @ X @ U
    a, p = np.append(np.sqrt((1 + t) * np.diag(U.T @ Ki @ G @ Ki @ U)), 0), np.append((Y / np.linalg.norm(Y, axis=0)).T @ white @ (y + X @ c), 0)
    v, kj = 1 - a * a, np.append(U.T @ k[:d], k[d]) * (1 + t) ** -1.5 + t / (1 + t) * a * p
    formula = lambda phi, b: -np.log1p(b * v * v).sum() / 4 - phi * phi / 2 * (v * kj * kj / (1 + b * v * v)).sum()
    return mass(1.0).real - target, [((mass(1 - 1j * phi) - mass(1.0)).real, formula(phi, (phi * t / (1 + t)) ** 2)) for phi in (0.7, 3.0, 9.06)]


# Lemma W2 (b).
def moment(phi, s, t, v, k2, real):
    """ln (E M_phi^s)^(1/s) for this allocation, under Q or under the real weight."""
    tp, a2, k = t / (1 + t), 1 - v, np.sqrt(k2)
    b = (phi * tp) ** 2
    w, mean = s * phi * phi * v / (1 + b * v * v), k * (1 + t) ** -1.5 + real * tp * a2 * k / math.sqrt(1 + t)
    q = 1 + w * tp * tp * a2 * (1 + real * t * a2)
    return (-s / 4 * np.log1p(b * v * v) - np.log(q) / 2 - w * mean * mean / (2 * q)).sum() / s


def bound(phi, s, t, B, om, D0, term=True):
    """The bound of part (b) with e_s = 1, with or without the term in s'."""
    b = (phi * t / (1 + t)) ** 2
    x = np.concatenate([om + np.logspace(-9, -3, 400), np.linspace(om + 1e-3, 1, 200001)])
    f = lambda x: x / (1 + b * x * x + term * s * (1 + t) * b * x * (1 - x))
    slope, y = ((f(x) - f(om)) / (x - om)).min(), np.append(x, om)
    u = (-np.log1p(b * y * y) / 4 - np.log1p(s * b * y * (1 - y) / (1 + b * y * y)) / (2 * s)).max()
    return 256 * u - math.log1p(b) / 4 - phi * phi / (2 * (1 + t) ** 3) * (B * B * f(om) + slope * max(D0 * D0 - om * B * B, 0))


def search(rng, phi, s, t, B, om, D0):
    """The largest moment over allocations on two values of v, and over 3,000 random ones, all within the key check."""
    found = []
    for high in np.linspace(om + 0.002, 1, 300):
        for count in (1, 2, 8, 64):
            v, k2, load = np.append(np.full(256, om), 1.0), np.zeros(257), (D0 * D0 - om * B * B) / (high - om)
            at = [256] if high == 1 and count == 1 else list(range(count))
            if load <= B * B:
                v[at] = high
                k2[:256] = (B * B - load) / (256 - sum(j < 256 for j in at))
                k2[at] = load / count
                found.append((v, k2))
    for _ in range(3000):
        v, k2 = om + (1 - om) * rng.beta(0.05, rng.uniform(0.5, 20), 257), rng.gamma(rng.uniform(0.02, 2), 1, 257)
        v[256], k2 = 1, k2 * B * B / k2.sum()
        if v @ k2 >= D0 * D0:
            found.append((v, k2))
    return max(moment(phi, s, t, v, k2, real) for v, k2 in found for real in (0, 1))


if __name__ == "__main__":
    rng, t = np.random.default_rng(3), 0.02
    B = 0.5 * math.sqrt(1 + t)
    power = challenge(rng)
    dealt = (rng.gamma(5, 1, 128) * 0.45 / 5 + rng.gamma(6, 1, 128) * 0.55 / 6) * B * B / 49 / 1.5
    aligned = 1 + 0.33 * (power - 49) / np.sqrt(((power - 49) ** 2).mean())      # it follows the challenge, at the cap of the key check
    aligned *= B * B / (49 * aligned.mean() + 44.76 * aligned.std())
    print("400,000 scores of a dealt rest and of an aligned rest, at B_0 = 0.5 and t = 0.02")
    for form, free in (("isotropic form", True), ("plain pad", False), ("pad widened on its own", False), ("flat form", False)):
        (x, a), (y, b) = scores(rng, dealt, power, form, B, t), scores(rng, aligned, power, form, B, t)
        p = ks_2samp(x, y).pvalue
        check("%s: pads %.2f and %.2f, means of exp %.3f and %.3f, Kolmogorov-Smirnov p-value %.2g" % (form, a, b, np.exp(x).mean(), np.exp(y).mean(), p), (p > 0.05) == free)
    got = [totals(0.1577, 0.0012, x) for x in (0.0012, 0.0, 0.024)]
    check("B_0 = 0.1577, t = 0.0012, log2 of the chi-square distance of two totals: under -72 on the isotropic form, %.1f with a plain pad, %.1f with 20 t on the pad" % tuple(got[1:]), got[0] < -72 < min(got[1:]))

    print("the best score of a cheater over two million tosses, at B_0 = 0.5 and t = 0.02")
    u, more = rng.normal(size=2000000), rng.chisquare(256, 2000000)
    j = rng.choice(63, 2000000, p=CHANCE)
    x = BETA * B * u / np.sqrt(u * u + more)
    tied, loose = (best(x, t, LOW[j], HIGH[j], f) + constant(B, t) for f in (None, lambda low: LOW[0]))
    for s in (1.0, 2.0, 4.0):
        a, c = (math.log(np.exp(s * y).mean()) for y in (tied, loose))
        b, d = (cheater(np.array([s]), B, t, f, 0, False)[0].real for f in (None, lambda low: LOW[0]))
        check("order %d: log moment %.4f, envelope %.4f; with the square on the lowest end of all shells %.4f, by the integral %.4f (%.2f more)" % (s, a, b, c, d, d - b), abs(a - b) < 0.004 and abs(c - d) < 0.02 and d > b + 1)
    t = 2 ** 21 * UNIT * 340
    B, level = 0.1577 * math.sqrt(1 + t), 6.0
    for _ in range(2):
        f = lack(17, B, t, level)
        level = brentq(lambda y: f(y) + 2, 5.5, 6.5, xtol=1e-7)
    same, anywhere = (lack(17, B, t, level, f)(level) for f in (lambda low: low, lambda low: LOW[0]))
    check("T = 17, B_0 = 0.1577, m_1 = 340: log2 Q_a delta is -2 at the level %.3f, %.1f with a second radius in the same shell, %.1f with one between the outer ends" % (level, same, anywhere), -2 < same < anywhere)
    r = np.arange(2 ** 22, dtype=np.int64)
    gap = np.diff(np.append(np.sort(340 * (r * r % P) % P), P)).max() * UNIT
    check("a second radius with no range: the values m_1 r^2 mod P for r < 2^22 lie at most %.5f nat apart, and the slack spans 2 x 0.0036" % gap, gap < 0.0036)

    om, ts = np.array([float(r.omega2) for r in table_3()]), 2 ** 21 * UNIT * np.array([397, 406, 400, 403, 394, 382, 389, 383, 299, 277, 258, 243])
    v = 1 - (1 + ts) * (1 - om)
    check("a kappa that is too small by sqrt(1 + t), on the rows of Table 1: the bound on v_j stays over %.4f, and at 5 of 7 it falls by %.1f%% of omega^2" % (v.min(), 100 * (1 - v[0] / om[0])), 0 < v.min() and (v < om).all())
    print("opened nonces: mean squared overlap of the top eigenvector with the line of the rest")
    rng = np.random.default_rng(4)
    for name, d, more, count in (("5 of 7 on ML-DSA-65, excess t (1 - omega^2)", 11, ts[0] * (1 - om[0]), 6e6), ("17 of 17 on ML-DSA-87 with a centred row, excess t", 15, 2 ** 21 * UNIT * 118, 7e7)):
        got = [line(rng, d, more, x * count) for x in (1, 4, 16)] + [line(rng, d, 0, count)]
        check("%s: %.2f from %.0e nonces, %.2f from 4 and %.2f from 16 times as many; control, Glaze's nonce: %.2f" % (name, got[0], count, *got[1:]), got[3] < 1.1 / d and 2 / d < got[0] < got[1] < got[2])

    print("Lemmas W1 (c) and W2 (a) on a ring of degree 8")
    rng = np.random.default_rng(5)
    for t in (0.0014, 0.05, 0.5):
        e, pairs = matrices(rng, t)
        check("t = %.4f: the mass after the tilt is phi_Sigma(y + c x), and ln M_phi by matrices and by the formula is %s" % (t, ", ".join("%.5f and %.5f" % x for x in pairs)),
              abs(e) < 1e-9 and all(abs(a - b) < 1e-7 for a, b in pairs))
    off = [matrices(rng, 0.05, False)[0] for _ in range(5)]
    check("control, a centre without the factor 1 + t: the log mass is off by %s" % ", ".join("%.3f" % x for x in off), min(map(abs, off)) > 1e-4)
    print("Lemma W2 (b) at B = 0.0911, t = 0.0014, omega^2 = 0.0188 and D_0 = 0.0169")
    for s, phi in ((2, 435.1), (32, 435.1), (32, 1000.0), (64, 435.1), (8, 3000.0)):
        row = (phi, s, 0.0014, 0.0911, 0.0188, 0.0169)
        a, b, c = search(rng, *row), bound(*row), bound(*row, False)
        check("s = %d, phi = %.0f: largest log moment found %.4f, bound %.4f, and %.4f without the term in s'" % (s, phi, a, b, c), c < a <= b)
