"""Numbers of proofs/lower-bounds/masked-sharing.md: an ideal hidden pick among challenges, and a dealt coin of few values.

Run:  python3 masked_sharing_calls.py              prints the figures and checks each against the text
      python3 masked_sharing_calls.py --controls   changes a premise of each figure; each check must then fail
"""
import sys
from math import exp, expm1, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, logsumexp

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.06 * printed, f"{x:.3g}")


def about(name, x, printed, tol=.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.3g}")


EPS = 2.0 ** (-40 if CONTROLS else -64)
rng = np.random.default_rng(1)


def rows(J):
    c = np.zeros((J, 256))
    for row in c:
        row[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49) / 7
    w, v = np.linalg.eigh(c @ c.T)
    return v * np.sqrt(w)                       # the J scores are rows times a standard normal vector


def error(lm, b, lg, samples=3000):
    """The mean of (sqrt(U) - 1)_+^2 for U = g sum R_i, by sampling around the nearest points of U = 1."""
    x = np.vstack([lm, lm.sum(0)])
    x /= np.linalg.norm(x, axis=1)[:, None]
    for _ in range(25):
        s, lo, hi = x @ lm.T, np.zeros(len(x)), np.full(len(x), 60.0)
        for _ in range(24):
            m = (lo + hi) / 2
            over = lg + logsumexp(b * m[:, None] * s - b * b / 2, axis=1) > 0
            lo, hi = np.where(over, lo, m), np.where(over, m, hi)
        t = b * hi[:, None] * s
        y = np.exp(t - logsumexp(t, axis=1)[:, None]) @ lm
        pts, x = 1.02 * hi[:, None] * x, y / np.linalg.norm(y, axis=1)[:, None]
    z = pts[rng.integers(len(pts), size=samples)] + rng.standard_normal((samples, lm.shape[1]))
    lq = logsumexp(z @ pts.T - .5 * (pts * pts).sum(1), axis=1) - log(len(pts))
    u = np.exp(lg + logsumexp(b * z @ lm.T - b * b / 2, axis=1))
    return (np.clip(np.sqrt(u) - 1, 0, None) ** 2 * np.exp(-lq)).mean()


def nonces(J, b):
    if J == 1:                                   # closed form
        def err(lg):
            k = (b * b / 2 - lg) / b
            return exp(lg + log_ndtr(b - k)) - 2 * exp(lg / 2 - b * b / 8 + log_ndtr(b / 2 - k)) + exp(log_ndtr(-k)) - EPS * exp(lg)
        return exp(-brentq(err, -9.6 * b, -3 * b))
    lm, lo, hi = rows(J), -12.0, -log(J)
    for _ in range(10):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if error(lm, b, m) <= EPS * J * exp(m) else (lo, m)
    return exp(-lo) / J


print("Nonces per pass of an ideal hidden pick, shifts of one length")
for b, printed in ((.345, (18, 3.3, 1.7, 1.3)), (.441, (43, 6.4, 2.4, 1.4)), (.513, (83, 11, 3.6, 1.7))):
    for J, a in zip((1, 8, 32, 128), printed):
        about(f"joint shift {b}, I = {J}", nonces(J, b), a, .05)

T, B = 17, 17 * .02028


def point(sign, step, window):
    """The point that the signed sum of scores, known remainders and place in the window passes with chance EPS / 2."""
    def k(s):
        s, a = sign * s, 1 + sign * s
        place = log(-expm1(-a * window) / a / -expm1(-window)) if abs(a) > 1e-9 else log(window / -expm1(-window))
        return (s + s * s) * B * B / 2 + (T - 1) * log(expm1(s * step) / (s * step)) + place
    d = 1e-4
    k1 = lambda s: (k(s + d) - k(s - d)) / (2 * d)
    k2 = lambda s: (k(s + d) - 2 * k(s) + k(s - d)) / d ** 2
    return k1(brentq(lambda s: k(s) - s * k1(s) - log(s * sqrt(2 * pi * k2(s))) - log(EPS / 2), .5, 60))


def coin(m, step, window):
    level = point(1, step, window)
    if m * step - level < point(-1, step, window):
        return 1e18
    return -expm1(-m * step) / (exp(-level) * -expm1(-window) * (step / -expm1(-step)) ** (T - 1))


print("A dealt coin on D values, T = 17")
for m, a in ((32, 100), (64, 34), (128, 25), (4096, 22)):
    about(f"D = {m}", min(coin(m, s, w) for s in np.geomspace(.002, 1.2, 40) for w in (.5, 1, 1.5, 2, 3, 4)), a, .03)

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
