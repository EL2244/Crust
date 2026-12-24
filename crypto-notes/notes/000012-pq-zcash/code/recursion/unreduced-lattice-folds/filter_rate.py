#!/usr/bin/env python3
"""How often a challenge passes its filter: the bound of Lemma B.6, and a sample for comparison.

Floating point only chooses the free parameter theta for each root. The bound is then evaluated
in interval arithmetic and rounded down. Needs mpmath, numpy and scipy."""

import numpy as np
from mpmath import iv
from scipy.optimize import minimize_scalar
from scipy.special import i0e

iv.prec = 100


def bessel_i0(x, terms=120):
    """I_0(x) = sum (x/2)^(2j) / j!^2. Past the last term, each term is below half the one before."""
    y, term, total = x * x / 4, iv.mpf(1), iv.mpf(0)
    assert (2 * y).b < terms**2
    for j in range(1, terms + 1):
        total += term
        term *= y / (j * j)
    return total + term * iv.mpf([0, 2])


def miss(kappa, d, v, T):
    """Bound on the probability that |c(zeta)| > T at some root of X^d + 1, summed over conjugate pairs."""
    total = iv.mpf(0)
    for j in range(1, d, 2):
        s = abs(iv.sin(iv.pi * kappa * j / d) / iv.sin(iv.pi * j / d))
        a, b = float((v * kappa / 4).mid), float((v * s / 4).mid)
        theta = iv.mpf(
            minimize_scalar(
                lambda t: (a + b) * t * t + np.log(i0e(b * t * t)) - t * T - np.log(i0e(t * T)),
                bounds=(0.01, 2),
                method="bounded",
            ).x
        )
        total += iv.exp(v * kappa * theta**2 / 4) * bessel_i0(v * s * theta**2 / 4) / bessel_i0(theta * T)
    return total


def sample(kappa, d, values, weights, T, samples=100000):
    rng, passed = np.random.default_rng(1), 0
    for _ in range(samples // 1000):
        c = rng.choice(values, size=(1000, kappa), p=weights / weights.sum())
        passed += int(np.sum(np.abs(np.fft.rfft(c, 2 * d)[:, 1::2]).max(axis=1) <= T))
    return f"{passed / samples:.3f} of {samples} samples pass"


def report(name, failure, sampled):
    print(f"{name}: passes with probability at least {int(((1 - failure) * 1000).a) / 1000:.3f}; {sampled}")


# Section B. A coefficient exceeds 12 with probability at most 2 exp(-13^2 pi / 4), by the same moment bound.
x = np.arange(-12, 13)
report(
    "Gaussian, kappa = 336, d = 1024, T = 46",
    miss(336, 1024, 2 / iv.pi, 46) + 336 * 2 * iv.exp(-169 * iv.pi / 4),
    sample(336, 1024, x, np.exp(-np.pi * x**2 / 4), 46),
)
# Section D.
report(
    "ternary, kappa = 141, d = 512, T = 26",
    miss(141, 512, iv.mpf(1) / 2, 26),
    sample(141, 512, np.array([-1, 0, 1]), np.array([1.0, 2.0, 1.0]), 26),
)
