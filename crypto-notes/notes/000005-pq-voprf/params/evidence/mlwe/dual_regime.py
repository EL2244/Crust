"""The tests of Ducas and Pulles for dual-sieve attacks, at the parameters of the dual hybrid on the note's sets.

Run: python3 dual_regime.py

[DP23a] ePrint 2023/302, section 4.3: the contradictory regime, which depends only on the dimension n of the last sieve
        and on the number T of candidates.
[DP23b] ePrint 2023/1850, section 3: the law of the score, for the right candidate and for a wrong one.
Neither paper gives a cost. Lattices have volume 1, and chances and counts are base-2 logarithms.
"""
import os
from math import ceil, comb, e, lgamma, log, log2, pi, sqrt

import mpmath
import numpy as np
from scipy.optimize import brentq
from scipy.special import jv, log_ndtr, logsumexp

from _lattice import MODELS, SETS, lwe
from dual_quantum import lattice

SAT, LN2 = sqrt(4 / 3), log(2)


def gh(n):
    return np.exp(lgamma(1 + n / 2) / n) / sqrt(pi)


def entropy(eta):
    return -sum(p * log2(p) for p in (comb(2 * eta, i) / 4 ** eta for i in range(2 * eta + 1)))


def deviation(n, t, slack=1.0):
    """[DP23a]: sigma with ln T = N eps^2 for eps = exp(-2 pi^2 sigma^2 l^2), l = sqrt(4/3) GH(n) and N = (4/3)^(n/2).
    Rounding to the small modulus counts as error. An attack may leave some slack, N eps^2 / ln T."""
    return sqrt(n * log(SAT) - log(slack * t * LN2)) / (2 * pi * SAT * gh(n))


def nearer(n, t):
    """[DP23a], Heuristic Claim 4: T r^n wrong candidates lie within r GH(n) = sqrt(n) sigma, the distance of the right
    one. The regime is contradictory where this count passes 1."""
    return t + n * log2(sqrt(n) * deviation(n, t) / gh(n))


def onset(n):
    """The T at which the regime begins ([DP23a], Figure 2)."""
    return brentq(lambda t: nearer(n, t), 2, n)


def xi(a, x):
    """[DP23b], section 2: the mean of cos(2 pi <u, v>) over a ball in dimension 2 a, for x = radius times |u|."""
    return jv(a, 2 * pi * x) * np.exp(lgamma(a + 1) - a * np.log(pi * x))


class Scores:
    """[DP23b], Heuristics 2 and 3: N = (4/3)^(n/2) / 2 vectors, uniform in the ball of radius sqrt(4/3) GH(n).
    Scores are in units of sqrt(N / 2), the deviation under the independence heuristic."""

    def __init__(self, n, points=60001):
        self.n, self.r = n, gh(n) * np.linspace(0.5, 1, points)
        one = xi(n / 2, self.r * SAT * gh(n))
        self.mean, self.spread = one * SAT ** (n / 2), np.sqrt(1 + xi(n / 2, 2 * self.r * SAT * gh(n)) - 2 * one ** 2)

    def above(self, x, log_density):
        """(4): the chance of a score above x, for a law of the distance to the lattice."""
        return logsumexp(log_ndtr((self.mean - x) / self.spread) + log_density + log(self.r[1] - self.r[0])) / LN2

    def right(self, x, sigma):
        """(5): Gaussian errors."""
        n, y = self.n, self.r / sigma
        return self.above(x, (n - 1) * np.log(y) - y * y / 2 - (n / 2 - 1) * LN2 - lgamma(n / 2) - log(sigma))

    def wrong(self, x):
        """(10): uniform targets."""
        return self.above(x, log(self.n) + self.n * np.log(self.r / gh(self.n)) - np.log(self.r))


def report(n, t, slack):
    """At the threshold that one wrong candidate passes under independence: the wrong ones that pass, and the chance
    of the right one. At the threshold that one wrong candidate passes by (10): the chance of the right one."""
    scores, sigma = Scores(n), deviation(n, t, slack)
    low = brentq(lambda x: t + log_ndtr(-x) / LN2, 0, 100)
    high = np.exp(brentq(lambda y: t + scores.wrong(np.exp(y)), 0, log(scores.mean[0])))
    return onset(n), nearer(n, t), t + scores.wrong(low), scores.right(low, sigma), scores.right(high, sigma)


def controls():
    c = 3 * e * log(4 / 3) / (16 * pi)
    print("[DP23a] 4.2 prints C = 0.047, C' = 0.32 and 0.89 GH(n): %.3f, %.2f, %.2f; at n = 10^6, %.2f" % (
        c, 3 * e / (8 * pi), sqrt(2 * pi * e * c) // 0.01 / 100, sqrt(1e6) * deviation(10 ** 6, 100) / gh(10 ** 6) // 0.01 / 100))
    print("[DP23a] 4.3 puts three points deep in the regime: n, T printed, T computed, onset")
    for n, printed, t in ((396, 134.1, 20 * log2(7) + 78), (380, 123.3, 19 * entropy(3) + 34 * log2(5)), (383, 116.3, 17 * entropy(3) + 33 * log2(5))):
        print("  %d, %.1f, %.1f, %.1f" % (n, printed, t, onset(n)))
        assert abs(t - printed) < 0.06 and t > onset(n) + 20
    print("[DP23a] 5 prints an onset near 2^40 in small dimension: %.1f at n = 50, %.1f at n = 80" % (onset(50), onset(80)))
    print("[DP23b] 4 prints 207419 and 142 vectors: %d, %d" % (ceil(0.495 * SAT ** 90), ceil(0.45 * SAT ** 40)))
    gap = max(abs(xi(a, x) / float(mpmath.hyp0f1(a + 1, -(pi * x) ** 2)) - 1) for a, x in ((30, 3.0), (375, 26.0), (375, 45.0), (400, 55.0)))
    print("[DP23b] Remark 2: the Bessel form meets 0F1 within 1e-9:", gap < 1e-9)
    s = Scores(60)
    print("[DP23b] 3.4, n = 60: waterfall, then floor; score, (10), independence:",
          "; ".join("%d, %.1f, %.1f" % (x, s.wrong(x), log_ndtr(-x) / LN2) for x in (2, 6, 8, 12)))
    print("control: below the onset no wrong candidate lies nearer, n = 750 and T = 2^100: %.1f" % nearer(750, 100))


def attacks():
    """The parameters that dual_quantum.py finds: (set, model, guess, cost, n, log2 T, slack), once for each lattice."""
    seen = set()
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "dual_quantum.out")):
        words = line.replace("|", " ").split()
        if words and words[0] in SETS and tuple(words[1:]) not in seen:
            seen.add(tuple(words[1:]))
            (unknowns, _, q, eta), (b, m, p, k_enum, k_fft) = lwe(words[0]), map(int, words[4:9])
            n = int(MODELS[words[1]].run(b, m + unknowns - k_enum - k_fft)[1])
            t = k_enum * entropy(eta) + k_fft * log2(p)  # as [DP23a] counts T for MATZOV's attack
            noise = lattice(unknowns, q, sqrt(eta / 2), MODELS[words[1]], b, m, k_enum + k_fft)[0] * LN2 + k_fft / 3 * eta / 2 * (pi / p) ** 2
            yield words[0], words[1], words[2], words[3], n, t, np.exp(n * log(SAT) - noise) / (t * LN2)


if __name__ == "__main__":
    controls()
    print("\nV192 stands for the three sets with a modulus of 48 bits, on which the attack takes the same parameters")
    print("low: the threshold that one wrong candidate passes under independence; high: the one that one passes by (10)")
    print("set    model guess      cost | sieve      T slack | onset nearer | low: wrong, right | high: right")
    for name, model, guess, cost, n, t, slack in attacks():
        print("%-6s %-5s %-9s %5s | %5d %6.1f %5.2f | %5.1f %6.1f | %10.1f %6.1f | %11.1f" % (name, model, guess, cost, n, t, slack, *report(n, t, slack)))
