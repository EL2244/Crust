#!/usr/bin/env python3
"""Chooses the parameter sets of Section J, and prints their sizes, statistical errors and core-SVP block sizes.

Everything follows from the list length M, the horizon E, lambda and the payload, by the formulas of Sections B, E and F."""
import os
import sys
from functools import lru_cache
from math import ceil, exp, log, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, shape

D = 256               # header rows
BITS_PER_HINT = 1.06  # table slots per triple; hop.c builds such tables
BLOCK = 624           # the LWE block size of ML-DSA-65
SIGMA_X = {128: 6.7, 256: 8.9}
NAME = {128: 32, 256: 48}


def bn(xi, lam):
    big = (lam + 8) * log(2)
    return xi + sqrt(2 * big * xi) + big


def least_alpha(m, lam):
    """Least alpha with d p_r <= 2^-lambda."""
    lo, hi = 1.0, 2.0
    for _ in range(50):
        a = (lo + hi) / 2
        lo, hi = (lo, a) if log(D) + m * (log(a) + (1 - a * a) / 2) <= -lam * log(2) else (a, hi)
    return hi


def log_delta_A(beta, gamma, kappa, n1, nb):
    terms = [(nb + n1) * log2(4 * beta / 2 ** i + 1) + nb * (i - kappa) for i in range(gamma)]
    return max(terms) + log2(sum(2 ** (t - max(terms)) for t in terms))


def hard(n, samples, kappa, sigma):
    """Whether the primal attack needs block size BLOCK or more: the test of lwe_block fails at BLOCK - 1."""
    b = BLOCK - 1
    return not any(sigma * sqrt(b) <= exp(shape(2 ** kappa, k, n, b)[2][n + k - b])
                   for k in range(samples, max(b - n, 0), -max(1, samples // 256)))


@lru_cache(None)
def dimensions(kappa, lam, l):
    """The least multiples of 16 that make both LWE problems hard. Each dimension adds samples to the other problem."""
    def least(start, ok):
        while ok(start - 16):
            start -= 16
        while not ok(start):
            start += 16
        return start
    n, n1 = 16 * round(57 * kappa / 16), 16 * round(62 * kappa / 16)
    n1 = least(n1, lambda x: hard(x, n - 64 + l, kappa, sqrt(2 / 3)))
    while True:
        new_n = least(n, lambda x: hard(x, n1 + 1, kappa, SIGMA_X[lam] / 2))
        new_n1 = least(n1, lambda x: hard(x, new_n + l, kappa, sqrt(2 / 3)))
        if (new_n, new_n1) == (n, n1):
            return n, n1
        n, n1 = new_n, new_n1


class Set:
    """A parameter set with modulus 2^kappa, and the bounds of a hop on M entries."""

    def __init__(self, M, E, lam, payload, kappa, dims=None):
        self.M, self.E, self.lam, self.payload, self.kappa = M, E, lam, payload, kappa
        self.beta = E + 2
        self.gamma = (2 * self.beta).bit_length()
        self.l = ceil(8 * payload / (kappa - self.gamma))
        self.n, self.n1 = dims or dimensions(kappa, lam, self.l)
        self.m = self.n + self.n1
        self.sigma_x, self.alpha = SIGMA_X[lam], least_alpha(self.m, lam)
        # The right side grows with Q, so iterating from 1 finds the least Q.
        Bw, Q = self.beta * sqrt(self.m), 1
        while True:
            self.tau = sqrt(2 * log(2 ** (lam + 1) * D * Q))
            self.By = ceil(self.tau * self.sigma_x * Bw * sqrt(Q + 1))
            self.B = self.By + ceil(self.alpha * self.sigma_x * sqrt(self.m) * Bw)
            need = min(M, bn(min(1, (6 * self.B + 1) / 2 ** (kappa - 1)) * M, lam))
            if Q >= need:
                break
            Q = ceil(need)
        self.Q = Q
        self.valid = 4 * self.B < 2 ** (kappa - 1)
        self.listed = (4 * self.B + 1) / 2 ** (kappa - 1)
        self.cap = bn(D * M * self.listed, lam)
        self.entry = NAME[lam] + (self.n + self.l) * kappa / 8
        self.header = D * self.n1 * kappa / 8
        self.table = self.cap * BITS_PER_HINT / 8
        self.item = self.header + self.table

    def on(self, M):
        """The same parameters on a list of another length."""
        return Set(M, self.E, self.lam, self.payload, self.kappa, (self.n, self.n1))


def choose(M, E, lam, payload, fits):
    """The set with the least modulus that passes the test fits."""
    rough = lambda k: Set(M, E, lam, payload, k, (57 * k, 62 * k))
    kappa = next(k for k in range((4 * E + 8).bit_length(), 64) if fits(rough(k)))
    while fits(Set(M, E, lam, payload, kappa - 1)):
        kappa -= 1
    while not fits(Set(M, E, lam, payload, kappa)):
        kappa += 1
    return Set(M, E, lam, payload, kappa)


def short_table(M, E, lam=128):
    """The rule of Section J: at most 2^24 triples and 96 bytes of payload, or 2^23 and 32 for a list of 2^20."""
    limit, payload = (2 ** 23, 32) if M <= 2 ** 20 else (2 ** 24, 96)
    return choose(M, E, lam, payload + (lam - 128) // 8, lambda s: s.valid and s.cap <= limit)


def six_sets():
    return [short_table(2 ** logM, E, lam) for logM, E in ((20, 2 ** 14), (32, 256), (32, 2 ** 14)) for lam in (128, 256)]


def log_zeta(u):
    return 1 - 2 * pi ** 2 * u / log(2) + log2(1 + exp(-6 * pi ** 2 * u) / (1 - exp(-2 * pi ** 2 * u)))


if __name__ == '__main__':
    sets = six_sets()
    for s in sets:
        delta = lambda kappa, nb: log_delta_A(s.beta, s.gamma, kappa, s.n1, nb)
        nb = next(k for k in range(8, s.n + 1, 8) if delta(s.kappa, k) <= -256)
        binding = next(k for k in range(s.gamma + 1, 64) if delta(k, s.n) <= -256)
        lemma = (1 + s.n1 / s.n) * log2(6 * s.beta) + (256 + log2(s.gamma)) / s.n
        smooth1 = log2(2 * D * (s.m + 1)) + log_zeta(s.sigma_x ** 2 / 8)
        # (1 + z)^k - 1 <= 2 k z when k z <= 1; Q_max = 2^64
        smooth2 = log2(4 * D) + 64 + log2(2 * (s.m + 1)) + log_zeta(s.sigma_x ** 2 / 2)
        tail_e = log2(2 * D) - s.alpha ** 2 * s.m ** 2 / 2 / log(2)
        stat = -s.lam + log2(3 + 2 ** (smooth1 + s.lam) + 2 ** (smooth2 + s.lam) + 2 ** (tail_e + s.lam))
        print('M 2^%d, E %d, lambda %d: kappa %d, n %d, n\' %d, l %d, gamma %d, n_b %d' % (log2(s.M), s.E, s.lam, s.kappa, s.n, s.n1, s.l, s.gamma, nb))
        print('  tau %.1f, alpha %.2f, b_r^2 %d, Q %d = 2^%.1f, B_y %d, B %d = 2^%.1f' % (s.tau, s.alpha, (s.alpha * s.sigma_x) ** 2 * s.m, s.Q, log2(s.Q), s.By, s.B, log2(s.B)))
        print('  one pair in %.0f is listed, cap %.2f million, %.4f table bits per entry' % (1 / s.listed, s.cap / 1e6, 8 * s.table / s.M))
        print('  entry %.1f kB, header %.2f MB, table %.2f MB, together %.1f MB' % (s.entry / 1e3, s.header / 1e6, s.table / 1e6, s.item / 1e6))
        print('  block size: ternary LWE %d, Gaussian LWE %d' % (lwe_block(s.n1, s.n + s.l, 2 ** s.kappa, sqrt(2 / 3)), lwe_block(s.n, s.n1 + 1, 2 ** s.kappa, s.sigma_x / 2)))
        print('  delta_A 2^%.0f; with n_b = n, binding needs %d bits of modulus (%.1f by Lemma 7)' % (delta(s.kappa, nb), binding, lemma))
        print('  2d(m+1) epsilon_1 2^%.1f, 4d Q_max epsilon_2 2^%.0f, d p_e below 2^%.0f, epsilon_st 2^%.1f, times 2M 2^%.1f'
              % (smooth1, smooth2, max(tail_e, -1000), stat, stat + 1 + log2(s.M)))
        print('  hop.c arguments: %d %d %d %d %d %d %d %d %d %.6f %d' % (s.E, s.lam, s.kappa, s.n, s.n1, s.l, s.Q, s.By, s.B, s.alpha, s.cap))
    print('Least modulus that makes a hop valid, E 16384, lambda 128')
    for s in sets[0], sets[4]:
        t = choose(s.M, s.E, s.lam, s.payload, lambda x: x.valid)
        print('  M 2^%d: kappa %d, n %d, n\' %d, Q 2^%.1f, %.0f table bits per entry, entry %.1f kB, table %.4g MB; '
              'a hop with the short table publishes %.0f%% more'
              % (log2(s.M), t.kappa, t.n, t.n1, log2(t.Q), 8 * t.table / t.M, t.entry / 1e3, t.table / 1e6,
                 100 * ((s.M * s.entry + s.item) / (t.M * t.entry + t.item) - 1)))
    s = sets[4]
    print('Longer lists at M 2^32, E 16384, lambda 128')
    for f in 1, 2, 4, 8, 16:
        print('  %d times as long: Q 2^%.1f, table %.2f MB' % (f, log2(s.on(f * s.M).Q), s.on(f * s.M).table / 1e6))
    print('  hops are valid up to 2^%d entries' % max(k for k in range(32, 64) if s.on(2 ** k).valid))
