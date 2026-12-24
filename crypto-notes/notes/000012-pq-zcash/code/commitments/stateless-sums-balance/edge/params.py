"""The eight parameter sets of the lattice edge, and what follows from them by formula: widths, noise, bytes,
the estimated rate of decoding failures, and every term of Theorem 1. Run it to print these values."""
from math import ceil, e as EULER, exp, log, log2, pi, sqrt
import numpy as np
from scipy.special import logsumexp, ndtr
from codes import CODES, lengths

FIELDS = 'd k t P b l sT eta gamma L BG Bx step1 step2 levels p coded'.split()
# degree, rank, matrices, modulus P b^l, key width, eta, gamma of Lemma C3, L, B_G, B_x, rounding steps of d
# (against x2, against z), levels of y, modulus of a digit (0 for a 64-bit word), whether digits are coded
ROWS = {'smaller-256': (256, 6, 1, 31859, 53, 2, 2, 1.51, 1, 256, 6.785e5, 163, 20, 2250, 16, 0, False),
        'smaller-2048': (2048, 1, 1, 730637, 1811, 1, 0.71, 1.51, 1, 1024, 2.18e7, 216, 42, 1900, 16, 0, False),
        'smaller-256-long': (256, 8, 3, 19373, 61, 3, 0.71, 1.51, 1, 256, 4.94e5, 199, 34, 1570, 1810, 64, False),
        'smaller-2048-long': (2048, 1, 1, 56093, 139, 2, 0.71, 1.51, 1, 2048, 2.14e6, 236, 66, 3040, 64, 64, True),
        'larger-256': (256, 8, 1, 35507, 67, 2, 2, 2.2, 1, 256, 9.36e5, 184, 13, 1600, 16, 0, False),
        'larger-2048': (2048, 1, 1, 12037, 59, 2, 1, 2.2, 1, 2048, 6.36e5, 220, 32, 2040, 16, 0, False),
        'larger-256-long': (256, 10, 4, 32771, 83, 3, 2, 2.2, 2, 256, 1.29e6, 226, 20, 2070, 3050, 87, False),
        'larger-4096-long': (4096, 1, 1, 89597, 157, 2, 0.71, 2.2, 1, 4096, 5.06e6, 342, 69, 4460, 54, 87, True)}

# log2 of the number of keys h and halves E, and of the errors delta_K, delta_s and delta_t
KEYS, HALVES, DELTA_K, DELTA_S, DELTA_T = 20, 64, -128, -400, -300
ACC = 0.5  # lower bound on the mass of Acc; runs.py estimates the mass


def theta(s):
    return 1 + 2 * sum(np.exp(-2 * pi * pi * s * s * k * k) for k in range(1, 6))


def log2_sum(*terms):
    top = max(terms)
    return top + log2(sum(2 ** (x - top) for x in terms))


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p], n = out.get(p, 0) + 1, n // p
        p += 1
    return {**out, n: out.get(n, 0) + 1} if n > 1 else out


class Set:
    def __init__(self, row):
        self.row = row
        self.__dict__.update(zip(FIELDS, ROWS[row]))
        d, k, t, l, L, eta = self.d, self.k, self.t, self.l, self.L, self.eta
        n = self.n = d * k
        self.q = self.P * self.b ** l
        self.gen = np.array(CODES[self.p] if self.coded else [[1]])
        self.digits = t * L // self.gen.shape[1] * self.gen.shape[0]
        self.bits = self.digits * log2(self.p) if self.p else 64
        self.s1 = 0.65 * self.b * self.sT * sqrt(2 * n * (1 + 1 / self.gamma))
        self.s2 = 0.65 * self.b * sqrt(1 + self.gamma)
        # The widths meet the hypothesis of Theorem 1 with equality, and make (tau A0)^2 + g+^2 + g-^2 least.
        W, tau = n * (2 * self.s1 ** 2 + self.P ** 2 / 12 + l * self.s2 ** 2), 4.0
        y, z = 4 * n / L, log(t * L / 2) - DELTA_S * log(2)
        for _ in range(50):
            A0 = sqrt(2 * W + 2 * n * tau * tau)
            self.Bs = tau * sqrt(t * L / 2 * (y + 2 * sqrt(y * z) + 2 * z))
            S = A0 + self.BG + self.Bs + 2 * self.Bx
            tau = 2 * eta * sqrt(S / A0)
        self.tau, self.A0 = tau, A0
        self.g = {1: 2 * eta * sqrt(S * self.Bx), -1: 2 * eta * sqrt(S * (self.BG + self.Bs + self.Bx))}
        self.mp = ceil(k * log2(self.q)) + ceil(1024 / d)

    def noise(self):
        """Predicted deviation of the noise: unrounded, with d rounded, with d and y rounded."""
        v0 = (self.tau * self.A0) ** 2 + self.g[1] ** 2 + self.g[-1] ** 2 + 32
        v1 = v0 + self.n * ((self.s1 * self.step1) ** 2 + self.l * (self.s2 * self.step2) ** 2) / 6
        return sqrt(v0), sqrt(v1), sqrt(v1 + (self.q / self.levels) ** 2 / 6)

    def message_bytes(self):
        """Bytes of w at its entropy, and of d and y after rounding."""
        n, l, h = self.n, self.l, sqrt(2 * pi * EULER)
        return (self.t * n * (log2(self.s1 * h) + l * log2(self.s2 * h)) / 8,
                n * (log2(self.q / self.step1) + l * log2(self.q / self.step2)) / 8,
                self.t * self.L * log2(self.levels) / 8)

    def key_bytes(self):
        return self.l * self.k * self.n * log2(self.q) / 8

    def window(self):
        """The decoder tries, for each digit, the values within this distance of the nearest one."""
        return min(self.p // 2, int(10000 ** (1 / len(self.gen)) / 2))

    def failure(self):
        """log2 of the probability of a wrong sum, for independent Gaussian noise 10% wider than predicted."""
        sigma = 1.1 * self.noise()[2] / self.q
        if self.p:  # a union bound over the code's vectors, plus the chance of leaving the decoder's window
            count = lengths(self.gen, self.p)
            block = (count * ndtr(-np.sqrt(np.arange(len(count))) / (2 * self.p * sigma))).sum()
            return log2(self.digits / len(self.gen) * block
                        + 2 * self.digits * ndtr(-(self.window() + 0.5) / (self.p * sigma)))
        h, copies = 400, self.L // 64  # the mean distance on the circle exceeds q/4
        x = np.arange(h + 1) / (2 * h)
        p = sum(np.diff(-ndtr(-(x + j) / sigma)) + np.diff(ndtr(-(j + 1 - x) / sigma)) for j in range(3)) * 2
        law = np.array([1.0])
        for _ in range(copies):
            law = np.convolve(law, p)
        return log2(64 * law[np.arange(len(law)) + copies / 2 >= copies * h / 2].sum())

    def omega(self, z):
        return 1 + 2 * np.sqrt(z / (2 * self.n)) + z / self.n

    # From here on, every value is a logarithm to base 2.

    def eps2(self):
        mu = 1 / self.tau ** 2 + (self.Bx / self.g[1]) ** 2 + ((self.BG / sqrt(6) + self.Bs + self.Bx) / self.g[-1]) ** 2
        N = (1 + self.t) * self.n + (self.l + 1) * self.n + self.t * self.mp * self.d
        w = 2 * self.eta ** 2
        return log2(2 * N * exp(-2 * pi * pi * w * (1 - w * mu)) + (2 * N * exp(-pi * pi * w)) ** 2)

    def mr(self):
        """The bound of Lemma C3(3) on M_r. The mean is bounded by an upper sum, as the integrand increases."""
        columns, zK = self.l * self.k, log(2 * self.l * self.k) - DELTA_K * log(2)
        z = np.linspace(0, zK, 20001)
        f = self.d * np.log(theta(0.65 * np.sqrt((1 + self.gamma) / (1 + self.gamma * self.omega(z[1:])))))
        mass = np.log(-np.diff(np.exp(-z)) + np.exp(-zK) * (z[1:] == zK))
        bound = lambda x: (columns * logsumexp(mass + x * f) + log(2) - DELTA_K * log(2)) / x
        return min(columns * f[-1], *map(bound, np.geomspace(1, 1e4, 400))) / log(2)

    def mbar(self):
        return self.t * self.mr() - log2(ACC)

    def budget(self):
        """Q', the budget for the passes."""
        return self.mbar() + log2(1.5 * 2 ** HALVES + 155)

    def loss(self):
        return log2(4 * KEYS) + self.budget()

    def key_loss(self):
        return log2((4 * KEYS + 3) * self.l * self.k) + KEYS

    def nu(self):
        primes = factor(self.q)
        assert all(p % 8 in (3, 5) for p in primes)
        x = np.arange(-200, 201)
        rho = np.exp(-x * x / (2 * self.tau ** 2))
        top = max(np.bincount(x % p, rho).max() for p in primes) / rho.sum()
        return log2(2 * len(primes)) + self.n / 2 * log2(top)

    def eps_c(self):
        """Every ideal has k(J) >= d/2, and a prime power p^e contributes (e + 1)^2 ideals."""
        ideals = np.prod([(e + 1) ** 2 for e in factor(self.q).values()]) - 1
        return (log2(ideals) - self.d / 2 * (self.mp - self.k * log2(self.q))) / 2

    def eps1(self):
        return log2_sum(DELTA_S / 2, (KEYS + self.mbar() + self.nu()) / 2, log2(self.t) / 2 + self.eps_c())

    def terms(self):
        """The statistical terms of Theorem 1; 'query' is the factor of q_H + E."""
        return {'eps2': HALVES / 2 + log2(6 * KEYS) + self.eps2(),
                'deltaK': log2(4 * KEYS + 3) + KEYS + DELTA_K,
                'query': log2(6 * (4 * KEYS + 3)) + self.eps1(),
                'deltat': 1 + HALVES + self.mbar() + DELTA_T,
                'rest': log2_sum(2 * KEYS - self.n * log2(self.q), log2(KEYS) - 126,
                                 (HALVES + log2(self.t * self.L)) / 2 - 226)}

    def draws(self):
        """One-dimensional draws in a pass and step 2: s, e0, the calls of Pre, f, g and Delta."""
        n, t, l = self.n, self.t, self.l
        return log2((1 + t) * n + t * (2 + l) * n + (l + 1) * n + 2 * t * self.L)


if __name__ == '__main__':
    for row in ROWS:
        s = Set(row)
        size, noise = s.message_bytes(), s.noise()
        print('%s: payload %.0f bits, q %d, t %d, L %d' % (row, s.bits, s.q, s.t, s.L))
        print("  inputs: BG %.4g Bx %d steps %d %d levels %d gamma %d" % (s.BG, s.Bx, s.step1, s.step2, s.levels, s.gamma))
        print("  widths: s1 %.0f s2 %.1f tau %.2f g+ %.3g g- %.3g Bs %.0f m' %d"
              % (s.s1, s.s2, s.tau, s.g[1], s.g[-1], s.Bs, s.mp))
        print('  bytes: key %.0f, message %.0f (w %.0f d %.0f y %.0f)' % (s.key_bytes(), sum(size), *size))
        print('  q/noise: unrounded %.2f, d rounded %.2f, d and y rounded %.2f; log2 failure %.1f'
              % (*(s.q / x for x in noise), s.failure()))
        print("  log2: eps2 %.1f Mbar %.1f Q' %.1f loss %.1f key loss %.1f nu %.0f epsC %.0f eps1 %.1f draws %.1f"
              % (s.eps2(), s.mbar(), s.budget(), s.loss(), s.key_loss(), s.nu(), s.eps_c(), s.eps1(), s.draws()))
        print('  log2 terms: ' + ' '.join('%s %.1f' % x for x in s.terms().items()), flush=True)
