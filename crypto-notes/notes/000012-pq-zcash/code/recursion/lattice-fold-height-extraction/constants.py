#!/usr/bin/env python3
"""Constants of sections A to C: N_0, the slide-reduction factor, and the errors of Sets I and II.

Every theta gives a valid bound, so a grid stands in for the minimum. Arithmetic is in double precision."""

from math import e, exp, lgamma, log, log2, pi, sqrt

D, ALPHA0, OMEGA, TERMS = 256, 0.7, 1.02, 40
THETAS = [t / 1000 for t in range(300, 1000)]


def is_prime_power(n):
    p = next(p for p in range(2, n + 1) if n % p == 0)
    while n % p == 0:
        n //= p
    return n == 1


N0 = next(n for n in range(2 * D + 1, 10**6, 2 * D) if is_prime_power(n))


def log_g(block, eps=2**-10):
    """log2 of the factor of Lemma 2, with Blichfeldt's bound on Hermite's constant."""
    hermite = 2 / pi * exp(2 / block * lgamma(2 + block / 2))
    return (D - 1) / (2 * (block - 1)) * log2((1 + eps) * hermite)


class Params:
    """L and Gamma are given in units of tau."""

    def __init__(self, sigma, p, k_star, L, Gamma):
        self.p, self.k_star = p, k_star
        self.tau = sqrt(D) * sigma
        self.rho = sqrt(p) * self.tau
        self.L = L * self.tau
        self.K0 = D * log2(sqrt(2 * pi) * sigma / (0.45 * sqrt(D)))
        self.eps_t = (L**2 * exp(1 - L**2)) ** (D / 2) + D / 2 * Gamma**2 * exp(1 - Gamma**2)
        self.delta = [log2(1 + ALPHA0 * 4 ** (i - 1) / p) for i in range(1, TERMS + 1)]
        assert self.K0 - k_star >= max(self.delta[0], 2)
        self.brackets = [self.log_brackets(t) for t in THETAS]

    def log_brackets(self, t):
        """log2 of the factors of Z_1 (at xi = 1) and Z_2 from the places. Geometric series bound the tails."""
        last, ratio = self.p / (ALPHA0 * 4**TERMS), 4 ** (t - 1)
        s1 = sum(4 ** (i * t) * 2**-x for i, x in enumerate(self.delta, 1))
        s1 += 4 ** ((TERMS + 1) * t) * last / (1 - ratio)
        s2 = sum(2 ** (-(1 - t) * x) for x in self.delta) + last ** (1 - t) / (1 - ratio)
        return [D / 2 * log2(1 + exp(ALPHA0) * s) for s in (s1, s2)]

    def kappa(self, H, k):
        n_H = H / log2(N0) + 1
        main = star = 0
        for t, (b1, b2) in zip(THETAS, self.brackets):
            z0 = n_H * log2(1 + N0 ** (t - 1)) - log2(1 - 2 ** (t - 1))
            main, star = min(main, z0 + b1 - t * k), min(star, z0 + b2 - t * self.k_star)
        return OMEGA * (2**main + (1 + n_H * 2 ** (self.k_star - self.K0)) * 2**star)


def report(name, P, ks):
    print('%s: tau %.0f, rho %.3f, K_0 %.2f, log2 eps_t %.2f' % (name, P.tau, P.rho, P.K0, log2(P.eps_t)))
    H, worst = 17, 0
    for j, k in enumerate(ks, 1):
        H += k
        worst = max(worst, P.kappa(H, k))
        print('  j %2d  k %3d  H %4d  log2 kappa %.2f' % (j, k, H, log2(P.kappa(H, k))))
    return worst


if __name__ == '__main__':
    print('N_0 %d, height of an integral witness at most %.2f' % (N0, D / (8 * e * log(2))))
    for block in 32, 64, 256:
        print('slide reduction, block %d: log2 g %.3f' % (block, log_g(block)))

    P = Params(7.5, 2**-9, 344, 1.67, 10.3)
    worst = report('Set I', P, [188, 193, 199, 204, 208, 212, 216, 220, 223, 226, 229])
    k0 = worst + 2**-137.9 + 3 * P.eps_t
    print(
        "  Theorem 1 with kappa_u = 2^-137.9: log2 kappa' %.2f, log2 (5.2 L g) %.2f at block 32"
        % (log2(k0 / (1 - k0)), log2(5.2 * P.L) + log_g(32))
    )

    report('Set II', Params(17.5, 2**-7, 657, 1.95, 14), [395, 405, 414, 423, 431, 438])
