"""The two parameter sets of the one-message balance scheme (Section D), and what follows from them."""
import os, sys
from functools import lru_cache
from math import comb, e, exp, log2, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'shared'))
import lattice_size

lwe_block = lru_cache(None)(lattice_size.lwe_block)

d = 256
LOG_DELTA = -149  # target for the counting bound of D.3
# early: (l1, mu1); fresh: (l2, mu2, nu) up to each K; near: where the searches for wrapped coefficients begin, in widths
SETS = {
    'smaller': dict(g0=11, a=15, beta_f=65, eta=1.51, eta1=1.7, tc=24, Gam=11.1, alpha=4, t=13.4, Tf=1.31, log_dT=-140,
                    early=(6, 11), fresh={2: (7, 10, 6), 5: (7, 10, 6), 16: (7, 10, 6)},
                    k3=3, q3=16381, p=64, pw=74, p1=73, p2=71, near=2, target=624),
    'larger': dict(g0=17, a=2, beta_f=45, eta=2.2, eta1=2.2, tc=62, Gam=18.1, alpha=5.6, t=18.85, Tf=1.3, log_dT=-245,
                   early=(8, 16), fresh={2: (9, 14, 6), 5: (9, 14, 6), 16: (10, 13, 6)},
                   k3=4, q3=26597, p=87, pw=108, p1=107, p2=103, near=2.5, target=863),
}


def prime(n):
    return n % 2 == 1 and all(n % f for f in range(3, int(sqrt(n)) + 2, 2))


def lg_count(Y, D):
    """log2 of n(Y, D) = (sqrt(2 pi e) Y theta(Y))^D, using sqrt(2 pi) Y theta(Y) = rho_Y(Z)."""
    if Y > 3:
        return D * log2(sqrt(2 * pi * e) * Y)
    return D * log2(sqrt(e) * sum(exp(-k * k / (2 * Y * Y)) for k in range(-60, 61)))


def terms(q, radii, dims, extra):
    """log2 of the two terms of Lemma D2(ii), the first multiplied by 2^extra."""
    main = extra + sum(lg_count(Y, D) for Y, D in zip(radii, dims)) - dims[2] * log2(q)
    ideal = 1 + sum(lg_count(Y / sqrt(q), D) for Y, D in zip(radii, dims)) - dims[2] / 2 * log2(q)
    return main, ideal


def least_real(radii, dims, extra):
    """The least modulus that meets the target for the first term and the hypothesis 16 Y1 < q."""
    return max(2 ** ((extra - LOG_DELTA + sum(lg_count(Y, D) for Y, D in zip(radii, dims))) / dims[2]), 16 * radii[0])


@lru_cache(None)
def least_prime(radii, dims, extra):
    q = int(least_real(radii, dims, extra))
    q += (5 - q) % 8
    while not (prime(q) and terms(q, radii, dims, extra)[0] <= LOG_DELTA):
        q += 8
    assert 16 * radii[0] < q
    return q


def carries(g0, a):
    """Bounds on the coefficient x_i and the carry t_i at each position, for a value of at most 2^51."""
    x, t = [], []
    for i in range(d):
        x.append(2 ** 51 if i == 0 else t[i - 1] + (t[i - a] if i >= a else 0))
        t.append((x[i] + (g0 - 1) // 2) // g0)
    return x, t


class Scheme:
    """Widths, weights and radii of D.2 and D.3 for a set and a bound K on the parties.
    early and fresh replace the dimensions of the set; drop is the number of bits dropped from C."""

    def __init__(s, name, K, early=None, fresh=None, drop=9, modulus=least_prime):
        s.__dict__.update(SETS[name])
        s.name, s.K, s.drop = name, K, drop
        s.l1, s.m1 = early or s.early
        s.l2, s.m2, s.nu = fresh or s.fresh[min(x for x in s.fresh if x >= K)]
        s.g = [0] * d
        s.g[0], s.g[1], s.g[s.a] = s.g0, -1, 1
        s.ng, G = sqrt(s.g0 ** 2 + 2), 2 * s.Gam
        s.tx, s.t1 = sqrt(2) * s.eta1 * s.ng, sqrt(12) * s.eta
        T0 = 1.15 * sqrt(s.tc * (s.l1 + s.m1) * d)
        s.T = sqrt(s.Tf) * T0
        s.sg = s.alpha * s.T
        s.M = exp(s.t / s.alpha + 1 / (2 * s.alpha ** 2))
        s.gf = 3.5 * s.g0 * s.Gam / (T0 * sqrt(0.05))
        s.gk = 19.2 * s.Gam * s.tx * sqrt(K - 1) / ((s.g0 - 2) * T0 * sqrt(0.1))
        s.gx = 19.2 * s.Gam * s.tx * sqrt(K - 2) / (T0 * sqrt(0.15))
        s.se = sqrt(1.75 * s.sg ** 2 + s.tc * 4 ** drop / 12)
        s.wx = s.sg * sqrt(s.gf ** 2 + (s.ng * s.gk) ** 2 + (K - 2) * s.gx ** 2)
        s.so = s.t1 * sqrt(2 * s.Gam ** 2 + s.tc)
        s.sp = sqrt(1.75 * s.so ** 2 + s.tc * 4 ** s.nu / 12)
        s.sY = sqrt(2 * (s.t1 ** 2 + 4 ** s.nu / 12))
        s.keep = 156 * 2 ** (drop - 9)  # Adv's bound on the rounding error
        s.B1 = (G * s.beta_f / 16 + 2.4 * s.gf * s.sg, 2 * G + 2.1 * s.sg, (s.keep + 2) * G + 2.1 * s.se)
        s.B2 = (G * (4.8 * s.wx + 1.32 * sqrt(2) * G * s.tx), 1.11 * G * (4 * s.so + sqrt(2) * G * s.t1),
                1.10 * G * (4 * s.sp + G * s.sY))
        s.D1, s.D2 = (d, s.l1 * d, s.m1 * d), (d, s.l2 * d, s.m2 * d)
        s.lg_ternary = log2(comb(d, s.tc)) + s.tc
        s.pairs = 1 + 2 * s.lg_ternary  # log2 of 2|C|^2, with |C| bounded by all ternary elements of weight tc
        s.q1, s.q2 = modulus(s.B1, s.D1, s.pairs), modulus(s.B2, s.D2, 0)
        s.n3, s.N3 = s.k3 * d, (s.l2 + 2) * d
        s.s3 = sqrt(20 * s.eta1 ** 2 + 4 ** 5 / 6)  # width of the noise that Rec rounds away

    def instance(s, which):
        """Dimension, samples, modulus and width of the early commitment (0), the fresh one (1) or the masked input (2)."""
        return [(s.l1 * d, s.m1 * d, s.q1, 1), (s.l2 * d, s.m2 * d, s.q2, sqrt(2) * s.eta),
                (s.n3, s.N3, s.q3, sqrt(2) * s.eta1)][which]

    def block(s, which):
        return lwe_block(*s.instance(which))
