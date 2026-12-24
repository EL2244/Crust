#!/usr/bin/env python3
"""Parameters of the LWE instance: block sizes, noise bound, loss, statistical term and sizes.

With --header, prints params.h, the parameter sets that pcp.h includes."""

import os
import sys
from math import ceil, e, exp, log, log2, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import ANCHOR, core_svp, lwe_block

p = 2**31 - 2**24 + 1
J = 10  # multiples 8^j for each check
BLOCK = ANCHOR['lwe']['ML-DSA-65']
ETA_SMOOTH = 5.75  # L_1 is smoothed at 5.75 p
T_MAIN, T_SIDE = 41 * log(2), 44 * log(2)  # failure 2^-41 for the norm test, 2^-44 for each side event


class Set:
    """2^lg gates, K checks, an extension of the given degree, V verifiers and N slots.
    Level i has modulus q_i, dimension n_i, centered binomial noise eta_i, and drops c_i low bits of its digest.
    q_1 = p 2^a, q_2 = 2^l2, q_3 = 2^l3. Level 2 reads digits of b2 bits. Each U has u bits."""

    def __init__(s, name, lg, K, degree, V, N, rho, a, n1, eta1, c1, b2, l2, n2, eta2, c2, l3, n3, eta3, c3, u):
        s.__dict__.update(locals())
        del s.__dict__['s']
        s.W = J * K
        s.ell = 2 * 2**lg + 3 * degree  # wires, blinding terms and quotient (see pcp.h)
        s.pad = n1 + 9
        s.rows1 = s.ell + s.pad
        kept = 31 + a - c1
        s.digits = [b2] * (kept // b2) + [kept % b2] * (kept % b2 > 0)
        s.rows2 = n1 * len(s.digits)
        s.rows3 = n2 * (l2 - c2)


def squares(groups, t):
    """Bound on a sum of squares of independent centered uniform variables, failing with probability e^-t.
    A group (count, m) has variables uniform on m consecutive values, centered at 0. Bernstein's inequality,
    with mean at most m^2/12, variance at most m^4/180 and range at most m^2/4."""
    mean = sum(c * m**2 / 12 for c, m in groups)
    var = sum(c * m**4 / 180 for c, m in groups)
    return mean + sqrt(2 * var * t) + max(m for c, m in groups) ** 2 / 4 * t / 3


def least(ok, lo, hi):
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return hi


def gaussian_norm2(n, rho, t):
    """Banaszczyk: a discrete Gaussian on a coset of a smoothed lattice has norm at most c rho sqrt(n)."""
    c = least(lambda c: log(2.01) + n * (log(c * sqrt(2 * pi * e)) - pi * c * c) <= -t, 1 / sqrt(2 * pi), 2)
    return c * c * rho * rho * n


def noise_norm2(s):
    """beta_E^2: a bound on every row's absolute sum in E^T E, for honest keys."""
    t, v = T_SIDE + log(s.K * s.K * 2), s.V * s.eta1 / 2
    diag = v * (s.rows1 + 2 * sqrt(s.rows1 * t) + 2 * t)
    return ceil(diag + (s.K - 1) * sqrt(2 * t * v * diag))


def variances(s):
    """Subgaussian variances of z/q: one rank-one part for each check, and three parts for each coordinate."""
    q1, rho0 = p * 2**s.a, sqrt(2) * ETA_SMOOTH * p
    t1 = T_SIDE + s.n1 * log(2**31 / p)  # d is uniform below q_1, not below the power of two above it
    x2 = gaussian_norm2(s.rows1, rho0, T_SIDE)
    v1 = (s.V * s.eta1 / 2 * (x2 + squares([(s.n1, 2**s.c1)], T_SIDE)) + rho0**2 * noise_norm2(s) / (2 * pi)) / q1**2
    v2 = (
        s.V
        * (
            (s.eta2 / 2 + 1 / 4) * squares([(s.n1, 2**b) for b in s.digits], t1)
            + s.eta2 / 2 * squares([(s.n2, 2**s.c2)], T_SIDE)
        )
        / 4**s.l2
    )
    v3 = s.V * s.eta3 / 2 * (s.N * s.rows3 / 4 + squares([(s.n3, 2**s.c3)], T_SIDE)) / 4**s.l3
    return v1 * sum(64**j for j in range(J)), v2, v3, 4.0**-s.u / 12


def beta(s):
    """beta/q. If E exp<a,z> <= exp(a^T M a/2) then E exp(h |z|^2) <= det(1 - 2hM)^(-1/2); Markov at the best h."""
    v1, v2, v3, vu = variances(s)
    small = v2 + v3 + vu
    big = small + v1
    best = min(
        (T_MAIN - s.K * log(1 - f) / 2 - (s.W - s.K) * log(1 - f * small / big) / 2) * 2 * big / f
        for f in (i / 400 for i in range(1, 400))
    )
    return sqrt(best) + 2**-27  # the last term covers fixed-point arithmetic


def zero_probability(rho, cut=80):
    """Pr[sum of h_j 8^j over j < J is 0 mod p], for discrete Gaussian h_j."""
    w = {h: exp(-pi * h * h / rho**2) for h in range(-cut, cut + 1)}
    rest = {i * p: 1.0 for i in range(-6, 7)}
    for _ in range(J):
        new = {}
        for v, mass in rest.items():
            for h in range(-cut + (v + cut) % 8, cut + 1, 8):
                new[(v - h) // 8] = new.get((v - h) // 8, 0) + mass * w[h]
        rest = new
    return rest[0] / sum(w.values()) ** J


def soundness(s):
    """kappa, nu, eps_L, I, S, loss and statistical term of Theorem 2."""
    b, S = beta(s), (1 + 2 * J) * s.K
    eps = (2 * 2**s.lg + 2 * s.degree) / (p**s.degree - 2 * p ** (s.degree // 2))
    kappa, nu = exp(-pi * s.rho**2 * b * b), zero_probability(s.rho) ** s.K
    I = log(1 / (2.12 * sqrt(eps))) + 2
    return kappa, nu, eps, I, S, log2(4.7 * S * I / kappa), (nu + 4.3 * sqrt(eps)) / kappa


def theorem3(kappa, nu, eps, S, lam, floor, T):
    """log2 of m at eps' = 2^-floor, and of the bound on eps from integrating Theorem 3 above that floor.
    T is log2 of T_0 + T_1. Above the floor, m grows at least in proportion to eps'."""
    m = kappa**4 * 2**-floor / 8 - nu
    span = floor * log(2)
    time = (125 * span + 1) * 2**T + 126**2 / 2 * 2**floor
    return log2(m), log2(2**-floor + 1.12 * (eps / m**2 * 2**-floor + 2**-120 * span + S * time / 2**lam))


def theorem4(kappa, nu, eps, S, lam, T):
    """log2 of the bound on Fail and of the extractor's runs, at the best mu. T is log2 of T_0 + T_1."""
    mu = (90 * S * 2 ** (T - lam)) ** (2 / 3)
    square = mu + 2**-128 + eps + 2 * S * (90 / sqrt(mu) + 6) * 2 ** (T - lam)
    return log2((nu + sqrt(square)) / kappa), log2(90 / sqrt(mu) + 4)


def sizes(s):
    """Bytes: header, y and U together, early and late parts of the key."""
    up = lambda bits: -(-bits // 8)
    early = s.K * (s.rows1 * s.a + s.pad * 31) + s.W * (s.rows2 * s.l2 + s.N * s.rows3 * s.l3)
    return (up(s.n3 * (s.l3 - s.c3)), up(31 * s.degree + s.W * s.u), up(early), up(s.K * s.ell * 31))


def blocks(s, less=0):
    return [
        lwe_block(n - less, min(m, 2 * (n - less)), q, sqrt(eta / 2))
        for n, m, q, eta in (
            (s.n1, s.rows1, p * 2**s.a, s.eta1),
            (s.n2, s.rows2, 2**s.l2, s.eta2),
            (s.n3, s.N * s.rows3, 2**s.l3, s.eta3),
        )
    ]


def log2sum(xs):
    top = max(xs)
    return top + log2(sum(2 ** (x - top) for x in xs))


def smoothing(s):
    """log2 of the dual mass of L_0, and of the mean over A_1 of what L_1 adds to it, at parameter 5.75 p.
    A nonzero a mod q_1 of order r makes A_1 a / q_1 uniform on (1/r) Z mod 1. There are at most r^n of them."""

    def mass(step):
        """Mass of step * Z at parameter 1, by Poisson summation when the step is small."""
        if step >= 1:
            return 1 + 2 * sum(exp(-pi * (step * m) ** 2) for m in range(1, 9))
        return (1 + 2 * sum(exp(-pi * (m / step) ** 2) for m in range(1, 9))) / step

    base = log2(2 * s.ell) - pi * ETA_SMOOTH**2 / log(2) + 1e-9
    terms = []
    for b in range(s.a + 1):
        first = log2(mass(ETA_SMOOTH / 2**b) / 2**b) if b else 2**base / s.ell / log(2)
        for r in (2**b, p * 2**b):
            if r > 1:
                terms.append(s.n1 * log2(r) + s.ell * first + s.pad * log2(mass(ETA_SMOOTH * p / r) / r))
    return base, log2sum(terms)


#           name    lg  K  deg V   N rho   a    n1 eta c1  b2  l2    n2 eta c2  l3    n3 eta c3  u
SETS = [
    Set('one', 16, 6, 10, 16, 1, 5, 47, 4736, 2, 36, 11, 27, 1696, 2, 13, 15, 976, 2, 4, 6),
    Set('packed', 16, 6, 10, 16, 16, 5, 47, 4736, 2, 36, 6, 22, 1392, 2, 8, 17, 1088, 2, 5, 4),
    Set('toy-one', 6, 6, 10, 3, 1, 5, 42, 48, 2, 33, 11, 24, 32, 2, 13, 13, 32, 2, 4, 6),
    Set('toy-packed', 6, 6, 10, 3, 4, 5, 42, 48, 2, 33, 6, 19, 32, 2, 8, 13, 32, 2, 5, 5),
]

if __name__ == '__main__':
    if sys.argv[1:] == ['--header']:
        print('// Written by params.py --header\nconst Params SETS[] = {')
        for s in SETS:
            # fmt: off
            print('    {"%s", %s},' % (s.name, ', '.join(map(str, (
                s.lg, s.K, s.degree, s.V, s.N, s.a, s.n1, s.eta1, s.c1, s.b2, s.l2, s.n2, s.eta2, s.c2, s.l3, s.n3,
                s.eta3, s.c3, s.u, int(p * beta(s)), noise_norm2(s),
            )))))
            # fmt: on
        print('};')
        sys.exit()
    lam = core_svp(BLOCK, quantum=True)
    print(f'block size {BLOCK}: quantum core-SVP 2^{lam:.1f}, classical 2^{core_svp(BLOCK):.1f}')
    print(
        f'Poseidon2 over F_p at width 16: {3 * (8 * 16 + 20)} squarings, {2**16 // (3 * (8 * 16 + 20))} calls in 2^16'
    )
    for s in SETS[:2]:
        kappa, nu, eps, I, S, loss, stat = soundness(s)
        header, answer, early, late = sizes(s)
        steps = log2(2 * s.K * s.rows1 * s.n1 + s.W * (s.rows2 * s.n2 + s.N * s.rows3 * s.n3))
        base, extra = smoothing(s)
        delta = log2sum([base, extra + 128])
        print(f'{s.name}: K {s.K}, degree {s.degree}, {s.V} verifiers, {s.N} slot(s)')
        print(
            f'  rows {s.rows1} ({s.pad} of padding), {s.rows2}, {s.rows3}; dimensions {s.n1}, {s.n2}, {s.n3};'
            f' block sizes {blocks(s)}, and {blocks(s, 16)} at 16 dimensions fewer'
        )
        print(
            '  variances of z/q: level 1 %.2e (one direction per check), level 2 %.2e, level 3 %.2e, rounding of U %.2e'
            % variances(s)
        )
        print(
            f'  beta/q {beta(s):.4f}, beta_E {sqrt(noise_norm2(s)):.0f}, completeness error at most'
            f' 2^{log2(exp(-T_MAIN) + 7 * exp(-T_SIDE)):.1f}'
        )
        print(
            f'  rho {s.rho}: kappa 2^{log2(kappa):.2f}, nu 2^{log2(nu):.1f}, eps_L 2^{log2(eps):.1f}, I {I:.1f}, S {S}'
        )
        print(
            f'  loss {loss:.1f} bits ({loss + log2(S) + 2:.1f} at 2(log2 S + 1) bits for the hops),'
            f' statistical term 2^{log2(stat):.1f}, 2^{log2(stat) + 28.5:.1f} over 2^28.5 slots'
        )
        print(f'  loss in the term in C {log2(14.3 * I / kappa):.1f} bits')
        print(
            f'  one key takes 2^{steps:.1f} multiplications: LWE term 2^{loss + steps - lam:.1f} at that T_1,'
            f' 2^{loss + steps - lam + 28.5:.1f} over 2^28.5 slots'
        )
        print(
            f'  Theorem 3 at eps\' = 2^-56: kappa^4 eps\'/8 = 2^{4 * log2(kappa) - 59:.1f},'
            f' eps_L/m^2 = 2^{log2(eps) - 2 * (4 * log2(kappa) - 59):.1f}'
        )
        m, bound = theorem3(kappa, nu, eps, S, core_svp(BLOCK), 80, 78)
        print(f'  Theorem 3 from a floor of 2^-80: m 2^{m:.1f} there, eps at most 2^{bound:.1f} at T_0 + T_1 = 2^78')
        fail, runs = theorem4(kappa, nu, eps, S, lam, steps)
        print(
            f'  Theorem 4 at T = 2^{steps:.1f}: Fail at most 2^{fail:.1f}, 2^{runs:.1f} runs; reaches 1 at T ='
            f' 2^{least(lambda T: theorem4(kappa, nu, eps, S, lam, T)[0] >= 0, 0, lam):.1f}'
        )
        print(
            f'  smoothing at 5.75p: L_0 2^{base:.1f}, mean excess of L_1 2^{extra:.1f}, delta_1 2^{delta:.1f} for all but'
            f' 2^-128 of the A_1, 2 delta_1 = 2^{delta + 1:.1f}'
        )
        print(
            f'  bytes: header {header}, y and U {answer}, per proof {header / s.N + answer:.0f};'
            f' key {early + late} = {early} + {late}'
        )
