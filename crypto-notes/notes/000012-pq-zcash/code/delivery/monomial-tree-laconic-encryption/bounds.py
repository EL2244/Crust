"""Evaluates the conditions, error terms and sizes of Section H at its parameter sets."""

from math import comb, ceil, e, exp, expm1, log, log2, pi, sqrt

PHI, ETA, SST, LN2 = 256, 2.37, 3.19, log(2)
EPS = 4.01 * exp(-2 * pi**2 * ETA**2)
S0 = sqrt(SST**2 + 1 / (ETA**-2 - SST**-2))
LB, LPAT = log(comb(128, 14)), log(comb(255, 9) * 2**9)
SLACK = (1 + 1e-9) ** 2  # allowance on each squared test bound (Section C)


def u(d, x):
    a, b = 1, 1e4
    for _ in range(100):
        m = (a + b) / 2
        a, b = (m, b) if d / 2 * (m - 1 - log(m)) < x else (a, m)
    return b


def hw(s, c):
    assert s > S0
    t2 = c / (S0**-2 - s**-2)
    return sqrt(t2 / (1 - ETA**2 / t2))


def prime(p):  # Miller-Rabin; these bases are exact below 2^64
    d, r = p - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    return all(
        pow(a, d, p) == 1 or any(pow(a, d << i, p) == p - 1 for i in range(r))
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    )


def modulus(n):
    q = int(2 ** (4.3 * n + 2)) // 512 * 512 + 1
    while not prime(q):
        q -= 512
    return q


def odd(d):
    return int(d) - 1 + int(d) % 2


def up(a, b):
    return -(-a // int(b))


def size(q, d):
    return ceil(32 * log2(up(q, d) | 1))


def fr(a, x):
    return sqrt(u(2 * a, x + log(128)) * a * PHI)


def b_r(n, q):
    return 160 * q ** (1 / 7) * sqrt(u(14 * n, 607 * LN2) * 7 * n * PHI)


def slack(n):
    return SLACK * u(2 * n, 19 * LN2), SLACK * u(28 * n, 12 * LN2 + LB)


def level(n, q, beta, cap):
    return n * PHI * cap * (beta**2 + 1) / 4, n * PHI * cap * up(q, beta) ** 2 / 4


def reuse(n, q, ss, steps):
    """Proposition 1: log2 of the probability that its two conditions fail, by Lemma 3(a); steps lists (beta_j, Delta_j)."""
    worst = 0
    for beta, d in steps:
        b = up(q, beta)
        top, room = (q - b) / (4 * b), b / 2 - d
        assert room > 0
        worst += 2 * n * PHI * (exp(-(top**2) / (2 * ss**2)) + exp(-(room**2) / (4 * ss**2)))
    return 'below -1000' if worst < 2**-1000 else f'{log2(worst):.1f}'


def witness(n, beta, degrees):
    """Estimated bytes of a witness: entropy of a normal coefficient of deviation beta sqrt(D / 6), or of the
    triangular distribution on (-beta, beta) at degree 1."""
    bits = [log2(beta) + log2(e) / 2 if D == 1 else log2(beta * sqrt(D / 6 * 2 * pi * e)) for D in degrees]
    return bits[0], sum(bits) * n * PHI / 8


def failure(Theta, V, products):
    """log2 of delta_1 or delta_2 at the best theta; products lists the arguments of each Psi."""

    def f(th):
        out = LPAT - 9 * th * Theta + 4.5 * th**2 * V
        for a, tau, s, C in products:
            y = (9 * th * tau * s) ** 2
            out += -a * PHI / 18 * log(1 - y) + 4.5 * (th * s * C) ** 2 / (1 - y)
        return out

    a, b = 0, min(1 / (9 * tau * s) for _, tau, s, _ in products) * (1 - 1e-9)
    for _ in range(200):
        c, d = (2 * a + b) / 3, (a + 2 * b) / 3
        a, b = (a, d) if f(c) < f(d) else (c, b)
    return f(a) / LN2


def laconic(n, L, B, beta, ss, sD, d0, dj, dD):
    q, (uo, us) = modulus(n), slack(n)
    (pv, pl), (d0, dj, dD) = level(n, q, beta, 511), map(odd, (d0, dj, dD))
    Bv = sqrt(uo * (L * pv + L**2 * pl)) + b_r(n, q) + 1
    assert sD >= hw(ss, B) * Bv
    V = sD**2 + ss**2 * (2**12 + L * sqrt(us * pl)) ** 2 + L * (ss**2 + dj**2 / 12) * us * pv
    fail = 1 + failure(q / 4 - 1 - dD / 2, V, [(n, sqrt(ss**2 + d0**2 / 12), SST, 0)])
    stat = (2 * B + 3) * (n + (L + 7) * n + B + 1) * PHI * EPS
    total = 32 + n * size(q, d0) + L * n * size(q, dj) + B * size(q, dD)
    print(f'laconic n={n} L={L} B={B}: q = {q}, the condition of Theorem 1 holds')
    print(
        f' log2: 2 delta_1 {fail:.2f}, statistical term {log2(stat):.2f}; '
        f'48 s_* B_w / q = {48 * SST * sqrt(us * (L * pv + L**2 * pl)) / q:.3f}'
    )
    print(
        f' bytes: ciphertext {total}, index block {n * size(q, dj)}, ring element {size(q, 1)}, '
        f'digest {n * size(q, 1)}, all digests {B * n * size(q, 1)}'
    )
    bits, wit = witness(n, beta, [511] * 3 + [1] * (L - 3))
    print(
        f' s_D / B_v = {sD / Bv:.2f}, slacks {uo:.2f} {us:.2f}, log2 failure of the conditions of Proposition 1 '
        f'{reuse(n, q, ss, [(beta, dj)] * L)}'
    )
    print(
        f' witness with three full nodes and the rest of degree 1: {bits:.1f} bits per coefficient at a full node, '
        f'{wit / 1e3:.1f} kB in all'
    )


def batch(n, L, ka, be0, be1, betas, st, ss, sK, tau, tau2, sP, sD, steps, w=2, Q=1024):
    q, (uo, us), m, m1 = modulus(n), slack(n), 2 * n, 2 * (n + 1)
    dA1, dA2, dP, dj, dL, dD = map(odd, steps)
    levels = [level(n, q, betas[0], 511) + (dj,)] * (L - 1) + [level(n, q, betas[1], 63) + (dL,)]
    pg, pl0 = SLACK * m * PHI * (be0 + 1) ** 2 / 4, SLACK * n * PHI * up(q, be0**2) ** 2 / 4
    Bg, Sg = sqrt(u(2 * m, 10 * LN2) * pg), sqrt(u(28 * m, 3 * LN2 + LB) * pg)
    Bl, Sl = sqrt(u(2 * n, 10 * LN2) * pl0), sqrt(u(28 * n, 3 * LN2 + LB) * pl0)
    x = 130 * LN2
    xQ = x + log(Q)
    BK, BY = (1 + ka) * sK * fr((2 * n + 1) * m, x), SST * fr((2 * n + 1) * m1, x)
    Bp = (1 + ka) * sqrt((tau * fr(2 * n * w, xQ)) ** 2 + (tau2 * fr(m1 * w, xQ)) ** 2)
    C = [ka * s * sqrt(u(28 * a, xQ + LB) * a * PHI) for a, s in ((n, tau), (n, tau), (m1, tau2))]
    Bv = (
        sqrt(uo * sum(pv for pv, _, _ in levels) + (Bl + sum(sqrt(uo * pl) for _, pl, _ in levels)) ** 2)
        + 2 * b_r(n, q)
        + 2**22
    )
    Bz = (
        sqrt(sum(s**2 * u(a * PHI, xQ) * a * PHI for a, s in ((2 * n, tau), (m1, tau2))))
        + sqrt(sum(c**2 for c in C))
        + BK * Sg
    )
    sg, sl = 1.01 * ETA * be1, 1.01 * ETA * up(q, be1**2)
    nu = 1 - ETA**2 / sg**2
    assert 8 <= be1 <= up(q, be1**2) and nu * tau2**2 > sg**2 and w <= n  # side conditions
    taub2 = (sl**2 + (BY * sg) ** 2 * nu * tau2**2 / (nu * tau2**2 - sg**2)) / nu
    assert hw(st, 1) ** 2 * ((BK / sP) ** 2 + (Bp / sD) ** 2) <= 1  # C1
    assert tau**2 >= (hw(sK, Q) * Bg) ** 2 + taub2  # C2
    assert sD**2 >= tau**2 + (hw(ss, w) * Bv) ** 2  # C3
    assert 48 * SST * Bz <= q  # C4
    s1, s2 = (sqrt(st**2 + d**2 / 12) for d in (dA1, dA2))
    Theta = q / 4 - 1 - dD / 2 - (s1 * sqrt(u(PHI, 132 * LN2) * PHI) + 1) * BK * Sg / 3
    V = (
        sD**2
        + (sP**2 + dP**2 / 12) * Sg**2
        + ss**2 * (Sl + sum(sqrt(us * pl) for _, pl, _ in levels)) ** 2
        + sum((ss**2 + d**2 / 12) * us * pv for pv, _, d in levels)
    )
    fail = log2(2 * w) + failure(Theta, V, [(n, tau, st, C[0]), (n, tau, s1, C[1]), (m1, tau2, s2, C[2])])
    d1, dK, ds = (2 * n + 1 + m1) * PHI, (2 * n + 1) * m * PHI, (n + (L + 6) * n + 14 * w) * PHI
    e1, e2 = (Q * (2 * dK + 9 * d1) + dK) * EPS, (6 * d1 + (2 * w + 2) * ds) * EPS
    parts = {
        'c_A1': n * size(q, dA1),
        'c_A2': m1 * size(q, dA2),
        'c_P': m * size(q, dP),
        'index blocks': sum(n * size(q, d) for _, _, d in levels),
        'c^D': w * size(q, dD),
        'seed': 32,
    }
    print(f'batch n={n} L={L} kappa={ka:.3g}: (C1) to (C4) hold')
    print(
        f' log2: 2 w delta_2 {fail:.2f}, epsilon_1 {log2(e1):.2f}, '
        f'statistical terms (a) {log2(5 * 2**-130 + 2 * e1 + e2):.2f} '
        f'and (b) {log2(5.6 * 2**-130 + e1 + e2 + 2**fail):.2f}'
    )
    print(f' bytes: ciphertext {sum(parts.values())} =', ' + '.join(f'{v} ({k})' for k, v in parts.items()))
    one = size(q, 1)
    print(
        f' bytes: P {n * m * one}, w_T {n * one}, share of a release {(n + m1) * one}, '
        f'shares per member and key period {(n * m + Q * (n + m1)) * one}'
    )
    print(
        f' log2 failure of the conditions of Proposition 1 '
        f'{reuse(n, q, ss, [(betas[0], dj)] * (L - 1) + [(betas[1], dL)])}'
    )
    if ka:
        ratios = [
            BK / (1 + ka) / (sK * sqrt(2 * n * m * PHI)),
            Bp / (1 + ka) / sqrt(w * PHI * (2 * n * tau**2 + m1 * tau2**2)),
        ]
        ratios += [c / ka / (s * sqrt(a * PHI)) for c, (a, s) in zip(C, ((n, tau), (n, tau), (m1, tau2)))]
        print(
            ' bound for one part over its typical Euclidean length: C_K %.2f, C_p %.2f, C_i %.2f %.2f %.2f'
            % tuple(ratios)
        )


LACONIC = [
    (9, 3, 1, 927000, 7.2, 4.35e10, 6.61e8, 135, 1.56e10),
    (10, 3, 27, 4230000, 13.4, 7.51e11, 7.94e9, 413, 5.11e12),
    (10, 29, 1, 8580000, 7.3, 9.4e11, 3.72e9, 95, 3.02e10),
    (11, 29, 30, 30800000, 13.7, 2.09e13, 8.22e10, 509, 1.15e13),
]
BATCH = [
    (
        9,
        2,
        0,
        237,
        444,
        (1160000, 525000),
        6.6,
        7.9,
        5.4,
        2.3e7,
        1090,
        132000,
        3.85e10,
        (67, 1.51e6, 1.1e7, 89, 559, 1.72e10),
    ),
    (
        9,
        3,
        0,
        282,
        435,
        (1410000, 754000),
        6.2,
        7.9,
        5.4,
        2.39e7,
        1070,
        114000,
        4.37e10,
        (57, 1.35e6, 8.04e6, 63, 337, 1.3e10),
    ),
    (
        9,
        4,
        0,
        331,
        436,
        (1630000, 1140000),
        5.8,
        8.0,
        5.4,
        2.41e7,
        1070,
        97800,
        4.91e10,
        (47, 1.13e6, 6.03e6, 45, 187, 9.15e9),
    ),
    (
        9,
        3,
        sqrt(7),
        252,
        866,
        (1440000, 743000),
        7.0,
        7.6,
        6.5,
        7.93e6,
        2590,
        399000,
        4.64e10,
        (29, 126000, 8.1e6, 55, 309, 1.1e10),
    ),
    (
        9,
        3,
        7,
        177,
        1220,
        (1860000, 2060000),
        8.0,
        6.0,
        7.9,
        5.24e6,
        18000,
        1.12e6,
        6.22e10,
        (5, 2197, 3.65e6, 13, 35, 1.06e9),
    ),
]

if __name__ == '__main__':
    print(
        f'constants: log2 epsilon {log2(EPS):.2f}, s_0 {S0:.3f}, log2 of the number of patterns {LPAT / LN2:.2f}, '
        f'base of the union bound in Lemma 5 {2.02 * 48**6 / 34**7:.3f}'
    )
    for n in range(3, 65):  # the constants of Lemmas 5 and 7 and of Theorem 1(b) that depend on the rank
        assert log2(14 * n * PHI) - 2 * pi**2 * (160 / 34) ** 2 / LN2 < -610 and n * PHI > 600
        assert SST**2 * u(2 * n, 1007 * LN2) * n * PHI <= 2**24
    print('the constants of Lemma 5, Lemma 7 and Theorem 1(b) hold at ranks 3 to 64')
    for p in LACONIC:
        laconic(*p)
    for p in BATCH:
        batch(*p)
    key = 9 * size(modulus(9), 1)
    print(f'full registry of the first laconic set: {2**27 * key / 1e12:.2f} TB of keys, {1 + 512 + 512**2} nodes')
    n, beta = LACONIC[3][0], LACONIC[3][3]
    print(
        f'fourth laconic set, 2^29 random indices: four levels of degrees 511, 511, 511, 5 take '
        f'{witness(n, beta, [511] * 3 + [5])[1] / 1e3:.1f} kB, 29 full levels {witness(n, beta, [511] * 29)[1] / 1e3:.1f} kB'
    )
    nodes = sum(-(512**j) * expm1(-(2**29) / 512**j) for j in range(29))
    print(f' expected nodes {nodes:.3g}, core-hours at 0.46 ms per node {nodes * 0.46e-3 / 3600:.0f}')
    for name, ct in (('ML-KEM-512', 768), ('ML-KEM-1024', 1568)):
        print(f'ten {name} ciphertexts, each with a 32-byte share and a 16-byte tag: {10 * (ct + 48)} bytes')
    for n in (9, 11):  # terms that the theorems leave to an implementation (Sections A, E and G)
        full = 511 * n * size(modulus(n), 1)
        bias = [1 + (log2(a) - 128) / 2 for a in (n * PHI, 2 * 511 * n * PHI)]
        print(
            f'rank {n}: 511 children take {full / 1e6:.1f} MB, log2 of 2 Q_H^2 times their bits at Q_H = 2^64 '
            f'{129 + log2(8 * full):.1f}; log2 of the cost per query of 128 spare bits: dummy {bias[0]:.1f}, coins {bias[1]:.1f}'
        )
    print(
        'log2 per quantum query: 32 bytes of sender randomness %.1f, hashed identity named first %.1f (L=29) and %.1f (L=3)'
        % (1 - 256 / 2, 1 - 9 * 29 / 2, 1 - 9 * 3 / 2)
    )
    print(f'log2: core-SVP cost at block size 624 {0.292 * 624:.1f}, Q_H at which Q_H^2 reaches it {0.146 * 624:.1f}')
