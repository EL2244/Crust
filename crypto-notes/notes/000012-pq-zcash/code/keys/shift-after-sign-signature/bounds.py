#!/usr/bin/env python3
"""The statistical terms of the theorems for the three sets. Every figure is a base-2 logarithm unless marked.
Pass rates come from test.out and are lowered by five standard errors. Rand is capped at 2^14 passes."""
import re
from math import log, log2, log1p, pi, sqrt, exp, e, comb, ceil

# set: d, l1, l2, k, q, sigma1, sigma2, rho1, rho2, J, M, lambda, -log delta, -log eta_s, nu0
SETS = {'I': (128, 9, 7, 31, 319733, 793, 913, 67, 121, 102, 18, 256, 66, 96, 1),
        'II': (128, 9, 8, 31, 288733, 1201, 1431, 133, 193, 70, 16, 256, 131, 160, 2),
        'III': (256, 5, 4, 60, 464413, 1659, 2213, 86, 214, 56, 16, 384, 131, 160, 2)}
rates = re.findall(r'pass rates of (\d+): keys ([\d.]+), randomisers ([\d.]+); grid step ([\d.]+)', open('test.out').read())
assert len(rates) == len(SETS)
LE, YEAR = log2(e), log2(50000 * 4 * 365.25 * 86400)
f = lambda *v: ' '.join('%.3f' % a for a in v)


def add(*x):
    """log of a sum"""
    t = max(x)
    return t + log2(sum(2.0 ** (a - t) for a in x))


def theta(a):
    """log of theta(a)"""
    return log2(sum(exp(-a * j * j) for j in range(-200, 201)))


def excess(blocks):
    """Upper bound on the log of prod theta(a)^c - 1 when every a is large: theta(a) - 1 < 3 exp(-a), e^x - 1 < 2x."""
    x = add(*(log2(3 * c) - a * LE for c, a in blocks))
    assert x < -1 and min(a for c, a in blocks) > 1
    return 1 + x


def eF(qF, qc):
    return add(2 + qF + (log2(3) + qc) / 2 - 256, log2(9) + 2 * qc - 512)


def tries(p):
    """entropy of a geometric count with success rate p"""
    return (-p * log2(p) - (1 - p) * log2(1 - p)) / p


for (name, p), r in zip(SETS.items(), rates):
    d, l1, l2, k, q, s1, s2, r1, r2, J, M, lam, dl, es, nu = p
    low = lambda v: float(v) - 5 * sqrt(float(v) * (1 - float(v)) / int(r[0]))
    pk, po, pn = low(r[1]), log2(low(r[2])), float(r[3])
    m1, n = l1 * d, l2 * d
    m, qn, L, C = m1 + n, n * log2(q), 128 * M, log2(comb(d, k)) + k
    eta = excess([(m, pi ** 2 / max(r1 ** -2 + 2 * k * k * s1 ** -2, r2 ** -2 + 2 * k * k * s2 ** -2))])
    assert eta < -1000  # so eta-bar is 1 in double precision
    kappa = lambda v1, v2: m1 / 2 * log2(v1 / (4 * pi)) + n / 2 * log2(v2 / (4 * pi))
    rest = lambda w1, w2: add(qn + excess([(m1, q * q / (4 * w1 * w1)), (n, q * q / (4 * w2 * w2))]),
                              1 + qn / 2 + m1 * theta(q / (4 * w1 * w1)) + n * theta(q / (4 * w2 * w2)))
    kap = [kappa(r1 ** -2 + a * k * s1 ** -2, r2 ** -2 + a * k * s2 ** -2) for a in range(4)]
    psi = lambda u: -m / 2 * (u - 1 - log(u)) * LE
    U, R = [0.5 + i / 20000 for i in range(10001)], rest(r1, r2)
    e0 = kap[0] + add(qn, R)                                   # epsilon_0^2
    e1 = lambda a, u: kap[a] + add(qn + psi(2 * u), R)         # epsilon_1^2
    eU = lambda a, N: min(add(psi(u), (N + e0) / 2, (N + e1(a, u)) / 2) for u in U) - po
    e3 = lambda a, N: N + min(add(1 + psi(u) - po, e1(a, u) - 1 - po, 2 + e0 - 2 * po) for u in U)
    chi = n * log2(ceil(q / J) / q) + add(0, kappa(s1 ** -2, s2 ** -2) + add(qn, rest(s1, s2)))
    p0 = (1 - 2.0 ** -dl) / M
    stop = L * log1p(-p0) * LE
    eH = lambda a, N, x: add(add(0, C) + log2(1 + 1 / p0 + L) + N + (3 * lam + x) / 2, log2(a) + stop)
    tag = add(-137, log2((lam + 1) * log(2) / 2) / 2 - (lam + 272) / 2)
    cap = -2 ** 13 * 2 ** po * pn * LE
    ns = lambda a: log2((2 ** 14 + a * L) * (m + 1))
    # 2^N keys and a choice among 2^S seeds for (A, b), with phi = 2^-20
    link = lambda a, N=30, S=0: 1 + add(log2(a) - dl, eU(a, N + S + 21), tag, eH(a, N + S, chi + 100 + S), ns(a) - es, cap,
                                        N + S + 23 + e0 - 2 * po)
    lost = lambda s: 2.0 ** (s - dl) * LE - log2(pk)
    print('set', name)
    print(' length of r over length of s; length of cs (not logs):', f(sqrt((m1 * r1 ** 2 + n * r2 ** 2) / m), sqrt(k * m)))
    print(' first block: error of a response, width left (not logs), bits learned:',
          f(s1 / sqrt(k), (r1 ** -2 + k * s1 ** -2) ** -.5, log2(1 + k * r1 ** 2 / s1 ** 2) / 2))
    print(' q^n kappa_a, a = 0, 1, 2, 3:', f(*(qn + x for x in kap)))
    print(' masking at N = 2^1, 2^30, 2^51, one | two signatures:', f(*(eU(1, N) for N in (1, 30, 51))), '|', f(*(eU(2, N) for N in (1, 30, 51))))
    print(' linking per action, one and two signatures; over a year:', f(link(1), link(2)) + ';', f(YEAR + link(nu)))
    print(' linking per action for 2^43 keys; for 2^30 keys and 2^32 seeds, and twice its masking term:',
          f(link(nu, 43)) + ';', f(link(nu, 30, 32), 1 + eU(nu, 83)))
    print(' bits lost at 2^30, 2^64, 2^70, 2^128:', ' '.join('%.4g' % lost(s) for s in (30, 64, 70, 128)))
    print(' bits added by finite samplers at 2^%d:' % (es - 32), '%.4f' % (2.0 ** -32 * L * (m + 1) * LE))
    print(' epsilon_3 at N = 1, 2^30; 4/p_ok:', f(e3(nu, 0), e3(nu, 30)) + ';', f(2 - po))
    print(' q_c epsilon_3 over a year at 2^30 keys; for all but 2^-20 of the pairs:', f(YEAR + e3(nu, 30)) + ';', f(YEAR + e3(nu, 30) + 20))
    print(' quantum queries at which Q^2/|C| voids Theorem 2 (2^30 keys, q_s = 2^64) and Theorem 3 (a year):',
          f((C - 30 - lost(64)) / 2, (C - YEAR - (2 - po)) / 2))
    print(' bits in the number of tries of KeyGen (not a log):', f(tries(float(r[1]))))
    print(' eta, chi, (1 - p0)^L:', f(eta, chi, stop))
    print(' epsilon_H at 2^64 keys, epsilon_prog at Q = 2^256, tag:', f(eH(nu, 64, chi), 3 + 384 + chi / 4, tag))
    print(' cap on Rand, draws n_s, terms in Theta:', f(cap, ns(nu), kap[2] + R))
    print(' size of the challenge set; quantum queries to guess a challenge:', f(C) + ';', f(C / 2))
print('actions in a year; epsilon_F at 2^128 queries for one action and for a year:', f(YEAR) + ';', f(eF(128, 0), eF(128, YEAR)))
print('rollback bound at p = 1/4, K = 48 (not a log): %.3f' % (1 - (15 / 16) ** 48))
print('ML-DSA-65: size of the challenge set; quantum queries to guess a challenge:', f(log2(comb(256, 49)) + 49) + ';', f((log2(comb(256, 49)) + 49) / 2))
print('quantum key generations to find one of 2^30 seeds of 256 and of 384 bits:', f((256 - 30) / 2, (384 - 30) / 2))
