# Hash bits needed at the benchmark of Chiesa, Guan, Wang and Wu (ePrint 2026/2209):
# error 2^-40, PCP error 2^-42, time 2^60, length 2^30.
# Binding errors: (time)^2/2^bits in strict time, time/2^(bits/2) in expected time.
import numpy as np
from math import log2, sqrt, log, exp, pi, erf

l = 2.0**30
t = 2.0**60
tgt = 2.0**-40
e = 2.0**-42
Y = lambda z: sqrt(2 * l * z) + 2 * z


def hbound(L, lam):
    return max(L * (1 + 2 / lam) / (2 * (lam * lam - L)), exp(-lam * lam / (2 * (L + lam))))


# strict soundness: intensity lam, Poisson tail e^-z
best = (1e9,)
for lg in np.linspace(30, 40, 2001):
    lam = 2**lg
    z = 60
    N = lam + sqrt(2 * lam * z) + 2 * z
    h = l * (1 + 2 / lam) / (2 * (lam * lam - l)) + exp(-z)
    if tgt - e - h > 0:
        v = log2(N * N * t * t / (tgt - e - h))
        if v < best[0]:
            best = (v, lg)
print('strict soundness %.2f at lg intensity %.2f' % best)
# expected soundness at intensity 2 sqrt(l)
lam = 2 * sqrt(l)
h = hbound(l, lam)
print('expected soundness %.2f, h %.4f' % (2 * log2((1 + lam) * t / ((1 - h) * tgt - e)), h))
# the same under Fiat-Shamir, Theorem 1(d): 2^60 queries, no proof of work, PCP error 2^-102
Q = 2.0**60
print('Fiat-Shamir %.2f' % (2 * log2((1 + lam * Q) * t / ((1 - h) * tgt - Q * 2.0**-102))))
# fixed false x: Poi(M) runs in all, stop at the first clash; mean runs by the integral
D = np.logspace(-3, 3, 6001) * e
best = (1e9,)
for mu in np.linspace(0.2, 4, 381):
    M = mu * sqrt(l) / e
    x = M * D / sqrt(2 * l)
    lost = np.max((e + D) * np.exp(-x * x))
    runs = np.max((e + D) * sqrt(pi * l / 2) / D * np.array([erf(v) for v in x]))
    if tgt > lost:
        v = 2 * log2((1 + runs) * t / (tgt - lost))
        if v < best[0]:
            best = (v, mu)
print('fixed x, integral %.2f at c0 %.2f' % best)
# the same with mean runs bounded by W0 + eps*lam
u = np.logspace(-3, 3, 6001)
print(
    'fixed x, closed form %.2f at c0 %.2f'
    % min(
        (230 + 2 * log2((sqrt(pi / 2) + c) / (1 - np.max((1 + u) * np.exp(-c * c * u * u / 2)) / 4)), c)
        for c in np.linspace(0.25, 4, 376)
    )
)
# lossless finder
for r in [78, 3840]:
    N = 2 * Y(r * log(2)) + 2 * Y(log(2)) * (1 + (r - 1) * log(2))
    print(
        'lossless r=%d: %.2f; with 11 r sqrt(l) runs %.2f'
        % (r, 2 * log2((1 + N) * t / (tgt - e)), 2 * log2((11 * r * sqrt(l) + 1) * t / (tgt - e)))
    )
# expected knowledge, tables from m*l reruns
for m in [6, 8, 16, 64]:
    print(
        'knowledge m=%d: %.2f at beta %.3f, reruns %.1f l'
        % (
            (m,)
            + min(
                (
                    2 * log2(2 * (1 + 2 * Y(log(2)) * (1 + log(1 / (2 * b)))) * t / ((1 - 2 * b - 1 / m) * tgt - e)),
                    b,
                    m / (1 - 2 * b - 1 / m),
                )
                for b in np.linspace(0.02, 0.25, 231)
                if (1 - 2 * b - 1 / m) * tgt > e
            )
        )
    )
# reduction with l reruns and no loss
print('l reruns, no loss %.2f' % (2 * log2((l + 1) * t / (tgt - e))))
# strict knowledge: 2*Delta + l/n, n=2^74
best = (1e9,)
for lg in np.linspace(30, 40, 2001):
    lam = 2**lg
    h = l / (2 * lam * lam)
    R = (tgt - e - l / 2.0**74) / 2 - h
    if R > 0:
        v = log2(lam * lam * t * t / R)
        if v < best[0]:
            best = (v, lg)
print('strict knowledge %.2f at lg intensity %.2f' % best)
# lower bounds (printed as floors) from Theorem 3: 127 key queries, 78 challenge bits
k = 127
r = 78
b1 = (0,)
b2 = (0,)
for f in np.linspace(0.05, 0.9, 171):
    l0 = f * l
    l1 = l - l0
    a = tgt - e + l1 / 2.0**r
    for eta in np.linspace(0.02, 0.499, 959):
        c = (1 - eta) ** -3
        m0 = eta * l0 / (2.72 * k * 2 ** ((r + 2) / (eta * k)))
        n = (m0 - 1) * (1 - eta)
        if n >= sqrt(2 * l1 / c):
            v = 2 * log2(t * sqrt(l1 / (2 * c)) / a)
            if v > b1[0]:
                b1 = (v, f, eta)
        if n > 10:
            v = log2(2 * t * t / ((c / l1 + 2 / (n * (n - 1))) * a * a))
            if v > b2[0]:
                b2 = (v, f, eta)
print('floor, expected %.3f at l0/l %.3f eta %.3f' % b1)
print('floor, strict %.3f at l0/l %.3f eta %.3f' % b2)
# lower bound of Theorem 4(a) at q=128
q = 128
S = 2.0**43
r = log2(3 * S * (l * log(S) + 1))
for c in range(1, 40):
    if c * log2(2 * c * c * l / (2.72 * q**3)) >= r + 2:
        print('non-adaptive floor: f=%d, r=%.1f, calls %.2f' % (c, r, q / (6 * c)))
        break
# constant for chosen x at alpha=1/4: C sigma(lam d) >= (1+alpha)d - alpha with C = 1/sigma(lam)
d = np.linspace(0, 1, 2001)
n = 1.585
s = 1 - np.exp(-n * n * d * d / 2)
print('chosen x: lam/(sigma sqrt(l)) %.3f, least slack %.3f' % (n / s[-1], np.min(s / s[-1] - (1.25 * d - 0.25))))
# h(lam)=max_d(d-sigma(lam d)) on a grid against its closed bound
w = 0
dd = np.logspace(-12, 0, 40001)
for L in [1, 10, 1e3, 1e6, 2**30]:
    for n in [2, 2.5, 3, 4, 8, 30, 1000]:
        lam = max(n * sqrt(L), 10)
        y = lam * dd
        w = max(w, np.max(dd + np.expm1(L * (np.log1p(y / L) - y / L))) / hbound(L, lam))
print('largest h over its closed bound %.6f' % w)
# strict soundness for a string of bits: Lemma 1 holds with l/2
print(
    'strict soundness for a string of bits %.2f'
    % min(
        log2((lam + sqrt(120 * lam) + 120) ** 2 * t * t / (tgt - e - hbound(l / 2, lam) - exp(-60)))
        for lam in 2 ** np.linspace(34.3, 40, 1141)
    )
)
# two-run bound of Huang, Ilango and Ren (ePrint 2023/528, Theorem 5.8): 2 (error - e)^2 / l <= B(2t)
print('two runs %.2f' % log2((2 * t) ** 2 * l / (2 * (tgt - e) ** 2)))
# Chiesa et al. (ePrint 2024/1434, Theorem 2) at q=128: q B*(log2(q/z) t) + z, hidden constant 1, calls only
print(
    'non-adaptive, 128 queries %.2f'
    % min(2 * log2(q * log2(q / z) * t / (tgt - e - z)) for z in 2 ** -np.linspace(41, 60, 191))
)
# expected soundness with 450 bits in each lowest node of a Merkle tree
L = l / 450
lam = 2 * sqrt(L)
print('expected soundness, 450 bits to a node %.2f' % (2 * log2((1 + lam) * t / ((1 - hbound(L, lam)) * tgt - e))))
