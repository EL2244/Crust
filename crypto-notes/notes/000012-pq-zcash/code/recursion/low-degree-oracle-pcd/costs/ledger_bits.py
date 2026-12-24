# Bits for the ledger's games (Section 5 of the page), beside 2^40 proofs: at error 1, at error 2^-20, and log2 of the
# error after one query. Honest provers count as part of the adversary. Privacy is an estimate, from spend authority
# and the hiding terms hid and h.
from math import sqrt, log2

R = lambda x: None if x is None else round(x, 1)


def solve(f, t, lo=0.0, hi=260.0):
    if f(1.0) > t:
        return None
    for _ in range(80):
        m = (lo + hi) / 2
        if f(2.0**m) > t:
            hi = m
        else:
            lo = m
    return lo


L = lambda x: round(log2(x), 1)
B = lambda f: [R(solve(f, t)) for t in (1, 2.0**-20)] + [L(f(1))]
eps, eta, hp = 2.0**-128, 2.0**-256, 2.0**-127  # hp: chance of the hidden App point that a forgery needs
N = 2.0**40
qP = 2**23.5
Ts = N * qP
u = 2**22.8
us = 2 * u + 1
lam = 149
lb = 521  # lam: rounds plus tree height; lb: degree of the list polynomial
print('bits at error 1, bits at error 2^-20, lg of the error after one query')
print('lg calls of honest provers', L(Ts))
# classical
sup = lambda t: (t + Ts) * eps + (t + Ts) ** 2 * eta
au = lambda t: sup(t) + t * hp
hid = lambda t: 2 * 5 * t * N * eta + 4 * N * (t + Ts) * eta + 4 * N * t * eta
pv = lambda t: 2 * au(t) + 1.5 * t * t * eta + 3 * hid(t)
print('classical supply', B(sup), 'authority', B(au), 'privacy', B(pv), 'all planes as one query: bits minus 7')
# quantum: weight 1 cube points, 2 points off the cube, 256 all planes; kr: extraction error with recorded calls, collisions in App counted
ga = lambda x: 2.1 * x**0.5


def kr(T, kk, off, C, Cp):
    nT = T * kk
    nF = nT * off
    n = nT + C
    z = nT + 1
    x = sqrt(16 * Cp * nF)
    g = (n + 2) * eta
    a = (
        (2 * T * sqrt(kk) + sqrt(T * nF) + sqrt(C)) * sqrt(eps + u * eta)
        + (2 * nT + 2 * x) * sqrt(n) * ga(eta)
        + 4 * sqrt(z * C * n * eta)
        + 2 * us * sqrt(n) * ga(g)
    )
    b = sqrt((4 * n + lb + 2) * eta) * (8 * nT + 4 * x + 6 * sqrt(z * C))
    return a * a + b * b + 2 * z * g


for kk, off, name in ((1, 0, 'on the cube'), (2, 1, 'anywhere'), (256, 1, 'all planes as one query')):
    J = lambda T, e, C: ((2 * T * sqrt(kk) + sqrt(T * T * kk * off)) * sqrt(e) + sqrt(C * e)) ** 2
    s = lambda T: kr(T, kk, off, Ts, Ts / 2)
    a = lambda T: s(T) + J(T, hp, Ts / 2)
    Z = lambda T: (8 * T * sqrt(kk) + (4 * lam + 16) * sqrt(T * kk) + 4 * sqrt(T * T * kk * off)) * sqrt(N * eta)
    h = lambda T: 2 * 2 * (2 * T * sqrt(kk) + T * sqrt(kk * off)) * sqrt(17 * 5 * N * eta) + 2 * Z(T)
    o = lambda T: 2 * a(T) + 3 * h(T)
    print('quantum, %s:' % name, 'supply', B(s), 'authority', B(a), 'privacy', B(o))
