"""Interval bounds for Lemma 12 of the note on learning t0. Upper ends are kept. ZERO is printed by ladder-t0-fourier.py."""
import math, numpy as np
from mpmath import iv
from _t0_params import P, q
iv.prec = 100; I = iv.mpf; up = lambda x: I(x.b); pi = iv.pi
ZERO = {44: 
        {1: -83.9, 2: -83.9, 3: -83.9, 4: -83.9, 5: -83.9, 6: -83.9, 7: -83.9, 8: -90.1, 9: -99.6, 10: -109.0, 11: -118.2, 12: -127.3, 13: -136.3, 14: -145.2, 15: -154.0, 16: -162.7}, 65: 
        {1: -106.9, 2: -106.9, 3: -106.9, 4: -106.9, 5: -106.9, 6: -123.7, 7: -141.8, 8: -159.5, 9: -176.9, 10: -194.1, 11: -211.1, 12: -227.9, 13: -244.5, 14: -261.0, 15: -277.3, 16: -293.5}, 87: 
        {1: -152.9, 2: -152.9, 3: -152.9, 4: -152.9, 5: -152.9, 6: -152.9, 7: -173.4, 8: -194.1, 9: -214.3, 10: -234.2, 11: -253.7, 12: -272.9, 13: -291.8, 14: -310.4, 15: -328.8, 16: -347.0}}
CNT = [1024] + [2046] * 4095 + [1023]          # how many t in [0, q) have |t mod+- 2^13| = 0, 1, ..., 4096
def tail_integrals(tau):                       # J(a) = (2/pi) * integral over u >= pi/8192 of |cos(ua)|^tau / u^2
    x = [None] + [pi * k / 8192 for k in range(1, 4097)]
    c = [I(1)] + [up(abs(iv.cos(x[k])) ** tau) for k in range(1, 4097)]
    # past pi/2: the sum over n != 0 of 1/(d + n pi)^2 is 1/sin^2 d - 1/d^2, which rises on (0, pi/2]
    acc = up(sum(c[k] * (1 / iv.sin(x[k + 1]) ** 2 - 1 / x[k + 1] ** 2) for k in range(4096)) * pi / 8192); J = [None] * 4097
    for k in range(4096, 0, -1):
        if k < 4096: acc = up(acc + c[k] * (1 / x[k] - 1 / x[k + 1]))
        J[k] = up(2 / pi * k * acc)
    J[0] = up(2 / pi * 8192 / pi); return J
def slope(m):                                  # sup over y of P[Poisson(y) >= m] / y; below y = 1 it is under 1/m!
    best, y = I(0), I(1)
    while y.b < 2.2 * m:
        z = y + I(1) / 32; s = I(1)
        for k in range(m - 1, 0, -1): s = 1 + s * z / k
        v = up((1 - iv.exp(-z) * s) / y); best = v if v.b > best.b else best; y = z
    assert (1 / y).b < best.b; return best
def parts(p, J, sig):
    sig, a0 = I(sig), I(1) / 4000; x0 = 4096 * a0; W = I(p.W); p0 = I(p.nmax) / W; r = iv.sqrt(2 / pi)
    assert (a0 - pi / 8192).b < 0 and (p.beta * a0).b < 1
    kap = up((-iv.log(iv.cos(x0)) - x0 ** 2 / 2 - x0 ** 4 / 12) / x0 ** 6); cq = up((-iv.log(1 - p0) - p0) / p0 ** 2)
    C0 = up((sig + 3 * I(p.beta) ** 2 / (2 * sig)) * r / 2 - p.beta + 2 / pi * (1 / a0 ** 2 + sig ** 2 / 2) * iv.exp(-(sig * a0) ** 2 / 2) / (sig ** 2 * a0))
    G = [up((p.tau * r * (I(k) ** 2 / (2 * sig) + I(k) ** 4 / (12 * sig ** 3) + 3 * kap * I(k) ** 6 / sig ** 5) + J[k]) / W + cq * p.tau * I(k) ** 2 / W ** 2) for k in range(4097)]
    return C0, G, cq
def chernoff(G, n, free, bits):                # a level that the sum passes with chance at most 2^-bits
    g = np.array([float(v.b) for v in G]); w = np.array(CNT) / q; top = g.max()
    f = lambda lam: ((n - free) * (lam * top + math.log((w * np.exp(lam * (g - top))).sum())) + bits * math.log(2)) / lam
    lam = I(min((0.05 * 1.08 ** i / top for i in range(90)), key=f))
    M = sum(c * iv.exp(lam * v) for c, v in zip(CNT, G)) / q
    return up(((n - free) * iv.log(M) + I(bits) * iv.log(2)) / lam + free * I(max(v.b for v in G)))
def over(p, free, bits):                       # P[|c t0|_inf >= gamma2], by Maclaurin's inequality on cosh
    v = chernoff([I(k) ** 2 / 2 ** 24 for k in range(4097)], 256, free, bits + 3) / 256
    return min((up(2 * p.n * iv.exp(-I(x) * p.g2 / 4096) * (1 + ((iv.exp(I(x)) + iv.exp(-I(x))) / 2 - 1) * v) ** p.tau) for x in np.arange(0.4, 2.5, 0.05)), key=lambda t: t.b)
