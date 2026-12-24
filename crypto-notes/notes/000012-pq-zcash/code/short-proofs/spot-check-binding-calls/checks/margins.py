# Margins in bits of the lower bound for any oblivious checks (Theorem 1), exact stationarity (psi=d+0.531), 30 digits.
from mpmath import *

mp.dps = 30


def lw(m, B):
    # stationary d for omega=w(d); m=B a ln2/(1-w)
    a = lambda d: 2 ** (-d - mpf('0.531'))
    w = lambda d: a(d) * (1 + d * log(2))
    lo, hi = mpf(5), mpf(20)
    for _ in range(80):
        d = (lo + hi) / 2
        if B * a(d) * log(2) / (1 - w(d)) > m:
            lo = d
        else:
            hi = d
    return -log(w(hi), 2)


print('lambda, log M, B, k, R0, R, then (v, margin in bits)')
for lam, Q in ((84, 44), (104, 24), (128, 24)):
    for lm in (16, 17, 19, 21, 23):
        M = 2**lm
        q0 = 0
        if lam == 84:
            while ((M - 174) // (768 - q0 - 1)) * 2 ** (q0 + 1) <= 2**43:
                q0 += 1
        B = 768 - q0
        k = (M - 174) // B
        R = -log(mpf(2) ** (Q - 128) + mpf(2) ** -lam + mpf(2) ** (40 + Q + B * k - M), 2)
        R0 = -log(mpf(2) ** (Q - 128) + mpf(2) ** -lam + mpf(2) ** (40 + Q - 174), 2)
        out = [(v, nstr(R0 - 1 - (v - 1) * lw(1 - mpf(2 * v) / k, B), 5)) for v in range(13, 19)]
        print(lam, lm, B, k, nstr(R0, 7), nstr(R, 7), out)
