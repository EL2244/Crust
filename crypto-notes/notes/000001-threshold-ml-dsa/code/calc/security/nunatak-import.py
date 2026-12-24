"""Values of the terms that count queries in Theorem G of proofs/nunatak-import.md.

The formulas for Theta and luck are those of proofs/nunatak-quantum.md, in base-2 logarithms.

Run: python3 nunatak-import.py
"""
from math import ceil, cosh, log, log2, sinh, sqrt

Q_ML = 8380417
FQ = 11 * log2(Q_ML)
EW, EP = -FQ, log2(30) - FQ              # the arguments of luck in Theorem 3 of the quantum file


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def theta(q, d, n):
    return 2 * add(1 + (q + d) / 2, n / 2)


def chain(q, d, n, eps, nu):
    rho = (add(q, n) - 512) / 2
    a = add(1 + (q + d) / 2 + add(eps / 2, log2(nu * (nu + 1) + 2) / 2 + rho), n + log2(nu + 1) / 2 + rho)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)


def luck(q, d, n, nr, nb):
    sw = add(q, n) + nr + 2 * nb - 512
    eta = add(2 * nr - 256, 3 * nr + 6 * nb - 1026)
    return 2 * add(add(chain(q, d, n, EW, 2), chain(q, d, n, EP, 7), eta, sw) / 2, sw / 2)


def weak(d):
    """c_D of the weak tests: the least 1 + J sinh(s) / sqrt(cosh(s)) with J s = ln sqrt(D)."""
    span = d * log(2) / 2
    return min(1 + j * sinh(span / j) / sqrt(cosh(span / j)) for j in range(1, 200))


def terms(q, d, n=80, nb=64, runs=1, splits=1):
    t, lk = theta(q, d, n) - 256, luck(q, d, n, log2(runs), nb)
    a = add(log2(11 * runs + 2) + t, lk)
    b = add(log2(4 * runs + 49 + splits) + t, lk)
    whole, key = add(log2(4 * runs + 49) + t, lk), add(log2(runs + 1) + t, lk)
    return a, b, 2 * add(whole / 2, (d + key) / 2)


def up(x):
    return ceil(x * 10 - 1e-9) / 10


print("ok  " if up(luck(128, 64, 80, 0, 64)) == -54.0 and up(luck(96, 64, 80, 0, 64)) == -86.0 else "FAIL", "luck as in Table 1 of the quantum file")
print("ok  " if weak(32) <= 11.26 and weak(64) <= 21.52 else "FAIL", "c_D within the values of the lift")
print("log2, rounded up, at n = 2^80, N_b = 2^64, one run and one split")
print("  Q, D | (a) | (b) | log2 (1 + c_D)^2 | (c)")
for q, d in ((96, 64), (128, 40), (128, 64), (128, 96)):
    a, b, c = terms(q, d)
    print(f"  2^{q}, 2^{d} | {up(a)} | {up(b)} | {up(2 * log2(1 + weak(d)))} | {up(c)}")
print("(c) passes 1 at Q = 2^128 from D = 2^%d on" % min(d for d in range(1, 129) if terms(128, d)[2] >= 0))
print("49 * (4096 + 4) =", 49 * 4100, "<= gamma_2 =", (Q_ML - 1) // 32)
print("terms in N_r^2 2^-256: 4.5 + 9 + 9 + 12 + 3 =", 4.5 + 9 + 9 + 12 + 3, "; in N N' 2^-256: 0.5 + 2 + 4 + 0.5 + 4 =", 0.5 + 2 + 4 + 0.5 + 4)
print("log2 q^2816 = %.0f" % (2816 * log2(Q_ML)))
