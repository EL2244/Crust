"""A sampler: a nonce coefficient from one table draw and fair bits, beside a discrete Gaussian.

Run: python3 stateless_local_sampler.py   (about three minutes)
It prints kappa and the counts n_l for each parameter row.
The masses of the table are exact integers. The masses of a coefficient are summed in 64-bit mantissas.
"""
from math import log2, factorial, cos, pi, sqrt, ceil
import numpy as np
from mpmath import mp, mpf, exp as mexp, cos as mcos, pi as mpi
mp.prec = 260
BITS, CELLS, ORDER = 96, 128, 4096
OMEGAS, L = (56, 60, 65, 66, 70, 71, 88, 91, 92, 107, 117, 120, 124, 142, 171, 204, 236), np.longdouble

def copies(kappa, sx, target=-52.0):
    """Copies n_l of each digit l < kappa, from the top: the least that bring each ripple under 2^target. n_0 is even."""
    n = [0] * kappa
    for _ in range(3):
        for j in range(kappa):
            l = kappa - 1 - j
            below = sum(n[i] * log2(abs(cos(pi / 2**(l - i + 1)))) for i in range(l))
            k = 1
            while -k * log2(2**(j + 2) * sx) + log2(factorial(k)) / 2 + below > target: k += 1
            n[l] = k
    n[0] += n[0] % 2
    return n

def table(var, kappa, n, bits=BITS, points=512, plain=False):
    """Masses of the magnitude m < 128 in units of 2^-bits (a sign bit follows), rounded down, the rest at 0."""
    K = 2**kappa
    s = [2 * mpi * (i + mpf(1) / 2) / points - mpi for i in range(points)]
    low = lambda t: np.prod([mcos(2**l * t / (2 * K))**c for l, c in enumerate(n)])
    vlow = sum(c * 4**l for l, c in enumerate(n)) / mpf(4)
    w = [mexp(-(var - vlow) * t * t / (2 * K * K)) if plain else mexp(-var * t * t / (2 * K * K)) / low(t) for t in s]
    p = [sum(wi * mcos(a * t) for wi, t in zip(w, s)) / points for a in range(CELLS)]
    m = [int(2 * x * 2**bits) for x in p]
    m[0] = 2**bits - sum(m[1:])
    assert min(m) >= 0
    return m

def low_counts(n):
    c = np.array([1], dtype=object)
    for l, k in enumerate(n):
        for _ in range(k):
            d = np.zeros(len(c) + 2**l, dtype=object); d[:len(c)] += c; d[2**l:] += c; c = d
    return c

def divergence(var, kappa, n, m, bits=BITS, order=ORDER):
    """(log2 chi^2, log2 of the Renyi divergence of this order) against D_Z of this variance."""
    K = 2**kappa
    c = low_counts(n); total = 2**sum(n); off = (len(c) - 1) // 2
    hi = lambda x, sh: L(int(x) >> max(0, int(x).bit_length() - 64)) * L(2)**(max(0, int(x).bit_length() - 64) - sh)
    rows = -(-len(c) // K)
    low = np.zeros(rows * K, dtype=L); low[:len(c)] = [hi(x, sum(n)) for x in c]
    low = low.reshape(rows, K)
    top = np.array([hi(m[abs(a)], bits + (a != 0)) for a in range(-CELLS + 1, CELLS)], dtype=L)
    p = np.zeros((len(top) + rows - 1, K), dtype=L)
    for j in range(rows): p[j:j + len(top)] += top[:, None] * low[j][None, :]
    y = (np.arange(p.size) - (CELLS - 1) * K - off).astype(L)
    v = L(str(var)) if not isinstance(var, int) else L(var)
    q = np.exp(-y * y / (2 * v)) / np.sqrt(2 * L(str(mpi)) * v)
    d = p.ravel() / q - 1
    x = order * np.log1p(np.maximum(d, L(-1) + L(2)**-60))
    small = np.abs(d) * order < 1e-3
    psi = np.where(small, order * (order - 1) / 2 * d * d * (1 + (order - 2) * d / 3), np.expm1(x) - order * d)
    edge = float(min(-y[0], y[-1])) / sqrt(float(v))
    missing = 2 * np.exp(L(-edge * edge / 2)) / (edge * sqrt(2 * pi))
    return float(np.log2((q * d * d).sum() + missing)), float(np.log2(((q * psi).sum() + order * missing) / (order - 1)))

def shape(sigma):
    kappa = ceil(log2(sigma / 10.9))
    return kappa, copies(kappa, sigma / 2**kappa)

if __name__ == "__main__":
    print("omega | part | kappa | deviation of the table | copies n_l | bits read | bits in the form | log2 chi^2 | log2 divergence of order 4096")
    worst = -999
    for omega in OMEGAS:
        V = mpf(2)**32 / (omega * mp.log(2))
        for part, var in (("y'", V), ("y", 32 * V)):
            kappa, cp = shape(sqrt(var))
            chi, div = divergence(var, kappa, cp, table(var, kappa, cp))
            worst = max(worst, div)
            print(f"{omega} | {part} | {kappa} | {sqrt(var) / 2**kappa:.2f} | {cp} | {97 + sum(cp)} | {8 + sum(cp)} | {chi:.1f} | {div:.1f}", flush=True)
    assert worst < -90
    V = mpf(2)**32 / (124 * mp.log(2))
    kappa, cp = shape(sqrt(V))
    half = [max(1, c // 2) for c in cp]
    half[0] += half[0] % 2
    plain, thin = divergence(V, kappa, cp, table(V, kappa, cp, plain=True))[1], divergence(V, kappa, half, table(V, kappa, half))[1]
    assert min(plain, thin) > -40
    print(f"controls seen: a plain Gaussian table gives 2^{plain:.0f}, and half the fair bits 2^{thin:.0f}")
