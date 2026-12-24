# Evaluates the bounds of Section H: the masking theorem (Theorem 5, through Lemmas 4 to 8),
# the advantage per attempt (Theorem 4), and the side terms of the forgery bound.
# The cosine table and the recursion of Lemma 8 use double precision, with a margin on the table.
# The other sums use 53-bit floats with an unbounded exponent. Bounds are printed as log2.
# Usage: python3 bounds.py > bounds.out (needs numpy and mpmath).
from functools import lru_cache
from math import ceil, comb, e, exp, floor, log, log2, pi, sqrt, lgamma
import numpy as np
from mpmath import mpf, log as mlog, exp as mexp, sqrt as msqrt

cache = lru_cache(None)
n, q, MARGIN = 256, 8380417, 1e-9
Q, TWO = mpf(q), mpf(2)
gamma1, gamma2, g = 2**19, (q - 1) // 32, 2**18
lg = lambda x: float(mlog(x, 2))
C = cache(lambda d: mpf(comb(n, d)))
mu2 = lambda d: q ** (-2 * d / n)

# Lemma 4. One row per coset of the 2n-th roots of unity; 10 generates the units modulo q.
cosets = (q - 1) // (2 * n)
reps = np.array([pow(10, i, q) for i in range(cosets)], dtype=np.int64)
roots = np.array([pow(10, cosets * i, q) for i in range(n)], dtype=np.int64)
assert pow(10, cosets * n, q) == q - 1 and len({pow(int(a), 2 * n, q) for a in reps}) == cosets
table = np.cos(2 * pi / q * (np.outer(reps, roots) % q))
table = np.cumsum(-np.sort(-table, axis=1), axis=1)  # column m - 1: the sum of the m largest cosines
moment = {p: (1 + MARGIN) * (n**p + 2 * n * float(np.sum(table[:, -1] ** p))) / q for p in range(2, 13, 2)}
column = cache(lambda m: np.sort(table[:, m - 1]) + MARGIN)
M = lambda m: float(column(m)[-1])


@cache
def cnt(d, m, theta):
    """Lemma 4, as a fraction of q^d."""
    bounds = [1.0] + [v / theta**p for p, v in moment.items()]
    if d == 1:
        bounds.append(2 * n * int(cosets - np.searchsorted(column(m), theta)) / q)
    if theta**2 > m * M(m):
        bounds.append(floor((m - M(m)) / (theta**2 / m - M(m)) + MARGIN) / q)
    return min(bounds)


@cache
def cs(d, w):
    """Lemma 5(a), with the best initial segment of the thresholds."""
    last = mexp(-w * pi**2 * mu2(d) / 2)
    best, total, k = last, 0, 1
    for theta in (64, 128, 160, 200):
        total += k * mexp(w * n / 2 * log((1 + theta / n) / 2))
        k = cnt(min(d, 2), n, theta)  # the fraction is the same for all d >= 2
        best = min(best, total + k * last)
    return Q**d * best


dl = lambda d: mexp(-2 * pi**2 * mu2(d))
kappa = cache(lambda d: max(cs(x, 1) / Q**x * dl(x) ** 0.75 for x in range(1, d + 1)))
Mo = cache(lambda z: 1 + sum(comb(z, x) * Q**x * kappa(x) for x in range(1, z + 1)))
log_blur = cache(lambda d, w: lg(1 + cs(d, w)))
entropy = lambda u: log2(2 * pi * e * (u + 1 / 12)) / 2
BALL = 2 * exp((lgamma(n / 2 + 1) - n / 2 * log(pi)) / n)


@cache
def xi(d, N, G, tau, a=0, b=0):
    """Lemma 6 for a body of type (a, b). Here and below, tau = 0 stands for nu = 0."""
    if d == 0:
        return mpf(1)
    nu, logs = int(tau > 0), []
    w0 = 2 * d * log(q) / (pi**2 * mu2(d))
    for w in range(1, ceil(2 * w0)) if d <= 4 else {ceil(w0 * f) for f in (0.8, 0.9, 0.95, 1, 1.05)}:
        logs.append(
            n * log2((1 + w / N) * (1 + tau * w / G)) + log_blur(d, w) + a * entropy(w / 4) + b * entropy(tau * w / 4)
        )
    if a == b == 0:
        for th in (0.1, 0.2, 0.3, 0.5, 1) if nu else (1,):
            for f in (0.002, 0.01, 0.05, 0.2, 0.5, 0.9):
                p = BALL * sqrt(1 + nu * th) * q ** (d / n) * sqrt(log(2 * n * (1 + nu) / f) / 6)
                logs.append(n * log2((1 + 2 * p / N) * (1 + 2 * p * sqrt(tau / th) / G)) - log2(1 - f))
    return TWO ** min(logs)


LAYERS = [(0.2,), (0.5,), (0.16, 0.5), (0.25, 0.7), (0.25, 0.5, 0.8), (0.5, 0.75, 0.9)]


@cache
def lam(d, N, G, tau):
    """Lemma 8, with the best of the choices in LAYERS at each step, to depth 7."""

    @cache
    def F(a, b, m):
        stop = lambda k: sqrt(k * float(xi(d, N, G, tau, a, b)))
        best, mJ = stop(m), n - a - tau * b
        if m == 0 or a + b == 7 or mJ <= 0:
            return best
        step = lambda k: 2 / N * F(a + 1, b, k) + (2 * tau / G * F(a, b + 1, k) if tau else 0)
        for ys in LAYERS:
            total, k = 0, m
            for y in ys:
                total += step(k) / (1 - y)
                k = min(m, q**d * cnt(d, mJ, y * mJ))
            last = min(stop(k), 7 * n * step(k) / (80 * mu2(d))) if a == b == 0 else stop(k)
            best = min(best, total + last)
        return best

    return mpf(F(0, 0, float(q**d))) if d else mpf(0)


@cache
def Mx(N):
    """Lemma 7, as a list indexed by d."""
    out, best = [], mpf(1)
    for d in range(n):
        best = min(best, xi(d, N, 1, 0) / Q**d)
        out.append(min(best, mpf(1 / N + sqrt(n * mu2(d))) ** n))
    return out


class Theorem5:
    def __init__(s, k, l, T, N1, N2, tau=0, G1=1, G2=1, pX=1, LA=1):
        s.k, s.l, s.T, s.N1, s.N2, s.nu, s.pX, s.LA = k, l, T, N1, N2, int(tau > 0), pX, LA
        s.K, s.L = (N1, G1, tau), (N2, G2, tau)
        s.phat = (T * N2 / Q) ** (k * n) * pX

    @cache
    def low(s, d1):
        k, l, total = s.k, s.l, mpf(0)
        for d in range(1, d1 + 1):
            lL = lam(d, *s.L)
            inner = sum(comb(k, j) * lL**j for j in range(1, k + 1)) + s.nu * sum(
                comb(d, x) * comb(k, j) * lL**j * (1 + lam(d - x, *s.L)) ** (k - j) * Q**x * kappa(x) * dl(x) ** (j - 1)
                for x in range(1, d + 1)
                for j in range(1, k + 1)
            )
            total += C(d) * Q ** (-l * d) * (1 + lam(d, *s.K)) ** l * inner
        return total

    @cache
    def cut(s, d1, d0):
        return sum(
            C(z)
            * xi(z, *s.K) ** s.l
            * Q ** (-(s.l - s.nu) * z)
            * (1 / s.phat + 1 + sum(C(d) * (xi(d, *s.L) * Mo(min(z, d))) ** (s.k / 2) for d in range(1, d1 + 1)))
            for z in range(d0 + 1, max(d1, d0 + 1) + 1)
        )

    @cache
    def pair(s, b, z):
        k, l, nu = s.k, s.l, s.nu
        return C(z) * msqrt(
            xi(b + z, *s.K) ** l * (xi(b + z, *s.L) * Mo(z)) ** k * Q ** (-(l - nu) * z - (l - nu - 1) * b)
        )

    @cache
    def mid(s, d1, d2, d0):
        return (
            sum(C(b) * sum(s.pair(b, z) for z in range(d0 + 1) if d1 < b + z <= d2) ** 2 for b in range(d2 + 1))
            / s.pX**s.nu
        )

    @cache
    def top(s, d2):
        k, l, N1, N3 = s.k, s.l, s.N1, 2 * s.N2 - 1
        pi2 = C(d2 + 1) * Q ** ((s.nu + 1) * (d2 + 1)) * Mx(N1)[d2 + 1] ** l
        Xi = xi(d2, *s.L) ** k * sum(C(d) * 2**d for d in range(d2 + 1))
        dmax = max(d for d in range(n) if q ** (2 * d) <= (n * (N1 - 1) ** 2) ** n)
        collide = sum(
            min(pi2, C(d) * Mx(N1)[d] ** l) * (Mx(N3)[d] * mpf(N3) ** n * Q ** (d - n)) ** k for d in range(dmax + 1)
        )
        return (
            mpf(s.T) ** (k * n)
            * s.LA
            / s.phat**2
            * (mpf(N1) ** (-l * n) + collide + 3 * pi2 * Xi**2 * (s.N2 / Q) ** (k * n))
        )

    def best(s, keys, alpha1, alpha):
        """The least bound for this many keys (the throwaway key included), and its thresholds (d1, d2, d0)."""
        f = keys / alpha
        return min(
            (s.low(d1) / alpha1 + f * s.cut(d1, d0) + msqrt(f * s.mid(d1, d2, d0)) + msqrt(f * s.top(d2)), (d1, d2, d0))
            for d1 in (1, 2, 3, 4)
            for d2 in (20, 26, 32, 40)
            for d0 in (0, 1, 2, 3)
        )


def report(name, k, l, eta, tau, omega, digest, B, cases):
    beta, E0 = tau * eta, 2**12 - eta
    Zmax, zeta = gamma1 - 2 * beta - 1 - tau * B, 2 * gamma2 + 1 + 2**12 * tau
    G1, G2 = 2 * (g - beta) - 1, 2 * (gamma2 - beta) - 1
    pU, pX, pz = (1022 * 2 * E0 / Q) ** (k * n), (16 * G2 / Q) ** (k * n), (mpf(G1) / (2 * g)) ** (l * n)
    wider, hints = (mpf(2 * Zmax + 1) / G1) ** (l * n), mpf(sum(comb(k * n, i) for i in range(omega + 1)))
    chi = (mpf(2 * g) ** -l + ((4 * gamma2 + 1) / Q) ** k) ** n
    print(
        f"== set {name}, B = {B}: Zmax {Zmax}, zeta {zeta}, challenges {lg(comb(n, tau) * TWO**tau):.2f}, chi {lg(chi):.2f}"
    )
    print(
        f"slack {l * n * log2(2 * B) - k * n * log2(1022):.1f}, LA {lg(wider * hints):.1f} (range of z' {lg(wider):.1f}, hints {lg(hints):.1f})"
    )
    print(
        f"pU {lg(pU):.2f}, pX {lg(pX):.2f}, pz {lg(pz):.2f}; mean tries {float(1 / pU):.1f}, mean trials {float(1 / (pz * pX)):.2f}; "
        f"all L trials fail {2**16 // l * lg(1 - pz * pX):.1f}"
    )
    prog = lambda m, x: lg((1.5 + 2 * sqrt(m + 1)) * TWO**512 * x**0.25)
    print(
        f"eps_prog at R0 = Q = 2^256: {prog(2, chi):.1f}; with early exits {prog(n * (k + l), chi):.1f}; "
        f"at 2^256 times the mean of chi {prog(2, chi * TWO**256):.1f}"
    )
    parts = {
        "e1": Theorem5(k, l, 1022, 2 * B, 2 * E0, tau, G1, G2, pX, wider * hints),
        "eU": Theorem5(k, l, 1022, 2 * B, 2 * E0),
        "eX": Theorem5(k, l, 16, G1, G2),
    }
    print(
        "lambda_K(1..3)",
        *(f"{lg(lam(d, *parts['e1'].K)):.1f}" for d in (1, 2, 3)),
        " lambda_L(1..3)",
        *(f"{lg(lam(d, *parts['e1'].L)):.1f}" for d in (1, 2, 3)),
        f" one-slot term of low {lg(parts['e1'].low(1)):.1f}",
    )
    for i, (keys, x) in enumerate(cases):
        # Half of the exceptional fraction 2^-x goes to the low part of e1, and 1/32 to each of the other
        # eleven parts. A further 2^-80 of it goes to chi. For the mean over A (x = 0), every alpha is 1.
        first, rest, tail = (TWO ** -(x + 1), TWO ** -(x + 5), TWO ** -(x + 80)) if x else (mpf(1),) * 3
        r = {p: t.best(TWO**keys, first if p == "e1" else rest, rest) for p, t in parts.items()}
        eH = 7 * TWO**keys * msqrt(TWO**512 * chi / tail) / (pU * pX * pz)
        if i == 0:
            for p, (bound, (d1, d2, d0)) in r.items():
                t = parts[p]
                print(
                    f"  {p}: d1, d2, d0 = {d1}, {d2}, {d0}; low {lg(t.low(d1)):.1f}, cut {lg(t.cut(d1, d0)):.1f}, "
                    f"mid {lg(t.mid(d1, d2, d0)):.1f}, top {lg(t.top(d2)):.1f}; bound {lg(bound):.1f}"
                )
            print(f"  eps_H {lg(eH):.1f}")
        total = 2 * r["e1"][0] + 2 * r["eU"][0] + 3 * r["eX"][0] + eH
        if i == 0:
            # One H and one ch: e1 and eX come from averages over the digests of values below v1 and vX.
            v1, vX = 2 / (pU * pX), 1 / pX
            drift = (2 * v1 + 3 * vX) * msqrt(TWO ** (keys - digest))
            print(
                f"  one H and ch: H has 2^{512 + 4 * k * n} points; values below {lg(v1):.1f}; mean excess {lg(drift):.1f}; "
                f"outside a fraction 2^-64 of pairs {lg(total + TWO**64 * (drift + eH)):.2f}"
            )
        print(
            f"2^{keys} keys, {f'all but 2^-{x} of matrices' if x else 'mean over matrices'}: "
            f"advantage per attempt {lg(total):.2f}, thresholds for e1 {r['e1'][1]}"
        )


print(
    f"{cosets} cosets; M(256) = {M(256):.2f}, M(196) = {M(196):.2f}; Mo(1..4)",
    *(f"{lg(Mo(z)):.1f}" for z in (1, 2, 3, 4)),
)
report(87, 8, 7, 2, 60, 75, 512, 3456, [(64, 20), (30, 0), (30, 20), (30, 40), (30, 64), (30, 90), (128, 20)])
report(65, 6, 5, 4, 49, 55, 384, 4080, [(30, 20), (64, 20)])
