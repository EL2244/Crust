"""Certificates for accept tables: upper bounds on the terms of the masked-sum theorem (proofs/rime-wider-tables.md).

Signed quantities are intervals of integers over 2^768, rounded outward. The envelopes on the grid are doubles. They use
+, -, *, / and sqrt alone, and each is raised by the error bound that section 4 of that file proves. No library function
of floating point enters a bound: log1p and expm1 only choose the shells, and any choice of shells is valid.
"""
from fractions import Fraction as Fr
from functools import cache
from math import comb, factorial, inf, isqrt, nextafter

import numpy as np

P = 768
ONE = 1 << P
G, N = 400, 4800                 # grid points in a unit, and cells of the grid from 0 to 12
Y = [Fr(n, 50) for n in range(150, 1001)]   # the places at which a shell may end, from 3 to 20
E_PHI, E_F = 2.0**-41, 2.0**-35  # errors of fast_cdf and of a smoothed value


class I:
    """The real interval [lo, hi] / 2^P."""

    def __init__(self, x, hi=None):
        if hi is None:
            x = Fr(x)
            x, hi = (x.numerator << P) // x.denominator, -((-x.numerator << P) // x.denominator)
        assert x <= hi
        self.lo, self.hi = x, hi

    def __add__(self, o):
        o = iv(o)
        return I(self.lo + o.lo, self.hi + o.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + -iv(o)

    def __rsub__(self, o):
        return iv(o) + -self

    def __mul__(self, o):
        if not isinstance(o, I):
            n, d = o.numerator, o.denominator
            a, b = sorted((self.lo * n, self.hi * n))
            return I(a // d, -(-b // d))
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return I(min(c) >> P, -(-max(c) >> P))

    def __truediv__(self, o):
        if not isinstance(o, I):
            return self * (1 / Fr(o))
        assert o.lo > 0
        return self * I((ONE << P) // o.hi, -(-(ONE << P) // o.lo))

    def __rtruediv__(self, o):
        return iv(o) / self

    def __pow__(self, n):
        out, x = I(1), self
        while n:
            out, x, n = out * x if n & 1 else out, x * x, n >> 1
        return out

    __radd__, __rmul__ = __add__, __mul__

    def sqrt(self):
        assert self.hi >= 0
        return I(isqrt(max(self.lo, 0) << P), isqrt(self.hi << P) + 1)

    def top(self):
        """The upper end, as an interval of one point."""
        return I(self.hi, self.hi)

    def size(self):
        """The least and the largest absolute value."""
        return I(max(self.lo, -self.hi, 0), max(-self.lo, self.hi))

    def up(self):
        """A double at or above the upper end. Division of integers in Python rounds to nearest."""
        return nextafter(self.hi / ONE, inf)

    def near(self):
        """A double within 2^-53 (relative) and 2^-300 (absolute) of each point."""
        assert self.hi - self.lo < 1 << (P - 300)
        return self.lo / ONE


def iv(x):
    return x if isinstance(x, I) else I(x)


def series(first, top, den):
    """first (1 + r(1) + r(1) r(2) + ...) for first >= 0 and r(n) = top / den(n) >= 0, which falls to 0."""
    lo, hi, t, n = 0, 0, I(first), 1
    a, b = t.lo, t.hi
    while True:
        lo, hi, d = lo + a, hi + b, den(n)
        if 2 * top <= d and b <= 1:
            return I(lo, hi + b)         # the further terms sum to at most the last one
        a, b, n = a * top // d, -(-b * top // d), n + 1


def exp(x):
    if isinstance(x, I):
        return I(exp(Fr(x.lo, ONE)).lo, exp(Fr(x.hi, ONE)).hi)
    if x < 0:
        return 1 / exp(-x)
    k = (8 * x).__ceil__().bit_length()
    out = series(1, x.numerator, lambda n: x.denominator * n << k)
    for _ in range(k):
        out = out * out
    return out


def atan_inv(n):
    """atan(1 / n), whose series alternates with falling terms."""
    s, k = I(0), 0
    while n ** (2 * k + 1) < ONE:
        s, k = s + Fr((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)), k + 1
    return s + I(-1, 1)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
ROOT = (2 * PI).sqrt()


def pdf(x):
    return exp(-x * x / 2) / ROOT


@cache
def cdf(x):
    """Phi(x) = 1/2 + phi(x) (x + x^3 / 3 + x^5 / 15 + ...) for a fraction x."""
    if x < 0:
        return 1 - cdf(-x)
    if x >= 22:
        return I(ONE - (ONE >> 340), ONE)    # 1 - Phi(x) <= phi(x) / x
    return Fr(1, 2) + pdf(x) * series(x, x.numerator**2, lambda n: x.denominator**2 * (2 * n + 1))


def log2_up(x):
    """The least multiple of 0.01 at or above log2 of the upper end."""
    cut = max(x.hi.bit_length() - 64, 0)
    return (100 * (cut - P) + ((((x.hi - 1) >> cut) + 1) ** 100 - 1).bit_length()) / 100


@cache
def nodes():
    """Taylor coefficients of Phi at the points n / 64 from -13 to 13."""
    rows = []
    for n in range(-832, 833):
        a = Fr(n, 64)
        f = pdf(a)
        rows.append([cdf(a).near(), f.near(), (f * (-a / 2)).near(), (f * ((a * a - 1) / 6)).near(), (f * ((3 * a - a**3) / 24)).near()])
    return np.array(rows)


def fast_cdf(top, den, var):
    """Phi(top / (den sqrt(var))) within E_PHI, for an array of integers top, an integer den and a fraction var."""
    assert np.abs(top).max() < 2**53 and den < 2**53
    z = np.clip(top / float(den) / np.sqrt(var.numerator / var.denominator), -13.0, 13.0)
    n = np.rint(64 * z)
    t, c = z - n / 64, nodes()[n.astype(int) + 832].T
    return (((c[4] * t + c[3]) * t + c[2]) * t + c[1]) * t + c[0]


@cache
def beyond(c):
    """Upper bounds on the chance that sqrt(c) |zeta| reaches i / G, for i = 0 .. N."""
    return 2 * (fast_cdf(-np.arange(N + 1), G, c) + 2 * E_PHI)


def mean(v, c, at):
    """For a nondecreasing step function v on the cells 0 .. N, the last without end, and each k in at: the mean of
    v(k / G + sqrt(c) |zeta|), by summation by parts, up to the relative error that the caller covers."""
    step, tail = np.diff(v), beyond(c)
    return np.array([v[k] + step[k:] @ tail[1:N + 1 - k] for k in at])


def fold(v):
    """From bounds on the cells -N .. N - 1 to a nondecreasing bound in |x|."""
    return np.maximum.accumulate(np.maximum(v[N:], v[N - 1::-1]))


def psi(alpha, x):
    """An upper bound on (1 + x)^alpha - 1 - alpha x for x >= -1, by (1 + x)^t <= 1 + t x for t in [0, 1]."""
    n = alpha.__floor__()
    return ((1 + x) ** n * (1 + (alpha - n) * x) - 1 - alpha * x).top()


class Table:
    """W = entries / 2^bits on the cells of width 1 / cells from -10 to 10 and on the two tails, at the bound B.
    The norms sum the first Hermite coefficients, as many as terms says, and bound the others."""

    def __init__(self, B, cells, entries, bits=64, eta=Fr(1, 2**57), eps=Fr(1, 2**110), terms=120):
        B, m, w = Fr(B), cells, list(entries)
        assert len(w) == 20 * m + 2 and G % m == 0 and m <= 100 and all(0 <= x <= 2**bits for x in w) and w[-1] == 0
        assert 0 < B <= Fr(1, 10) and eta <= Fr(1, 2**40)
        self.B, self.m, self.eps, self.e1 = B, m, eps, I((1 + eps) / (1 - eps))
        edge = [Fr(k, m) - 10 for k in range(20 * m + 1)]
        step = [b - a for a, b in zip(w, w[1:])]
        jump = [Fr(x, 2**bits) for x in step]
        f = [pdf(e) for e in edge]
        self.p = p = -sum(cdf(e) * j for e, j in zip(edge, jump))
        self.d2 = (exp(B * B) * -sum(cdf(e - B) * Fr(b * b - a * a, 4**bits) for e, a, b in zip(edge, w, w[1:])) / p**2 - 1).size()
        # K[j + 1] = B K[j] + the sum over edges of jump phi(edge) He_j(edge + B), and the coefficient of order j is K[j] / (p sqrt(j!)).
        D = m * B.denominator
        x = [int((e + B) * D) for e in edge]
        old, he, K = [0] * len(x), [1] * len(x), [p]
        for j in range(terms):
            c = [s * h for s, h in zip(step, he)]
            s = I(sum(a * (g.lo if a > 0 else g.hi) for a, g in zip(c, f)), sum(a * (g.hi if a > 0 else g.lo) for a, g in zip(c, f)))
            K.append(K[-1] * B + s / (2**bits * D**j))
            old, he = he, [a * h - j * D * D * o for a, h, o in zip(x, he, old)]
        self.sq = [(k.size() / p) ** 2 / factorial(j) for j, k in enumerate(K)]
        rest = self.d2 - sum(self.sq[1:])
        assert rest.hi >= 0
        self.rest = rest.top()
        # The windows of length 2 eta around the edges, on which W+ and W- differ. On them phi grows by under exp(11 eta).
        wide = 2 * eta * exp(11 * eta)
        self.D0 = (wide * sum(g * abs(j) for g, j in zip(f, jump)) / p).top()
        self.dm = (wide * sum(g * abs(j) * exp((abs(e + B) + eta) ** 2 / 4) for g, j, e in zip(f, jump, edge)) / p).top()
        self.dh = ((wide * exp(B * B) * sum(pdf(e - B) * j * j for e, j in zip(edge, jump))).sqrt() / p).top()
        self.vary = sum(abs(j) for j in jump)
        self.window = (2 * eta * self.vary * exp(11 * B) / p / ROOT).top()
        # exp(B i / G) on the grid, and bounds on R+ and R- over each of its cells.
        q, E = exp(B / G), [exp(-B * N / G)]
        for _ in range(2 * N):
            E.append(E[-1] * q)
        c = exp(-B * B / 2) / p
        over, away = [], []
        for i in range(-N, N):
            a, b = (min(max(((t + 10) * m).__floor__() + 1, 0), 20 * m + 1) for t in (Fr(i, G) - B - eta, Fr(i + 1, G) - B + eta))
            hi, lo = E[N + i + 1] * c * Fr(max(w[a:b + 1]), 2**bits) - 1, 1 - E[N + i] * c * Fr(min(w[a:b + 1]), 2**bits)
            over.append(max(hi.up(), E_F))
            away.append(max(hi.up(), lo.up(), E_F))
        self.over, self.memo = np.append(fold(np.array(over)), max(over)), {1: np.append(np.minimum(fold(np.array(away)), 1.0), 1.0)}
        self.E, self.w0, self.jump = np.array([e.near() for e in E]), w[0] / 2**bits, [s / 2**bits for s in step]
        assert self.over[-1] <= 1 and (E[-1] / p * (1 + self.vary)).hi <= 32 * ONE

    def smoothed(self, c):
        """E delta(i / G + sqrt(1 - c) zeta) for i = -N .. N, within E_F."""
        B, g = self.B, G // self.m
        den = G * B.denominator * c.denominator
        at = np.arange(-N - 10 * G, N + 10 * G + 1)
        cd = fast_cdf(at * (den // G) - G * B.numerator * c.numerator, den, 1 - c)
        s = np.full(2 * N + 1, self.w0)
        for k, j in enumerate(self.jump):
            s = s + j * cd[20 * G - k * g:20 * G - k * g + 2 * N + 1]
        return self.E * (exp(-B * B * c / 2) / self.p).near() * s - 1

    def envelope(self, c):
        """Dbar for r / h = c on the cells 0 .. N."""
        if c not in self.memo:
            f = np.abs(self.smoothed(c))
            slack = (I(E_F) + Fr(1, 8 * G * G) / (1 - c) + self.window / (1 - c)).up()
            v = (np.maximum(f[:-1], f[1:]) + slack) * (1 + 2.0**-50)
            self.memo[c] = np.append(np.minimum(fold(v), 1.0), 1.0)
        return self.memo[c]

    def norms(self, h, gamma=1):
        """Upper bounds on L, L_D, l_1 and L'. With gamma < 1 they take the sharper damping gamma r / h."""
        L = LD = I(0)
        for r in range(1, h + 1):
            c = Fr(r, h) * gamma
            if c == 1:
                n, d = self.d2.sqrt().top(), self.dh
            else:
                n, power = I(0), I(c)
                for s in self.sq[1:] + [self.rest]:
                    n, power = n + s * power, power * c
                n = n.sqrt().top()
                d = min(self.dm / (1 - c * c), self.dh, key=lambda v: v.hi).top()
            L, LD = L + comb(h, r) * n**r, LD + 2 * comb(h, r) * ((n + d) ** r - n**r)
        l1 = ((self.e1 / (1 - self.D0)) ** h).top()
        return L.top(), LD.top(), l1, ((self.e1 * L * L + Fr(61, 10) * self.eps).sqrt() + self.e1.sqrt() * (LD + 2 * (l1 - 1))).top()

    def pointwise(self, h):
        """Upper bounds on T_1 and T_2 at the places Y."""
        at = [min(isqrt(((y * G) ** 2 / h).__ceil__() - 1) + 1, N) for y in Y]     # the least k with k / G >= y / sqrt(h)
        T1 = np.zeros(len(Y))
        for r in range(1, h + 1):
            u = v = self.envelope(Fr(r, h))
            for _ in range(r - 1):
                v = v * u
            T1 = T1 + comb(h, r) * mean(np.maximum.accumulate(np.minimum(v * (1 + 2.0**-47), 1.0)), Fr(r, h), at)
        z = e = self.over
        for _ in range(h - 1):
            z = z + e + z * e
        z = np.maximum.accumulate(z * (1 + 2.0**-45))
        return T1 * (1 + 2.0**-38), mean(z, Fr(1), at) * (1 + 2.0**-38), float(z[-1])

    def xi(self, h, orders, gamma=1):
        """Upper bounds on Xi(h) at each order, with L + L_D / 2."""
        assert 2 <= h <= 25 and 0 < gamma <= 1 and 5 * self.D0.hi <= 2 * ONE
        L, LD, l1, Lp = self.norms(h, gamma)
        assert (L + LD / 2).hi <= ONE
        T1, T2, most = self.pointwise(h)
        plus = lambda i: l1 * (1 + Fr(min(T1[i], T2[i]))) - 1
        minus = lambda i: min(I(1), (l1 - 1 + Fr(T1[i])).top(), key=lambda v: v.hi)
        up, down, tail = np.minimum(T1, T2) + 1e-15, np.minimum(T1 + 1e-15, 1 - 1e-12), np.array([cdf(-y).up() for y in Y])
        out = []
        for alpha in orders:
            a = float(alpha)
            last = cdf(-Y[-1]) * (psi(alpha, l1 * (1 + Fr(most)) - 1) + alpha) / (1 - exp(-Y[-1]))
            g = np.maximum(np.expm1(a * np.log1p(up)) - a * up, np.expm1(a * np.log1p(-down)) + a * down) + 1e-12
            cost, nxt = np.full(len(Y), last.up()), np.zeros(len(Y), int)
            for i in range(len(Y) - 2, -1, -1):
                c = tail[i] * g[i + 1:] + cost[i + 1:]
                nxt[i] = i + 1 + c.argmin()
                cost[i] = c.min()
            i = int((a * a / 2 * np.exp(a * up) * Lp.up() ** 2 + 4 * h * cost).argmin())
            total, shells = alpha * alpha / 2 * exp(alpha * plus(i).top()) * Lp * Lp, last
            while i < len(Y) - 1:
                j = int(nxt[i])
                shells, i = shells + cdf(-Y[i]).top() * max(psi(alpha, plus(j).top()), psi(alpha, -minus(j)), key=lambda v: v.hi), j
            out.append(total + 4 * h * self.e1 * shells)
        return out, L + LD / 2

    def flag(self, alpha):
        """An upper bound on f_F, the cost of one accept bit."""
        y, odds = self.D0 + 3 * self.eps, (self.p / (1 - self.p)).top()
        return alpha * alpha * exp(alpha * y * max(odds, I(1), key=lambda v: v.hi)) * y * y * odds / 2
