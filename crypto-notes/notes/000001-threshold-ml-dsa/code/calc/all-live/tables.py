"""What the accept tables of code/all-live leak: the bound Xi of proofs/all-live.md, Lemma 3, for each row.

Run: python3 tables.py   (about a minute)

For each row the script prints the pass rate p of one test, the slope, the chi-square distance of one response seen
alone at the bound on the shift, the main term L^2 for h = N - T + 1 hidden parties and log2 Xi(h) at five orders. It
gives the bits that Game 9 loses for 2^64 sessions and an advantage of 2^-116 (work 2^64 against a price of 180 bits),
at the best of these orders, and the bits that Games 3, 6 and 9 lose at an advantage of 2^-128. Then follow the largest
Xi over h + 1 to N parties at that order, the part of Lambda that accept bits add, and the slope at which the clipped
rule has the same loss, with the factor on attempts at the same widths. All is in double precision, with envelopes on
a grid: between grid points an envelope takes the larger neighbour. The controls move one entry of a table, take one
hidden party away, and coarsen the score.
"""
from math import comb, exp, expm1, log, log1p, log2, pi, sqrt

import numpy as np
from scipy.special import log_ndtr, ndtr

from _rows import rows

EPS, ETA, LEVEL, RELEASES = 2.0**-110, 2.0**-44, 116, 2.0**65
ORDERS = [2.0**(k / 4) for k in (26, 28, 29, 30, 32)]
STEP = 0.0125
X = np.arange(0, 44.0001, STEP)
Z = np.arange(0.02, 13.001, 0.02)
ZMASS = 2 * (ndtr(-(Z - 0.02)) - ndtr(-Z))     # |xi| falls in (z - 0.02, z]
Y = np.concatenate([np.arange(2, 16, 0.025), np.arange(16, 60.01, 0.25)])
GRID = np.arange(-13, 13.0001, 0.01)
NORMAL = np.exp(-GRID**2 / 2) / sqrt(2 * pi) * 0.01


class Rule:
    """A rule that is constant on cells. R(u) = psi(u - B) exp(B u - B^2 / 2) / p, and delta = R - 1."""

    def __init__(self, B, cells, psi, eta=ETA):
        self.B, self.psi, self.eta = B, np.array(psi), eta
        self.e = -10 + np.arange(len(psi) - 1) / cells
        self.jump = np.diff(self.psi)
        self.p = float(self.psi[-1] - self.jump @ ndtr(self.e))
        near = np.maximum(np.abs(self.e) - eta, 0)
        self.mass = 2 * eta * np.abs(self.jump) * np.exp(-near**2 / 2) / sqrt(2 * pi) / self.p
        self.D0 = float(self.mass.sum())
        self.window = 2 * eta * float(np.abs(self.jump) @ np.exp(B * (self.e + B + eta))) / self.p
        self.memo = {}

    def smoothed(self, x, s):
        """E delta(x + s xi). A sum over the jumps, in which far edges count as passed or not passed."""
        B, out = self.B, np.empty(len(x))
        total = np.concatenate([[0], np.cumsum(self.jump)])
        for i in range(0, len(x), 256):
            u = x[i:i + 256] - B * (1 - s * s)
            lo, hi = np.searchsorted(self.e, [u.min() - 9.5 * s, u.max() + 9.5 * s])
            mean = self.psi[0] + total[lo] + ndtr((u[:, None] - self.e[None, lo:hi]) / s) @ self.jump[lo:hi]
            out[i:i + 256] = mean * np.exp(B * x[i:i + 256] - B * B * (1 - s * s) / 2) / self.p - 1
        return out

    def raw(self):
        """Nondecreasing bounds on |delta| and R over |u| <= x, edges counted with both cells."""
        B, d, r = self.B, np.zeros(len(X)), np.zeros(len(X))
        for sign in (1, -1):
            for x in (sign * X, sign * np.maximum(X - STEP, 0)):
                for off in (-STEP, 0, STEP):
                    v = self.psi[np.searchsorted(self.e, x - B + off, side="right")] * np.exp(B * x - B * B / 2) / self.p
                    d, r = np.maximum(d, np.abs(v - 1)), np.maximum(r, v)
        return np.maximum.accumulate(d), np.maximum.accumulate(r)

    def rounding(self, c):
        """A bound on the norm of T_rho (R+ - R-) for rho^2 = c < 1."""
        far = np.abs(self.e + self.B) + self.eta
        return float(self.mass @ np.exp(c * far**2 / (2 * (1 + c)))) / (1 - c * c)**.25

    def norm(self, c):
        """The norm of T_rho delta for rho^2 = c < 1."""
        return sqrt(float(self.smoothed(sqrt(c) * GRID, sqrt(1 - c))**2 @ NORMAL))

    def envelope(self, s):
        if s not in self.memo:
            x = X[:1 + int(16 / STEP)]
            v = np.maximum(np.abs(self.smoothed(x, s)), np.abs(self.smoothed(-x, s)))
            v = np.maximum(v, np.append(v[1:], v[-1])) * 1.01 + 1e-13 + self.window / (s * sqrt(2 * pi))
            self.memo[s] = np.concatenate([np.maximum.accumulate(v), np.ones(len(X) - len(x))])
        return self.memo[s]


class Clipped(Rule):
    """The plain rule R(u) = min(1, exp(B (u + slope))) / Z, in closed form."""

    def __init__(self, B, slope):
        self.B, self.slope, self.memo, self.lost = B, slope, {}, 0.0
        self.lost = float(-self.smoothed(np.zeros(1), 1.0)[0])
        self.p = (1 - self.lost) * exp(-slope * B - B * B / 2)
        self.D0 = 2.01 * B * ETA
        self.window = 0.0

    def smoothed(self, x, s):
        z, B = (-self.slope - x) / s, self.B
        cut = ndtr(z) - np.exp(B * (x + self.slope) + B * B * s * s / 2 + log_ndtr(z - B * s))
        return (self.lost - cut) / (1 - self.lost)

    def raw(self):
        d = np.maximum(self.lost, -np.expm1(-self.B * np.maximum(X - self.slope, 0))) / (1 - self.lost) + self.D0
        return np.minimum(d, 1), np.full(len(X), (1 + self.D0) / (1 - self.lost))

    def rounding(self, c):
        return self.D0


def log_psi(a, d):
    """log Psi(1 + d), for d >= -1."""
    with np.errstate(all="ignore"):
        big = a * np.log1p(np.maximum(d, -1 + 1e-300))
        exact = np.where(big > 30, big, np.log(np.maximum(np.expm1(np.minimum(big, 30)) - a * d, 1e-300)))
        return np.where(np.abs(a * d) < 1e-3, np.log(a * a / 2 * 1.001 * np.maximum(d * d, 1e-300)), exact)


def xi(R, h, gamma, orders):
    """log2 Xi(h) at each order, and log2 L^2."""
    N = [0] + [R.norm(gamma * r / h) * 1.003 for r in range(1, h + 1)]
    d = [0] + [R.rounding(gamma * r / h) for r in range(1, h + 1)]
    L = sum(comb(h, r) * N[r]**r for r in range(1, h + 1))
    LD = 2 * sum(comb(h, r) * r * d[r] * (N[r] + d[r])**(r - 1) for r in range(1, h + 1))
    l1 = expm1(h * (2.0001 * EPS - log1p(-R.D0)))
    assert L + LD / 2 <= 1 and R.D0 <= 0.4
    Lp = sqrt(L * L + 6.1 * EPS) + LD + 2 * l1
    dbar, rbar = R.raw()
    assert dbar[-1] <= 1      # the top tail is refused, so R is bounded

    def mean_power(env, rho, r):
        at = np.minimum(np.ceil((Y[:, None] / sqrt(h) + rho * Z[None, :]) / STEP + 1e-9).astype(int), len(X) - 1)
        return env[at]**r @ ZMASS + env[-1]**r * 2 * ndtr(-13.0)
    T1 = sum(comb(h, r) * mean_power(dbar if r == h else R.envelope(sqrt(1 - r / h)), sqrt(r / h), r) for r in range(1, h + 1))
    T2 = mean_power(rbar, 1.0, h) - 1
    Dp = np.maximum.accumulate(np.minimum(T1, T2) * (1 + l1) + l1)
    Dm = np.maximum.accumulate(np.minimum(1, T1 + l1))
    tail, out = log_ndtr(-Y) + log(4 * h), []
    for a in orders:
        g = np.maximum.accumulate(np.maximum(log_psi(a, Dp), log_psi(a, -Dm)))
        cost = np.full(len(Y), np.inf)
        cost[-1] = tail[-1] + a * (l1 + h * log(rbar[-1])) + log(1 + a)    # g is bounded, since R is
        for i in range(len(Y) - 2, -1, -1):
            cost[i] = np.logaddexp(tail[i] + g[i + 1:i + 80], cost[i + 1:i + 80]).min()
        out.append(float(np.logaddexp(log(a * a / 2) + a * Dp + 2 * log(Lp), cost).min()) / log(2))
    return out, 2 * log2(L)


def flags(row, R, a):
    """The part of Lambda that accept bits add."""
    y, M = R.D0 + 3 * EPS, 1 / R.p
    return row["n"] * row["K"] * 2.0**64 * a * a * exp(a * y * max(1, 1 / (M - 1))) * y * y / (2 * (M - 1))


def loss(row, R, x, orders=ORDERS):
    """Bits lost at each order: by the exponent 1 - 1/a, and by Lambda / a."""
    return [LEVEL / a + (RELEASES * 2.0**min(v, 0) + flags(row, R, a)) / a / log(2) for a, v in zip(orders, x)]


for row in rows():
    psi = [v / 2.0**63 for v in row["table"]]
    R, h, gamma = Rule(row["B"], row["cells"], psi), row["h"], row["gamma"]
    x, L2 = xi(R, h, gamma, ORDERS)
    bits = loss(row, R, x)
    k = int(np.argmin(bits))
    # At an advantage of 2^-128, with the caps 1.03 and exp(0.08) and the exponent 1 - 2^-14 of Games 3 and 6.
    whole = min(b + 12 / a for a, b in zip(ORDERS, bits)) + log2(1.03) + 0.08 / log(2) + 128 / 2**14
    more = max(xi(R, g, gamma, [ORDERS[k]])[0][0] for g in range(h + 1, row["n"] + 1))
    lo, hi = 5.5, 8.0
    for _ in range(8):
        mid, wide = (lo + hi) / 2, ORDERS + [362.0, 512.0]
        C = Clipped(row["B"], mid)
        lo, hi = (lo, mid) if min(loss(row, C, xi(C, h, gamma, wide)[0], wide)) <= bits[k] else (mid, hi)
    print("%s %d of %d: p %.5f slope %.3f alone %.1f L^2 %.1f D0 %.1f | Xi %s | loss %.2f at order %.0f, whole %.2f | more parties %.1f | accept bits %.2f | clipped slope %.2f, %.1f times the attempts"
          % (row["kind"], row["t"], row["n"], R.p, (-log(R.p) - R.B**2 / 2) / R.B, 2 * log2(R.norm(gamma)), L2, log2(R.D0),
             " ".join("%.1f" % v for v in x), bits[k], ORDERS[k], whole, more, flags(row, R, ORDERS[k]), hi, (R.p / Clipped(R.B, hi).p)**row["n"]))
    if (row["kind"], row["t"]) == ("narrow", 5):
        moved = list(psi)
        moved[201] += 2.0**-30
        print("  controls at order 128: an entry moved by 2^-30 %.1f; four hidden parties %.1f; score within 2^-30 %.1f"
              % (xi(Rule(R.B, row["cells"], moved), h, gamma, [128.0])[0][0], xi(R, 4, gamma, [128.0])[0][0],
                 xi(Rule(R.B, row["cells"], psi, 2.0**-30), h, gamma, [128.0])[0][0]))
print("orders:", " ".join("%.0f" % a for a in ORDERS))
