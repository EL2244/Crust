"""Moments of a piece that is shaped along the key part (shared by the reject-gap scripts)."""
import math
import numpy as np
from scipy import optimize, special

N, TAU, EPS = 256, 49, 2.0 ** -64
POLYS, WIDTH, RHO = (5, 6), (124000.0, 24500.0), (6.3, 1.41)
b0 = math.sqrt(TAU * N * sum(POLYS[m] * RHO[m] ** 2 / WIDTH[m] ** 2 for m in (0, 1)))
# At one root pair, h in units of its mean is a sum of 5 + 6 weighted exponentials.
w = np.array([RHO[m] ** 2 / WIDTH[m] ** 2 for m in (0, 1)])
w = w / (POLYS[0] * w[0] + POLYS[1] * w[1])


def distribution_of_h(n=6000, top=12.0):
    """Points and masses on a grid up to 12 times the mean, by convolution."""
    step = top / n
    x = (np.arange(n) + 0.5) * step
    gamma = lambda k, s: np.exp((k - 1) * np.log(x / s) - x / s - special.gammaln(k)) / s
    p = np.convolve(gamma(5, w[0]), gamma(6, w[1]))[:n] * step * step
    return x + step / 2, p / p.sum()


XS, PS = distribution_of_h()
LP = np.log(np.maximum(PS, 1e-300))


def J(x, t, k, b2):
    """ln of the mean over h of one pair's factor of m_k. x = |c|^2 / tau, t is an array over the grid, and b2 = b0^2 T."""
    return special.logsumexp(LP - k * np.log1p(-t) - np.log1p(k * t) + x * (b2 / 128) * XS * k * (k + 1) * (1 - t) / (2 * (1 + k * t)))


def shape(kind, par, k):
    """t over the grid. For the flat form par is k t at the mean of h, and for the capped form it is h_ref over that mean."""
    if kind == "plain":
        return np.zeros_like(XS)
    if kind == "flat":
        return par * XS / k
    d = np.maximum(1, XS / par)
    return (d - 1) / (d + k)


def log_m(moment, k):
    """ln M at which Theorem 12 (2) gives the error EPS, from ln of the mean of m_k."""
    return (moment - math.log(EPS) - 2 - 2 * math.log(k)) / k


def every(kind, par, k, b2):
    """ln of the mean of m_k over keys, at the worst challenge."""
    if kind == "plain":
        a = [(k * k + k) * b2 / 128 / 2 * TAU * w[m] for m in (0, 1)]
        return 1e9 if max(a) >= 1 else -sum(POLYS[m] * 128 / TAU * math.log(1 - a[m]) for m in (0, 1))
    t = shape(kind, par, k)
    at_zero = J(0, t, k, b2)
    return 128 * at_zero + (128 / TAU) * (J(TAU, t, k, b2) - at_zero)


def spectra(n, seed):
    """|c|^2 / tau at the 128 root pairs, for n uniform challenges."""
    rng, twist, out = np.random.default_rng(seed), np.exp(1j * math.pi * np.arange(N) / N), []
    for _ in range(n):
        c = np.zeros(N)
        c[rng.choice(N, TAU, replace=False)] = rng.choice((-1, 1), TAU)
        out.append(np.abs(np.fft.ifft(c * twist) * N)[:128] ** 2 / TAU)
    return np.array(out)


GRID = np.linspace(0, 16, 161)


def mean(kind, par, k, b2, sample):
    """ln of the mean of m_k over keys and the sampled challenges, and its values at each challenge."""
    t = shape(kind, par, k)
    v = np.interp(sample, GRID, np.array([J(x, t, k, b2) for x in GRID])).sum(axis=1)      # chords lie above a convex function
    return special.logsumexp(v) - math.log(len(v)), v


def best(f, kind, b):
    """The least ln M over k and the parameter of the shape."""
    k0 = 8 / b
    if kind == "plain":
        v, k = min((log_m(f(kind, 0, k), k), k) for k in range(int(k0 / 3), int(1.3 * k0), max(1, int(k0 / 60))))
        return v, k, 0
    r = optimize.minimize(lambda z: log_m(f(kind, math.exp(z[1]), math.exp(z[0])), math.exp(z[0])),
                          [math.log(k0), math.log(dict(flat=0.25, capped=0.8)[kind])], method="Nelder-Mead", options=dict(xatol=1e-3, fatol=1e-7))
    k, par = round(math.exp(r.x[0])), math.exp(r.x[1])
    return log_m(f(kind, par, k), k), k, par
