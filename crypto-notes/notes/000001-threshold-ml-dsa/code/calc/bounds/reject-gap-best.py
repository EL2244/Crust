"""Figures for proofs/lower-bounds/reject-gap.md, section 1: the key-aware piece that is best for the moment bound, beside the flat form of row (f).

Run: python3 reject-gap-best.py   (about two minutes)
For a key part u the least mean of m_k over uniform challenges is (E_y exp(F(y) / (k + 1)))^(k + 1), with y drawn from the target and
F(y) = ln E_c exp(-(k + 1)(<g, c> + c^T H c / 2)). A recursion over the places of c sums the linear term exactly. The same table draws
challenges from the tilted law, and four draws give the factor of the quadratic term. The mean over y is read by three cumulants on
60 draws for each of 2,000 keys, less a sum over places whose mean is known. The mean over keys is that of the flat form, which
_gap_shaped.py integrates, times the ratio of the two moments on the sampled keys. Gaussian model, error 2^-64, honest play.
"""
import itertools
import math

import numpy as np
from numba import njit
from scipy import optimize, special

import _gap_shaped as S

KEYS, PIECES, DRAWS = 2000, 60, 4
NODES, WEIGHTS = np.polynomial.hermite_e.hermegauss(80)
WEIGHTS = WEIGHTS / WEIGHTS.sum()


@njit
def tilted(lg, off, tau, draws, seed):
    """For each row: ln of the sum of exp(-<lg, c>) / 2^tau over challenges, and ln of the mean of exp(-sum_(i<j) c_i c_j off_(j-i)) under these weights."""
    np.random.seed(seed)
    rows, n = lg.shape
    linear, square, e = np.empty(rows), np.empty(rows), np.zeros((n + 1, tau + 1))
    at, sign = np.empty(tau, np.int64), np.empty(tau)
    e[:, 0] = 1
    for r in range(rows):
        ch = np.cosh(lg[r])
        for i in range(n - 1, -1, -1):
            for j in range(1, tau + 1):
                e[i, j] = e[i + 1, j] + ch[i] * e[i + 1, j - 1]
        linear[r], total = math.log(e[0, tau]), 0.0
        for _ in range(draws):
            left, i = tau, 0
            while left:
                if np.random.random() * e[i, left] < ch[i] * e[i + 1, left - 1]:
                    left -= 1
                    at[left], sign[left] = i, -1.0 if 2 * ch[i] * np.random.random() < math.exp(lg[r, i]) else 1.0
                i += 1
            s = 0.0
            for a in range(tau):
                for b in range(a):
                    s += sign[a] * sign[b] * off[at[b] - at[a]]
            total += math.exp(-s)
        square[r] = math.log(total / draws)
    return linear, square


def coefficients(values):
    """The real ring element with these values at the first half of the roots."""
    n = 2 * values.shape[-1]
    return np.real(np.fft.fft(np.concatenate([values, np.conj(values[..., ::-1])], axis=-1), axis=-1) * np.exp(-1j * math.pi * np.arange(n) / n)) / n


def pieces(h, count, rng):
    """g = U^T W y for y drawn from the target. Its covariance is H."""
    return coefficients((rng.normal(size=(count, len(h))) + 1j * rng.normal(size=(count, len(h)))) * np.sqrt(h * len(h)))


def parts(g, h, k, tau, draws, seed):
    """F with the quadratic term at its mean over uniform challenges, and what the tilted law adds."""
    hc = coefficients(h)
    linear, square = tilted((k + 1) * g, (k + 1) * hc, tau, draws, seed)
    return linear - math.log(math.comb(g.shape[1], tau)) - (k + 1) * tau * hc[0] / 2, square


def least_moment(h, k, rng):
    """ln of the least mean of m_k for one key, and the share of the quadratic term in it."""
    g = pieces(h, PIECES, rng)
    plain, square = parts(g, h, k, S.TAU, DRAWS, rng.integers(2**31))
    f, spread = plain + square, (k + 1) * math.sqrt(h.mean())
    at = np.cosh(spread * NODES)      # each coefficient of g is normal, so the mean of a sum over places is a quadrature
    odds = optimize.brentq(lambda x: S.N * (WEIGHTS @ (x * at / (1 + x * at))) - S.TAU, 1e-4, 1)
    known = np.log1p(odds * np.cosh((k + 1) * g)).sum(axis=1) - S.N * (WEIGHTS @ np.log1p(odds * at))
    third = ((f - f.mean())**3).sum() * PIECES / ((PIECES - 1) * (PIECES - 2))
    return (f - known).mean() + f.var(ddof=1) / (2 * (k + 1)) + third / (6 * (k + 1)**2), square.mean()


# The recursion against a list of all challenges, in degree 16 with four terms.
rng = np.random.default_rng(4)
h, k = rng.gamma(2, 0.002, 8), 19
g, hc = pieces(h, 5, rng), coefficients(h)
every = np.array([[dict(zip(at, signs)).get(i, 0) for i in range(16)] for at in itertools.combinations(range(16), 4) for signs in itertools.product((-1, 1), repeat=4)])
form = np.einsum("ci,ij,cj->c", every, hc[abs(np.subtract.outer(range(16), range(16)))], every)
listed = special.logsumexp(-(k + 1) * (g @ every.T + form / 2), axis=1) - math.log(len(every))
plain, square = parts(g, h, k, 4, 200000, 1)
print(f"degree 16, all {len(every):,} challenges: the recursion errs by at most {abs(plain + square - listed).max():.4f} nats; "
      f"control, with the quadratic term at its mean, by {abs(plain - listed).max():.4f}")
assert abs(plain + square - listed).max() < 0.001 < 0.01 < abs(plain - listed).max()

sample = S.spectra(4000, 1)
print(f"{KEYS:,} keys, {PIECES} pieces for each, {len(sample):,} challenges for the flat form")
print("T | flat form: attempts, k | best piece at k: attempts (error), nats under the flat moment (error), of these from the quadratic term | least, and % under the flat form")
for t in (3, 9, 17):
    b2 = S.b0**2 * t
    flat, k0, par = S.best(lambda kind, par, k: S.mean(kind, par, k, b2, sample)[0], "flat", math.sqrt(b2))
    found, cells = [], []
    for k in range(k0, k0 + 3 * round(k0 / 120), round(k0 / 120)):      # the best order lies a little above the flat form's
        rng, rows = np.random.default_rng(t), []
        for _ in range(KEYS):
            x = rng.gamma(5, S.w[0], 128) + rng.gamma(6, S.w[1], 128)
            h, s = x * b2 / S.TAU, par * x / k
            v = (-k * np.log1p(-s) - np.log1p(k * s)).sum() + k * (k + 1) / 2 * (sample @ (S.TAU * h / 128 * (1 - s) / (1 + k * s)))
            rows.append((special.logsumexp(v) - math.log(len(v)), *least_moment(h, k, rng)))
        ours, least, square = np.array(rows).T
        weight = np.exp(ours - ours.max())
        ratio = np.exp(least - ours)
        mean = (weight * ratio).sum() / weight.sum()
        gap, error = -math.log(mean), math.sqrt((weight**2 * (ratio - mean)**2).sum()) / weight.sum() / mean
        assert gap > 10 * error
        found.append(math.exp(t * S.log_m(S.mean("flat", par, k, b2, sample)[0] - gap, k)))
        cells.append(f"{k}: {found[-1]:.5g} ({found[-1] * t * error / k:.2g}), {gap:.4f} ({error:.4f}), {-(weight * square).sum() / weight.sum():.4f}")
    print(f"{t} | {math.exp(t * flat):.5g}, {k0} | " + "; ".join(cells) + f" | {min(found):.5g}, {100 * (1 - min(found) / math.exp(t * flat)):.2f}", flush=True)
