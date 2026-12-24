"""Attempts for one response under a private choice among J challenges, for ideas/test-split/stretching-local-rejection.md.

Run: python3 private_choice.py

A nonce y meets J challenges. Challenge k has the weight W_k = exp(theta_k), where theta_k = -<y, c_k s> - |c_k s|^2 / 2 in
deviations of the nonce, and it is answered with chance W_k / (J M), so a response takes M attempts. Let Z be the sum of the weights.
Where Z > J M the rule cannot be run. If the signer aborts there, responses lose the mean of Z / J on these nonces. If it scales
its chances to W_k / Z, as the plain test clips its chance at 1, they lose only the clipped mass, the mean of (Z - J M)+ / J.
For each rule M is the least value at which the loss is 2^-64, which costs a factor e over 2^64 responses.
Ideal: normal nonces over the reals with no coset, and uniform challenges with no filter. Keys are drawn, so no line is a worst case over keys.
Method: <y, c s> = <u, c> for u = s* y, and given u the weights are independent. Their distribution is read from 2^18 challenges,
the tail of their sum is taken at its saddle point, and u is drawn under tilts on its squared length. M is an estimate and no bound.
"""
from math import exp, log, pi, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import erfcx, log_ndtr, logsumexp
from scipy.stats import chi2

from _table import control, row

TAU, J, LEVEL = 49, 256, -64 * log(2)
TWIST = np.exp(1j * pi * np.arange(256) / 256)
EDGES = np.linspace(-14, 14, 1401)  # cells for theta, in units of the shift


def at_roots(x):
    """The values at 128 roots of X^256 + 1, one of each conjugate pair."""
    return np.fft.ifft(x * TWIST)[..., :128] * 256


def from_roots(v):
    return (np.fft.fft(np.concatenate([v, np.conj(v[..., ::-1])], axis=-1)) / 256 / TWIST).real


def challenges(rng, count):
    """The places of the 49 terms, plus 256 where the sign is -1, and the values at the roots."""
    places, signs = np.argsort(rng.random((count, 256)))[:, :TAU], rng.integers(0, 2, (count, TAU))
    c = np.zeros((count, 256))
    np.put_along_axis(c, places, 1.0 - 2 * signs, axis=1)
    return places + 256 * signs, at_roots(c)


def key(kind, seed, nu):
    """11 polynomials over the widths of Rime's nonce (first part sqrt(32) times as wide), scaled so that |c s|^2 has the mean nu^2.
    A flat key gives each shift the length nu. The others are drawn as a piece of suite 1 (stock) or of suite 5 at 4 of 4 (rebalanced)."""
    rng = np.random.default_rng([1, seed])
    if kind == "flat":
        s = np.zeros((11, 256))
        s[0, 0] = 1
    elif kind == "stock":
        s = rng.integers(-4, 5, (11, 256)) / np.sqrt([32] * 5 + [1] * 6)[:, None]
    else:
        one, two = row("MASKED_65", 4, 4).var
        s = np.rint(rng.normal(size=(11, 256)) * np.sqrt([one] * 5 + [two] * 6)[:, None]) / np.sqrt([32] * 5 + [1] * 6)[:, None]
    return s * nu / sqrt(TAU * (s * s).sum())


def tails(cells, nu):
    """For rows of masses on the cells: a function from M to the logarithms of the chance of Z > J M and of the losses by scaling and by aborting."""
    w, lam = np.exp(nu * (EDGES[1:] + EDGES[:-1]) / 2), np.geomspace(0.004, 1.2, 160) / nu
    seen = cells.sum(axis=0) > 0
    cells, w = cells[:, seen], w[seen]
    lam = lam[lam * w.max() < 600]
    e = np.exp(np.outer(w - 1, lam))
    m0, m1, m2 = cells @ e, cells @ (e * w[:, None]), cells @ (e * w[:, None] ** 2)
    cgf, spread = J * (np.log(m0) + lam), np.sqrt(J * (m2 / m0 - (m1 / m0) ** 2))

    def at(M):
        bound = cgf - lam * J * M
        best = bound.argmin(axis=1)[:, None]
        top, sigma = (np.take_along_axis(x, best, axis=1)[:, 0] for x in (bound, spread))
        x = lam[best[:, 0]] * sigma
        chance, over = erfcx(x / sqrt(2)) / 2, sigma * (1 / sqrt(2 * pi) - x * erfcx(x / sqrt(2)) / 2)
        return top + np.log(chance), top + np.log(over / J), top + np.log(M * chance + over / J)
    return at


def sampled(kind, seed, nu, top=2.6, each=150, pool=512):
    """The tails for draws of u, the logarithms of their weights, and |c s|^2 for 10^5 challenges. The tilts stretch the mean of |u|^2 by 1 to top."""
    rng = np.random.default_rng([2, seed])
    g = (abs(at_roots(key(kind, seed, nu))) ** 2).sum(axis=0)
    bank = challenges(rng, 100000)[1]
    length = abs(bank) ** 2 @ g / 128
    tilts = [brentq(lambda b: (g / (1 - b * g)).sum() / g.sum() - r, -1 / g.max(), (1 - 1e-9) / g.max()) for r in np.arange(1, top, 0.15)]
    cells, size = [], []
    for b in np.repeat(tilts, each):
        u = np.sqrt(128 * g / (1 - b * g)) * (rng.normal(size=128) + 1j * rng.normal(size=128))
        some = rng.integers(0, len(bank), pool)
        x, half = from_roots(u * np.conj(bank[some])), length[some, None] / 2  # <u, X^i c> for each i
        theta = np.concatenate([x - half, -x - half]).ravel() / nu
        cells.append(np.bincount(((theta - EDGES[0]) / (EDGES[1] - EDGES[0])).astype(int).clip(0, 1399), minlength=1400) / theta.size)
        size.append((abs(u) ** 2).sum() / 256)
    mix = [b * np.array(size) + np.log(1 - b * g).sum() for b in tilts]  # each tilted density over the true one
    return tails(np.array(cells), nu), log(len(tilts)) - logsumexp(mix, axis=0), length


def normal_scores(nu, cut, common):
    """The same for a flat key with normal scores given |u|, or with |u| fixed, which makes them independent. Scores above cut shifts are left out."""
    r = np.arange(0.5, 3.3, 0.004) if common else np.ones(1)
    x = ((EDGES[1:] + EDGES[:-1]) / 2 + nu / 2)[None] / np.sqrt(r)[:, None]
    cells = np.exp(-x * x / 2) * (x * np.sqrt(r)[:, None] < cut)
    mass = chi2.logpdf(256 * r, 256)
    return tails(cells / cells.sum(axis=1)[:, None], nu), mass - logsumexp(mass) + log(len(r))


def mean(at, weights, M, which):
    """The logarithm of the mean, and its relative error."""
    x = at(M)[which] + weights
    v = np.exp(x - x.max())
    return x.max() + log(v.mean()), v.std() / v.mean() / sqrt(len(v))


def least(at, weights, which, level=LEVEL):
    return brentq(lambda M: mean(at, weights, M, which)[0] - level, 1.001, 3)


def single(v, which):
    """M for one challenge, in the mean over squared lengths v."""
    def gap(m):
        k = (m - v / 2) / np.sqrt(v)
        a = log_ndtr(-k)
        x = a if which == 2 else a + np.log(-np.expm1(m + log_ndtr(-k - np.sqrt(v)) - a))
        return logsumexp(x) - log(len(v)) - LEVEL
    return exp(brentq(gap, 0.5, 4))


def line(job):
    at, weights, length = sampled(*job, 0.2)
    M = [least(at, weights, which) for which in (1, 2)]
    return [single(length, 1), single(length, 2)] + M + [mean(at, weights, M[0], 1)[1]]


@njit
def sums(u, places, half, picks, turns):
    """Z for each nonce, on challenges from a list, each turned by a signed power of X."""
    out = np.zeros(len(u))
    for n in range(len(u)):
        for k in range(picks.shape[1]):
            x = 0.0
            for p in places[picks[n, k]]:
                x += u[n, (p + turns[n, k]) & 511]
            out[n] += exp(-x - half[picks[n, k]])
    return out


def direct(job):
    """Z / J for nonces drawn whole, 2,816 normal values each."""
    nu, part = job
    rng = np.random.default_rng([3, part])
    s = at_roots(key("stock", 0, nu))
    places, bank = challenges(rng, 50000)
    half, out = abs(bank) ** 2 @ (abs(s) ** 2).sum(axis=0) / 256, []
    for _ in range(25):
        u = from_roots((np.conj(s) * at_roots(rng.normal(size=(2000, 11, 256)))).sum(axis=1))
        out.append(sums(np.concatenate([u, -u], axis=1), places, half, rng.integers(0, len(bank), (2000, J)), rng.integers(0, 512, (2000, J))))
    return np.concatenate(out) / J


def times(c, x):
    """The product in R[X] / (X^256 + 1), by the schoolbook rule."""
    full = np.convolve(c, x)
    return full[:256] - np.append(full[256:], 0)


if __name__ == "__main__":
    rng = np.random.default_rng(4)
    s, y, (places, roots) = key("stock", 0, 0.2), rng.normal(size=(11, 256)), challenges(rng, 1)
    shift, u = np.array([times(from_roots(roots[0]), p) for p in s]), from_roots((np.conj(at_roots(s)) * at_roots(y)).sum(axis=0))
    assert abs((y * shift).sum() - np.concatenate([u, -u])[places[0]].sum()) < 1e-9
    assert abs((shift ** 2).sum() - abs(roots[0]) ** 2 @ (abs(at_roots(s)) ** 2).sum(axis=0) / 128) < 1e-9

    fixed = [single(np.array([0.04]), which) for which in (1, 2)]
    slopes = [(log(x) - 0.02) / 0.2 for x in fixed]
    print(f"one challenge, shift 0.2: M {fixed[0]:.2f} by scaling (slope {slopes[0]:.2f}), {fixed[1]:.2f} by aborting (slope {slopes[1]:.2f})")
    jobs = [("flat", 0)] + [(kind, seed) for kind in ("rebalanced", "stock") for seed in range(6)]
    with Pool() as workers:
        rows = workers.map(line, jobs, 1)
        runs = {nu: np.concatenate(workers.map(direct, [(nu, part) for part in range(4)])) for nu in (0.2, 0.5)}
    print("shifts of root mean square 0.2: key | M for one challenge: scaling, aborting | M for 256: scaling, aborting | relative error of the loss")
    for (kind, seed), r in zip(jobs, rows):
        print(f"{kind} {seed} | {r[0]:.2f}, {r[1]:.2f} | {r[2]:.3f}, {r[3]:.3f} | {r[4]:.2f}")
    for kind in ("rebalanced", "stock"):
        low, high = (f([r for j, r in zip(jobs, rows) if j[0] == kind], axis=0) for f in (np.min, np.max))
        for name, i in (("scaling", 0), ("aborting", 1)):
            print(f"{kind} keys, {name}: {low[i]:.2f} to {high[i]:.2f} attempts with one challenge, {low[i + 2]:.3f} to {high[i + 2]:.3f} with 256")

    model, free = (least(*normal_scores(0.2, 11, common), 1) for common in (True, False))
    print(f"flat key, normal scores given |u|: M {model:.3f} by scaling; independent scores: {free:.3f}")
    assert abs(model - rows[0][2]) < 0.002
    control("independent scores miss the figure of the flat key", abs(free - rows[0][2]) > 0.002)

    print("direct runs on the key stock 0: shift | M | nonces over the total, of all | expected | clipped mass | expected")
    for nu, z in runs.items():
        at, weights, _ = sampled("stock", 0, nu, 1.4, 600)
        M = least(at, weights, 0, log(0.002))
        count, wanted = int((z > M).sum()), 0.002 * len(z)
        over, model = np.maximum(z - M, 0), exp(mean(at, weights, M, 1)[0])
        error = over.std() / sqrt(len(z))
        print(f"{nu} | {M:.4f} | {count} of {len(z)} | {wanted:.0f} +- {sqrt(wanted):.0f} | {over.mean():.2e} +- {error:.1e} | {model:.2e}")
        assert abs(count - wanted) < 4 * sqrt(wanted) and abs(over.mean() - model) < 4 * error
        wrong = sampled("stock", 0, 0.95 * nu, 1.4, 600)[:2] if nu == 0.2 else normal_scores(nu, 6, False)
        other = exp(mean(*wrong, M, 0)[0]) * len(z), exp(mean(*wrong, M, 1)[0])
        control(f"{'a shift 5% shorter' if nu == 0.2 else 'a model with independent scores'} expects {other[0]:.0f} and {other[1]:.2e}",
                abs(count - other[0]) > 4 * sqrt(wanted) and abs(over.mean() - other[1]) > 4 * error)
