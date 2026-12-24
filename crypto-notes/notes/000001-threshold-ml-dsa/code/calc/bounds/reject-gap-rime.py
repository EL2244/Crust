"""Figures for proofs/lower-bounds/reject-gap.md, section 1: the last three rows of the table on Rime, and the paragraphs under it.

Run: python3 reject-gap-rime.py   (about four minutes on four cores)
Widths, rates of combining and the count of bytes are those of Rime's rows (code/calc/rime). A row is the least M at which the sum of
Rime's Lemma 10 stays under 1,635 at a = 4096 and Q_s = 2^64, with the costs of Theorem 12 in place of Lemma 8's, whole attempts for
a failure of 2^-8, and a bound on the moment that 98.7% of whole keys meet. The mean over challenges is bounded by the recursion of
Rime's key check, with its cuts and refusals, in floating point. A second test takes the place of Rime's: it holds the clipped mass
at the worst filtered challenge under Rime's own in the same column, and flags are charged at this level. Shapes and orders are picked
from a grid on 2,000 keys. The control, where refusals bound the order, then tries each whole order nearby on 12,000 keys. Rows are read
on 12,000 fresh keys (4,000 for both at 3 of 5), and the error on M is that of the quantile alone. The step to this accounting is a
sketch, and draws, tests and smoothing are ideal.
"""
import copy
import functools
import importlib
import math
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import logsumexp

from _gap_shaped import spectra as challenges

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
KC, TABLE, RENYI, PS = (importlib.import_module(x) for x in ("_keycheck", "_table", "_renyi", "_mldsa"))
PS = PS.SETS[65]
CELLS, A, QS, BOUND, RATE, TAU, FILTER = ((2, 2), (3, 3), (4, 4), (5, 5), (3, 5)), 4096, 2.0**64, 1635, 0.987, 49, 64
PILOT, D0, EPS = 2000, RENYI.D0, RENYI.EPS      # e_s - 1 = 2 EPS counts only in the term on images
GRID = {"control": [(0, x) for x in (6.5, 6.75, 7, 7.25, 7.5, 7.75, 8)], "flat": [(p, x) for p in (0.36, 0.42, 0.5) for x in (11, 12, 13)],
        "capped": [(0, x) for x in (11, 12, 13, 14, 15)]}      # k t at the mean of h, and k times the mean shift


def values_of_h(row, keys, seed):
    """h at the 128 pairs of roots for each share of fresh keys, and its mean over keys."""
    rng, w, unit = np.random.default_rng(seed), KC.weights(row.t, row.n), 32 * row.V * row.L**2
    h = np.stack([KC.spectra(PS, KC.draw(PS, None, w.shape[1], rng), w) for _ in range(keys)]) / unit
    return h, KC.nominal(PS, None, row.t, row.n) / TAU / unit


quantile = lambda v, rate=RATE: np.quantile(v, rate, method="higher")
volume = lambda t, k: (-k * np.log1p(-t) - np.log1p(k * t)).sum(axis=-1)
# The scale 2^20 makes Rime's second test void.
recursion = lambda x: np.concatenate([KC.statistic(PS, y / 2**20, 2**20) for y in np.array_split(x, max(1, len(x) // 4000))])


def shape(kind, h, mean, p, k):
    """t at each root. A share takes the level h_ref that serves it best among 33."""
    if kind != "capped":
        return p * h / mean / k
    best, t = np.full(len(h), np.inf), np.zeros_like(h)
    for level in np.linspace(0.5, 1.3, 33) * mean:
        d = np.maximum(1, h / level)
        v = volume((d - 1) / (d + k), k) + k * (k + 1) / 2 * TAU * (h / d).max(axis=1)
        t[v < best], best = ((d - 1) / (d + k))[v < best], np.minimum(best, v)
    return t


def moment(kind, h, t, k):
    """ln of the bound on m_k that a release pays: at every challenge, or eight times the mean over challenges with the check's 0.01."""
    b = h * (1 - t) / (1 + k * t)
    return volume(t, k) + (k * (k + 1) / 2 * TAU * b.max(axis=1) if kind == "capped" else recursion(k * (k + 1) / 2 * b) + math.log(8) + 0.01)


def clipped(kind, h, t, k, ln_m):
    """ln of eps_j / (e j) at the worst challenge that passes the filter (any challenge if capped), at the best order j."""
    best = np.inf
    for j in range(k // 3, k + 1, 3):
        b = h * (1 - t) / (1 + j * t)
        top = TAU * b.max(axis=1) if kind == "capped" else TAU * b.mean(axis=1) + FILTER * b.std(axis=1)
        best = np.minimum(best, volume(t, j) + j * (j + 1) / 2 * top - j * ln_m - 1 - math.log(j))
    return best


def total(t, attempts, ln_m, k, m, eps):
    """The sum of Lemma 10, and its part on flags and images, at the clipped mass eps and M m_(-2) <= 6."""
    big, flag = math.exp(ln_m), 3 * EPS + eps
    flag = A * A * flag * flag / (2 * (big - 1)) * math.exp(A * flag * max(1, 1 / (big - 1))) + 2 * A * EPS
    release = math.exp(2 * A * eps) * (A * eps + 3 * (A * D0)**2 * big)
    mean = A * math.exp(m - (k + 1) * ln_m) / (math.e * k) + 3 * (A * D0)**2
    front = max(j * big**(1 - j) for j in range(1, t + 1)) * math.exp(256 * t * release + 2 * A * eps)
    return QS * attempts * (front * mean + t * flag), QS * attempts * t * flag


@functools.cache
def own(t, n):
    """The costs of Rime's row by its own proof."""
    return RENYI.cost(RENYI.Row(PS, t, n, None, *next(x for x in TABLE.lines("STOCK_65") if x[:2] == [t, n])[4:12]))


def least(row, k, m):
    """The row at the least M, with the fewest attempts at which a session fails with chance 2^-8 or less."""
    out, eps = copy.copy(row), own(row.t, row.n)["clip"]
    for out.K in range(row.K // 2, 9 * row.K):
        out.M = math.exp(brentq(lambda x: math.log(total(row.t, out.K, x, k, m, eps)[0] / BOUND), 0.2, 3, xtol=1e-9))
        if out.session("masked")[1] <= 2**-8:
            return out


def pick(kind, row, h, mean, choices, rate=RATE):
    """The choices by the M that they give on these keys, but for those at which the recursion refuses too many."""
    flat, tried = h.reshape(-1, 128), []
    for p, k in choices:
        edge = quantile(moment(kind, flat, shape(kind, flat, mean, p, k), k).reshape(len(h), -1).max(axis=1), rate)
        tried += [(least(row, k, edge).M, p, k)] if np.isfinite(edge) else []
    return [x[1:] for x in sorted(tried)]


def job(task):
    (t, n), kind = task
    row, keys = TABLE.row("STOCK_65", t, n), 12000 if t == n else 4000
    h, mean = values_of_h(row, PILOT, 10 * t + n)
    order = lambda reach: round(reach / math.sqrt(TAU * mean))
    picks = pick(kind, row, h, mean, [(p, order(reach)) for p, reach in GRID[kind]])
    rank = math.sqrt(RATE * (1 - RATE) / keys)
    if kind == "control":      # read one error up, which keeps the pick off the edge where refusals set in
        picks = pick(kind, row, values_of_h(row, keys, 200 + 10 * t + n)[0], mean, [(0, k) for k in range(picks[0][1] - order(0.25), picks[0][1] + order(0.25) + 1)], RATE + rank)
    flat = values_of_h(row, keys, 100 + 10 * t + n)[0].reshape(-1, 128)
    of_keys = lambda v: v.reshape(keys, -1).max(axis=1)
    for p, k in picks:      # the first pick stands unless the recursion refuses too many of the fresh keys
        s = shape(kind, flat, mean, p, k)
        m = of_keys(moment(kind, flat, s, k))
        if np.isfinite(quantile(m, RATE + rank)):
            break
    edge = quantile(m)
    out, low, high = (least(row, k, quantile(m, RATE + x)) for x in (0, -rank, rank))
    clip = np.log2(np.exp(of_keys(clipped(kind, flat, s, k, math.log(out.M)))) + out.M * D0)
    inverse = math.exp((2 * np.log1p(-s) - np.log1p(-2 * s)).sum(axis=1).max() + TAU * (flat * (1 - s) / (1 - 2 * s)).max())
    top = quantile(of_keys(flat.max(axis=1)))
    return dict(M=out.M, error=(high.M - low.M) / 2, K=out.K, kB=out.session("masked")[2] / 1e3, span=(low.session("masked")[2] / 1e3, high.session("masked")[2] / 1e3), k=k, p=p,
                refused=int(np.isinf(m).sum()), second=int((clip[m <= edge] > math.log2(own(t, n)["clip"])).sum()), clip=(quantile(clip), clip[m <= edge].max(), clip.max()),
                alpha=math.sqrt(p / k / mean), top=top / mean, rate=(1 - p / k / mean * top)**128,
                flags=total(t, out.K, math.log(out.M), k, edge, own(t, n)["clip"])[1], wide=1 + k * s.max(), inverse=out.M * inverse)


if __name__ == "__main__":
    tasks = [(c, kind) for c in sorted(CELLS, key=lambda c: -c[0] * math.comb(c[1], c[0])) for kind in GRID]
    with Pool(4) as pool:
        R = dict(zip(tasks, pool.map(job, tasks, 1)))
    rime = {c: TABLE.row("STOCK_65", *c) for c in CELLS}
    line = lambda name, f: print(name.ljust(60) + " | ".join(f(c) for c in CELLS))
    line("T of N", lambda c: "%d of %d" % c)
    line("Rime: M; kB; attempts", lambda c: f"{rime[c].M:.3f}; {rime[c].session('masked')[2] / 1e3:.1f}; {rime[c].K}")
    for kind in GRID:
        line(kind + ": M (error); kB; attempts", lambda c: "{M:.4f} ({error:.4f}); {kB:.1f}; {K}".format(**R[c, kind]))
        line("   kB one error below and above", lambda c: "%.1f, %.1f" % R[c, kind]["span"])
        line("   order k; k t at the mean of h", lambda c: "{k}; {p}".format(**R[c, kind]))
        line("   keys refused: by the recursion; by the second test alone", lambda c: "{refused}; {second}".format(**R[c, kind]))
        line("   change against Rime, %: ln M; bytes", lambda c: f"{100 * (math.log(R[c, kind]['M']) / math.log(rime[c].M) - 1):+.1f}; {100 * (R[c, kind]['kB'] * 1e3 / rime[c].session('masked')[2] - 1):+.0f}")
        line("   log2 clipped mass: 98.7%; passing the first test; all", lambda c: "%.1f; %.1f; %.1f" % R[c, kind]["clip"])
        line("   flags and images in the sum; 1 + k t; M m_(-2), at most", lambda c: "{flags:.2g}; {wide:.2f}; {inverse:.2f}".format(**R[c, kind]))
    line("flat: alpha", lambda c: f"{R[c, 'flat']['alpha']:.2f}")
    line("flat: h_max over the mean for 98.7% of keys; rate of draws", lambda c: "{top:.2f}; {rate:.2f}".format(**R[c, "flat"]))
    line("Rime: log2 clipped mass at nu_max; 1 / zeta", lambda c: f"{math.log2(own(*c)['clip']):.1f}; {1 / own(*c)['theta']:.0f}")
    assert all(R[c, kind]["wide"] < 1 / own(*c)["theta"] and R[c, kind]["inverse"] < 6 for c, kind in tasks)

    # The recursion against a mean over sampled challenges, on the flat form at 3 of 3.
    h, mean = values_of_h(rime[3, 3], 10, 1)
    h, k, x = h.reshape(-1, 128), R[(3, 3), "flat"]["k"], challenges(20000, 2)
    s = shape("flat", h, mean, R[(3, 3), "flat"]["p"], k)
    b = k * (k + 1) / 2 * h * (1 - s) / (1 + k * s)
    seen = logsumexp(x @ b.T * TAU / 128, axis=0) - math.log(len(x))
    room, bare = recursion(b) - seen, TAU * b.mean(axis=1) - seen
    print(f"on 30 shares and 20,000 challenges the recursion lies {room.min():.2f} to {room.max():.2f} nats over the sampled moment; "
          f"control, the mean term alone: {bare.min():.2f} to {bare.max():.2f}")
    assert room.min() > 0 > bare.max()
