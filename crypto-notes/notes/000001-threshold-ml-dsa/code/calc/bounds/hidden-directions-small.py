"""Small copies for section 3 of proofs/lower-bounds/hidden-directions.md: the matrix and order 3 played against their thresholds at j = 2 and 3.

Run:  python3 hidden-directions-small.py

Ring of degree 32, 3 polynomials, 6 signs, B = 0.6, on the reals and in the basis of the roots, with no filter and no key check.
A response z with challenge spectrum x gives y = sqrt(x) z. Its Hermite tensors, contracted r times with diag(x), are the coefficients of t^r in
F(t) (w w - C) at order 2 and F(t) (w w w - C w and its two turns) at order 3, for w = y / (1 + t x), C = diag(x / (1 + t x)) and
ln F = sum(t y^2 / (1 + t x) - ln(1 + t x)) / 2. The matrix takes r = j - 1. Order 3 takes r = j - 2 and leaves out products within each of 24 batches.
A squared cosine o at f times the threshold is read as a loss in bits of Q, from the predictions 1 - 1/f and 1 - 1/f^2.
"""
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from _matched_tables import tables

spec = spec_from_file_location("read", Path(__file__).with_name("hidden-directions-read.py"))
read = sys.modules["read"] = module_from_spec(spec)
spec.loader.exec_module(read)
D, B, RUNS, check = 96, 0.6, 8, read.check
TABLES = {j: tables(j, [B], 16)[B] for j in (2, 3)}


def responses(seed, u, count, j, defect, batches=24):
    for batch in range(batches):
        rng, left = np.random.default_rng([seed, batch]), count // batches
        while left:
            n = min(left, 1000)
            left -= n
            x = np.repeat(read.spectra(rng, n, 32, 6, np.inf), 6, axis=1)
            v = np.sqrt(x) * u
            v /= np.linalg.norm(v, axis=1)[:, None]
            t = rng.standard_normal(5 * n + 100)
            keep = np.minimum(1, np.exp(B * t - B * B / 2)) * (np.searchsorted(TABLES[j]["ends"], t) % 2 == 0)
            z = rng.standard_normal((n, D))
            z += ((t[rng.random(len(t)) < keep] if defect else t)[:n] - (z * v).sum(1))[:, None] * v
            yield x, z, left == 0


def series(x, y, r):
    """The coefficients of F(t) up to t^r."""
    g = [None] + [(-1) ** (k - 1) * ((y * y * x ** (k - 1)).sum(1) - (x ** k).sum(1) / k) / 2 for k in range(1, r + 1)]
    f = [np.ones(len(y))]
    for k in range(1, r + 1):
        f.append(sum(i * g[i] * f[k - i] for i in range(1, k + 1)) / k)
    return [v[:, None] for v in f]


def matrix(data, j, weights):
    total, r = np.zeros((D, D)), j - 1
    for x, z, _ in data:
        x = x if weights else np.ones_like(x)
        y = np.sqrt(x) * z
        f, w = series(x, y, r), [(-x) ** k * y for k in range(r + 1)]
        total += sum(w[a].T @ sum(f[r - a - b] * w[b] for b in range(r - a + 1)) for a in range(r + 1))
        total += np.diag(sum((f[r - k] * (-x) ** (k + 1)).sum(0) for k in range(r + 1)))
    return total * np.sign(TABLES[j]["alpha"][2 * j])


def order_3(data, j, weights):
    total, part, own, index = np.zeros((D, D * D)), np.zeros((D, D, D)), np.zeros((D, D)), np.arange(D)
    for x, z, last in data:
        x = x if weights else np.ones_like(x)
        y = np.sqrt(x) * z
        first, mixed = (y / 3, x.T @ y) if j == 2 else (series(x, y, 1)[1] * y / 3 - x * y, x.T @ (series(x, y, 1)[1] * y - x * y) - (x * x).T @ y)
        single = y.astype(np.float32)
        part += (first.astype(np.float32).T @ (single[:, :, None] * single[:, None, :]).reshape(len(y), -1)).reshape(D, D, D)
        part[:, index, index] -= mixed.T
        if last:
            whole = (part + part.transpose(1, 0, 2) + part.transpose(2, 1, 0)).reshape(D, -1)
            total, own, part = total + whole, own + whole @ whole.T, np.zeros((D, D, D))
    return total @ total.T - own


def power_step(data, j, e):
    """One step along the gradient of the even orders of the table at the guess e, damped by 0.75 for each order."""
    step = np.zeros(D)
    for x, z, _ in data:
        s = np.sqrt(x)
        v = s * e / np.linalg.norm(s * e, axis=1)[:, None]
        xi = (z * v).sum(1)
        h = [np.ones_like(xi), xi]
        for m in range(1, 14):
            h.append((xi * h[m] - sqrt(m) * h[m - 1]) / sqrt(m + 1))
        for m in range(2 * j, 15, 2):
            step += TABLES[j]["alpha"][m] * 0.75 ** m * sqrt(m) * ((s * z).T @ h[m - 1] - sqrt(m - 1) * (s * v).T @ h[m - 2])
    return step / np.linalg.norm(step)


def play(job):
    j, order, count, seed, defect, weights = job
    seed = 1000 * seed + 100 * j + 10 * order + 2 * defect + weights
    u = np.random.default_rng([seed, 99]).standard_normal(D)
    u /= np.linalg.norm(u)
    data = lambda: responses(seed, u, count, j, defect)
    e = np.linalg.eigh((matrix if order == 2 else order_3)(data(), j, weights))[1][:, -1]
    found = (e @ u) ** 2
    for _ in range(4 if order == 2 and weights else 0):
        e = power_step(data(), j, e)
    return found, (e @ u) ** 2


def means(seed, n=100000):
    rng = np.random.default_rng([7, seed])
    x, u, w = np.repeat(read.spectra(rng, n, 32, 6, np.inf), 6, axis=1), rng.standard_normal((n, D)), rng.standard_normal((n, D))
    cosine = lambda g: (g * u * w).sum(1) / np.sqrt((g * u * u).sum(1) * (g * w * w).sum(1))
    r, r0 = cosine(x), cosine(1)
    return [[(r ** (2 * j) * (D * r0 ** 2 - 1) / (D - 1)).mean(), (r ** (2 * j - 1) * ((D + 2) * r0 ** 3 - 3 * r0) / (D - 1)).mean()] for j in (2, 3)]


if __name__ == "__main__":
    kinds = ((4, True, True), (4, False, True), (4, True, False), (2, True, True), (0.5, True, True))
    with Pool() as pool:
        mean = np.mean(pool.map(means, range(32)), axis=0)
        at = {(j, 2): 1 / (D * mean[j - 2][0] * TABLES[j]["alpha"][2 * j] ** 2) for j in (3, 2)}
        at |= {(j, 3): sqrt(2) / (D ** 1.5 * mean[j - 2][1] * TABLES[j]["alpha"][2 * j - 1] ** 2) for j in (3, 2)}
        jobs = [(j, order, int(times * q), seed, defect, weights) for (j, order), q in at.items() for times, defect, weights in kinds for seed in range(RUNS)]
        found = dict(zip([(*x, *kind) for x in at for kind in kinds], np.reshape(pool.map(play, jobs, chunksize=1), (-1, RUNS, 2))))
    print(f"squared cosine with the key part, mean and error of {RUNS} runs | predicted | loss in bits of Q | after four power steps")
    lost = []
    for j, order in sorted(at):
        print(f"j = {j}, {'the matrix' if order == 2 else 'order 3'}, threshold {at[j, order]:.2g}")
        for times, defect, weights in sorted(kinds, key=lambda x: (not x[1], not x[2], x[0])):
            x = found[j, order, times, defect, weights]
            line = f"   {times} times{'' if defect else ', no defect'}{'' if weights else ', no weights'}: {x[:, 0].mean():.2f} +- {x[:, 0].std(ddof=1) / sqrt(RUNS):.2f}"
            if defect and weights and times > 1:
                lost.append(log2(times) + log2(1 - x[:, 0].mean()) / (order - 1))
                line += f" | {1 - times ** (1 - order):.2f} | {lost[-1]:.2f}"
            elif order == 2 and weights:
                line += " | - | -"
            print(line + (f" | {x[:, 1].mean():.2f}" if order == 2 and weights else ""))
    check("at 2 and 4 times the thresholds both methods lose under half a bit", max(map(abs, lost)) < 0.5)
    check("at half the thresholds they find little", all(found[j, o, 0.5, True, True][:, 0].mean() < 0.15 for j, o in at))
    check("at 4 times the threshold, power steps bring the matrix to 0.9 or more", all(found[j, 2, 4, True, True][:, 1].mean() > 0.9 for j in (2, 3)))
    check("control: with no defect they find nothing", all(found[j, o, 4, False, True].mean(0).max() < 0.05 for j, o in at))
    check("control: with no weights they find less", all(found[j, o, 4, True, False][:, 0].mean() < found[j, o, 4, True, True][:, 0].mean() - 0.1 for j, o in at))
    sys.exit(1 if read.failed else 0)
