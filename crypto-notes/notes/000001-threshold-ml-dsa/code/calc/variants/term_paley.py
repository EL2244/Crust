"""The chance p4 of Theorem 3 in proofs/lower-bounds/reject-term.md (section 4) for mixed signs: rows of a Paley matrix of order 5,624 under public signs.

Run: python3 term_paley.py   (about a minute)

The 2,816 places take the first rows of the matrix of specs/signs-on-lines.md, each times a public sign. The key is Gaussian, the term has one share on
both blocks, e^2 = (11, 17)/28, and challenges pass Rime's filter, so that x = |c|^2 / 49 has a mean square of at most 2.706 over the roots.
In units of sqrt((R - 1)/K), entry k of b is s A_k + t B_k, where A_k and B_k are the products of column k with the two blocks of the shift, and s and t are
the entries of e over the lengths of the blocks. At the root mean square lengths its variance is the mean of x y_k over the roots, for the weighed spectrum y_k
of the column, whose mean is 1.
The Cauchy-Schwarz inequality bounds this by F = 1 + sqrt(1.706) sd(y_k) at every filtered challenge. The sum of fourth powers is convex in (s, t), so while
both lengths keep 1 - x of their mean squares it is largest at a corner: both blocks, or one alone. At a corner with weights w, the squares of e, the covariance of the entries has trace
K sum w and squared norm at most K^2 sum w^2 2.706 / d. So the sum has mean at most 3 F sum w / K and variance at most 96 F^2 sum w^2 2.706 / (d K^2).
Chernoff's bound on the lengths and Chebyshev's inequality at each corner give the chance. It holds for the drawn signs, whose three factors anyone can compute.
"""
import sys

import numpy as np

K, D, E2, M2, CAP, DRAWS = 5624, np.array([1280, 1536]), np.array([11, 17]) / 28, 2.706, 0.01, 100
TWIST, checks = np.exp(1j * np.pi * np.arange(256) / 256), []
spectrum = lambda a: np.abs(np.fft.fft(a * TWIST)[..., 1:129]) ** 2      # one root of each conjugate pair


def check(name, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def paley(order, rows):
    q = order - 1
    chi = -np.ones(q, np.int8)
    chi[np.arange(1, q) ** 2 % q] = 1
    r, s = np.ogrid[:rows, :order]
    return np.where((r == s) | (r == 0), 1, np.where(s == 0, -1, chi[(s - r) % q])).astype(np.int8)


def spectra(columns):
    """The spectra of the columns on the two blocks, each with mean 1."""
    parts = [spectrum(x.reshape(-1, 11, 256)) / 256 for x in np.array_split(columns, 16)]
    return np.concatenate([p[:, :5].mean(1) for p in parts]), np.concatenate([p[:, 5:].mean(1) for p in parts])


def factors(y1, y2):
    """The largest variance of an entry, by Cauchy-Schwarz: on both blocks, on the first alone and on the second alone."""
    return [w + (M2 - 1) ** .5 * y.std(1).max() for w, y in ((1, E2[0] * y1 + E2[1] * y2), (E2[0], E2[0] * y1), (E2[1], E2[1] * y2))]


def chance(corners):
    """corners: (mean, variance) of the sum of fourth powers over (R - 1)^2, at the mean lengths."""
    out = 1.0
    for x in np.linspace(0.02, 0.6, 300):
        gaps = [CAP * (1 - x) ** 2 - mean for mean, _ in corners]
        if min(gaps) > 0:
            out = min(out, np.exp(-x * x * D / (4 * M2)).sum() + sum(v / g ** 2 for (_, v), g in zip(corners, gaps)))
    return out


mixed = lambda f: chance([(3 * a * w.sum() / K, 96 * a * a * M2 * (w * w / D).sum() / K ** 2) for a, w in zip(f, (E2, E2 * [1, 0], E2 * [0, 1]))])
own = chance([((3 * E2 ** 2 / D).sum(), (96 * M2 * E2 ** 4 / D ** 3).sum())])

rows = paley(K, D.sum())
gram = rows.astype(np.float32) @ rows.astype(np.float32).T
check("the 2,816 rows are orthogonal", (gram == K * np.eye(D.sum())).all())
signed = lambda seed: (rows * np.random.default_rng(seed).choice(np.array([-1, 1], np.int8), D.sum())[:, None]).T
found = np.array([factors(*spectra(signed(seed))) for seed in range(DRAWS)])
print("over %d draws of signs, the largest variance of an entry over its mean: least %.4f, median %.4f, largest %.4f" % (DRAWS, *np.quantile(found[:, 0], (0, .5, 1))))
print("on one block alone, over the mean on this block: largest %.4f and %.4f" % tuple(found[:, 1:].max(0) / E2))
odds = [mixed(f) for f in found]
print("the chance that the fourth powers sum to over 0.01 (R - 1)^2: %.3f%% to %.3f%%; for one sign of its own on each place, as in term_targets.py, %.3f%%" % (100 * min(odds), 100 * max(odds), 100 * own))
check("each draw lies under the chance for one sign", max(odds) < own)
print("with factors of 1.9 on one block alone, the chance at the factors 1.55, 1.8, 1.9 and 2.0: " + ", ".join("%.3f%%" % (100 * mixed([f, *(1.9 * E2)])) for f in (1.55, 1.8, 1.9, 2.0)))

rng, (y1, y2), matrix, seen, sums = np.random.default_rng(1000), spectra(signed(0)), signed(0).astype(np.float32), [], []
while len(seen) < 400:
    c = np.zeros(256)
    c[rng.permutation(256)[:49]] = rng.choice([-1, 1], 49)
    x = spectrum(c) / 49
    if (x * x).mean() <= M2:
        seen.append(((E2[0] * y1 + E2[1] * y2) @ x).max() / 128)
        v = (np.fft.ifft(np.fft.fft(rng.standard_normal((11, 256)) * TWIST) * np.fft.fft(c * TWIST)) / TWIST).real.ravel()
        n = np.concatenate([e ** .5 * b / np.linalg.norm(b) for e, b in zip(E2, np.split(v, [D[0]]))])
        sums.append(((matrix @ n) ** 4).sum() / K ** 2)
print("first draw, 400 filtered challenges with a key each: largest variance %.3f; the sum of fourth powers has mean %.5f and reaches %.5f" % (max(seen), np.mean(sums), max(sums)))
check("these lie under the bound %.3f and the bound %.5f on the mean" % (found[0, 0], 3 * found[0, 0] / K), max(seen) < found[0, 0] and np.mean(sums) < 3 * found[0, 0] / K)
bare = factors(*spectra(rows.T))
check("control: with no signs a column is nearly constant, the factor is %.1f and the chance %.1f%%" % (bare[0], 100 * mixed(bare)), mixed(bare) > own)
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
