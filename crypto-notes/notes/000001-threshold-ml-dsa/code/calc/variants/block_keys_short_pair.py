#!/usr/bin/env python3
"""The pair (11, 6) on the level (12, 5) of proofs/glaze-block-keys.md: how often the rests of two honest parties pass the key check.
Run: python3 block_keys_short_pair.py   (from code/calc/variants; needs numpy, scipy and numba; about three minutes)

Each of the two parties has eleven rests, one for each absent member of block 0. The 22 rests are combinations of the same pieces and
noises, so their coefficients are jointly normal. They are drawn under the tilt exp(-theta T), for T the sum of all values of Gamma
over its mean, with exact weights.
"""
from itertools import combinations
from math import log2, sqrt

import numpy as np

import _glaze_key_check as kc
from _block_keys import KEYS, NOISE, STEP
from _block_keys_model import ROWS, variances

KEY, THETA, COUNT = KEYS[17, 25], 180, 24000


def covariance(rho, signers):
    """Over rho^2, for the parties 0 and 1 of block 0 in all sets with this many members of the block, on the level with all twelve."""
    n, place, beta = KEY.n[0], KEY.place(0, KEY.n[0]), KEY.rest(0, KEY.n[0], rho, signers, 30)[1]
    rests, columns = [(i, set(s)) for i in (0, 1) for s in combinations(range(n), signers) if i in s], []
    for f, (block, p) in enumerate(KEY.family):
        if block:
            continue
        groups = [set(g) for size in KEY.nu[f] for g in combinations(range(n), size) if 0 in g or 1 in g]
        on = np.array([[beta.get((f, len(g), len(g & s) - 1), 0) * (i in g) for i, s in rests] for g in groups]).reshape(-1, len(rests))
        columns += [x * sqrt(KEY.nu[f][len(g)]) for g, x in zip(groups, on)]
        for u in map(set, combinations(range(n), p)):
            share = np.array([0 if i in u else 1 / len(s - u) for i, s in rests])
            columns.append((share * KEY.weight[place, f] / 256 - np.array([not g & u for g in groups]) @ on) * sqrt(KEY.alpha[f]))
            columns.append(share * (p + 1 == n) * NOISE * STEP / rho)
    return np.array(columns).T @ np.array(columns)


def chance(line, signers, theta, count, rng):
    """The chance that all these rests pass, and its standard error."""
    (v, shape), parts = variances(line), []
    for j, x in enumerate(v):
        rho = line.row.widths[min(j, 1)] / 1000
        w, basis = np.linalg.eigh(covariance(rho, signers) * 256 * rho * rho / float(x))
        parts.append((np.maximum(w, 0), basis, shape[j]))
    t, out = theta / sum(128 * k * w.sum() for w, _, k in parts), []
    for _ in range(count // 50):
        gamma = sum(((rng.standard_normal((50, 128, 2 * k, len(w))) * np.sqrt(w / (1 + t * w) / 2) @ basis.T) ** 2).sum(2) for w, basis, k in parts)
        good = (kc.both(kc.check(gamma.transpose(0, 2, 1).reshape(-1, 128), line.row)) <= line.row.big_b ** 2).reshape(50, -1).all(1)
        out.append(good * np.exp(t * gamma.sum((1, 2)) - sum(128 * k * np.log1p(t * w).sum() for w, _, k in parts)))
    out = np.concatenate(out)
    return out.mean(), out.std() / sqrt(len(out))


if __name__ == "__main__":
    rng, c = np.random.default_rng(1), covariance(0.663, 11)
    print("variance of a rest %.2f; correlation within a party %.2f, across the two %.2f to %.2f"
          % (c[0, 0], c[1, 2] / c[0, 0], c[:11, 11:].min() / c[0, 0], c[:11, 11:].max() / c[0, 0]))
    for no in (2, 6):
        p, error = chance(ROWS[no - 1], 11, THETA, COUNT, rng)
        print("row %d: all 22 rests pass with chance 2^%.1f, within %.1f bit" % (no, log2(p), error / p * 1.44))
    print("control: on the lawful set both rests pass with chance %.2f" % chance(ROWS[1], 12, 0, 200, rng)[0])
