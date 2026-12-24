"""Runs honest attempts on a row, end to end, and hands each signature to a stock verifier.

Keys come from a dealer and responses carry no masks, since neither changes a rate.
Nonces are rounded normal variables, which at these widths follow the discrete Gaussian closely enough for a rate.
"""
import json
import sys
from itertools import combinations
from math import comb
from multiprocessing import Pool

import numpy as np

from _keycheck import draw, spectra, statistic, weights
from _mldsa import Q, SETS, ZETAS, expand_a, mat_vec, message_hash, pk_encode, power2round, stock_verify, times
from _renyi import Row
from _steer import Key, combine, steer


def parse(name, line, ratio):
    v = [int(x) for x in line.split()]
    return Row(SETS[name], v[0], v[1], (v[2] / 256, v[3] / 256) if v[2] else None, *v[4:], ratio)


def run(job):
    name, line, ratio, form, attempts, seed = job
    row, rng = parse(name, line, ratio), np.random.default_rng(seed)
    ps, t, w = row.ps, row.t, weights(row.t, row.n)
    count = dict(attempts=0, picks=0, flags=0, accepted=0, signed=0, verified=0, forged=0)
    while count["attempts"] < attempts:
        pieces = draw(ps, row.dist, comb(row.n, t - 1), rng)
        if statistic(ps, spectra(ps, pieces, w, ratio) / row.nom, row.nu).max() > row.o:
            continue
        rho = rng.bytes(32)
        ahat, s = expand_a(ps, rho), pieces.sum(axis=0).ravel()
        t1, t0 = power2round((mat_vec(ahat, s[:ps.n1], ZETAS) + s[ps.n1:]) % Q)
        pk, key = pk_encode(rho, t1), Key(ps, ahat, t0, row.hidden)
        for _ in range(64):
            at = t * rng.integers(len(w) // t)
            shares = np.tensordot(w[at:at + t], pieces, axes=1).reshape(t, -1)  # D times each share
            msg = rng.bytes(16)
            sigma = np.concatenate([np.full(ps.n1, (ratio * row.v) ** 0.5), np.full(ps.n2, row.v**0.5)])
            y = np.rint(rng.standard_normal((t, len(sigma))) * sigma).astype(np.int64)
            images = [(mat_vec(ahat, x[:ps.n1], ZETAS) + x[ps.n1:]) % Q for x in y]
            if form in ("flags", "masked"):  # 1,024 cells of q, added with no carry
                big = ((2 * (sum((x + (x >> 10)) >> 13 for x in images) % 1024) + t) * Q >> 11) % Q
            else:
                big = (sum(x >> 13 for x in images) * 2**13 + 2**12 * t) % Q
            count["attempts"] += 1
            pick = steer(key, message_hash(pk, b"", msg), big)
            if pick is None:
                continue
            shift, w1, ctilde, c = pick
            count["picks"] += 1
            v = [times(c, x) for x in shares]
            ln_ratio = [-np.sum((x * u / row.d + (u / row.d) ** 2 / 2) / sigma**2) - row.ln_m for x, u in zip(y, v)]
            flags = np.log(rng.random(t)) < ln_ratio
            count["flags"] += int(flags.sum())
            if not flags.all():
                continue
            count["accepted"] += 1
            z = shift + y[:, :ps.n1].sum(axis=0) + sum(v)[:ps.n1] // row.d
            sig = combine(ps, ahat, t1, w1, ctilde, c, z % Q)
            if sig:
                count["signed"] += 1
                count["verified"] += stock_verify(ps, pk, b"", msg, sig)
                count["forged"] += stock_verify(ps, pk, b"", msg + b"x", sig)  # the control: must stay 0
    return count

