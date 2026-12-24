"""Measures the two rates that the names of the open form rest on: p_c, and the failure of Spread on honest responses.

Command: python3 open_rates.py            (two rows, a few minutes)
         python3 open_rates.py --all      (all rows, as _open_rates.json was made)
Keys come from a dealer and pass the key check. Nonces are rounded normal variables. An attempt is weighted by the
product of M min(1, alpha) over the signers that reject, so each attempt counts. Each signature goes to the ML-DSA
verifier of the cryptography package, and the control verifies it on a changed message.
"""
import json
import sys
from itertools import combinations
from math import comb, exp, log2, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

from _keycheck import TWIST, draw, spectra, statistic
from _mldsa import Q, SETS, ZETAS, centred, expand_a, mat_vec, message_hash, pk_encode, power2round, stock_verify, times
from _open import open_rows
from _steer import Key, at_most, combine, steer

PS = SETS[65]
CELL = (2**26 - 1) / 12  # the variance of a value inside its cell of 2^13
KAPPA = np.arange(1, 400) / 2000


def whole_key(row, rng):
    """Pieces whose shares pass the key check in each signer set, and the shares by set."""
    sets, dist = list(combinations(range(row.n), row.t - 1)), (row.vp[0] / 256, row.vp[1] / 256)
    signers = list(combinations(range(row.n), row.t))
    w = np.array([[int(i == min(set(s) - set(u))) for u in sets] for s in signers for i in s])
    nom = np.array([r.nom for _ in signers for r in row.ranks])[:, None]
    top = np.array([2**r.nb for _ in signers for r in row.ranks])
    while True:
        pieces = draw(PS, dist, len(sets), rng)
        shares = np.tensordot(w, pieces, axes=1)
        size = np.maximum(abs(shares[:, :PS.l]).max(axis=(1, 2)), 4 * abs(shares[:, PS.l:]).max(axis=(1, 2)))
        if (size < top).all() and statistic(PS, spectra(PS, pieces, w) / nom, row.tilt).max() <= -row.off / 2**30:
            return pieces.sum(axis=0).ravel(), shares.reshape(len(signers), row.t, -1)


def chance(centre, hidden, first, wide):
    """The chance that hints and z fit, for normal noise about these centres."""
    g, bound = PS.gamma2, PS.gamma1 - PS.beta
    p = ndtr((centre - g) / hidden) + ndtr((-g - centre) / hidden)
    far = ndtr((centre - 2 * g) / hidden) + ndtr((-2 * g - centre) / hidden)
    return at_most(p, PS.omega) * np.prod(1 - far) * np.prod(1 - ndtr((first - bound) / wide) - ndtr((-bound - first) / wide))


def spread(power, ones, rank, scale=1.0):
    """Lemma N5 for one set of responses: the bound, and a saddle-point estimate of the rate itself."""
    na = len(power)
    lam = power.sum(axis=0) / (49 * na)
    kappa = KAPPA[2 * KAPPA * lam.max() < 0.98]
    room = 1 - 2 * np.outer(kappa, lam)
    offset = (3 * 4096 * 7 + sqrt(6) * ones / 2) ** 2 / (49 * na * (rank.v + 5592406))
    bound = estimate = 0.0
    for polys, level, extra in ((5, 75264 / 49, 0.0), (6, 90317 / 49, offset)):
        e = -kappa * level * scale - polys * np.log(room).sum(axis=1)
        at = np.argmin(e)
        bound += min(1.0, exp(min(e + kappa * extra / room.min(axis=1))))
        estimate += min(1.0, exp(e[at]) / (kappa[at] * sqrt(2 * np.pi * polys * np.sum((2 * lam / room[at]) ** 2))))
    return 1.01 * bound + 2.0**-26, estimate


def run(job):
    row, attempts, sessions, others, seed = job
    rng, t = np.random.default_rng(seed), row.t
    s, shares = whole_key(row, rng)
    rho = rng.bytes(32)
    ahat = expand_a(PS, rho)
    t1, t0 = power2round((mat_vec(ahat, s[:PS.n1], ZETAS) + s[PS.n1:]) % Q)
    pk, key = pk_encode(rho, t1), Key(PS, ahat, t0, row.hidden)
    sigma = np.array([np.concatenate([np.full(PS.n1, sqrt(32 * r.v)), np.full(PS.n2, sqrt(r.v))]) for r in row.ranks])
    total = sum(r.v for r in row.ranks)
    hidden, wide = sqrt(total + t * CELL), sqrt(32 * total)
    raw = [f for x in range(1, t) for f in combinations(range(t), x)]
    out = dict(attempts=attempts, picks=0, weight=0.0, counted=0.0, signed=0, verified=0, forged=0, model=[], raw=np.zeros(len(raw)))
    power, ones = [], []
    for _ in range(attempts):
        mine, msg = shares[rng.integers(len(shares))], rng.bytes(16)
        y = np.rint(rng.standard_normal(sigma.shape) * sigma).astype(np.int64)
        cells = [(mat_vec(ahat, x[:PS.n1], ZETAS) + x[PS.n1:]) % Q >> 13 for x in y[:1 if others is not None else t]]
        big = ((sum(cells) + (others or 0) * (t - 1)) * 2**13 + 2**12 * t) % Q
        pick = steer(key, message_hash(pk, b"", msg), big)
        if pick is None:
            power.append(None)
            out["model"].append(0.0)
            continue
        shift, w1, ctilde, c = pick
        power.append(abs(np.fft.ifft(c * TWIST)[:128] * 256) ** 2)
        ones.append(np.linalg.norm(times(c, np.ones(256, np.int64))))
        if others is not None:
            continue
        v = np.array([times(c, x) for x in mine])
        ratio = -np.sum((y * v + v * v / 2) / sigma**2, axis=1)
        weight = np.prod([min(exp(r.ell / (64 * r.v)), exp(x)) for r, x in zip(row.ranks, ratio)])
        sig = combine(PS, ahat, t1, w1, ctilde, c, (shift + (y + v)[:, :PS.n1].sum(axis=0)) % Q)
        out["picks"] += 1
        out["weight"] += weight
        out["counted"] += weight * bool(sig)
        if sig and out["signed"] < 16:
            out["signed"] += 1
            out["verified"] += stock_verify(PS, pk, b"", msg, sig)
            out["forged"] += stock_verify(PS, pk, b"", msg + b"x", sig)
        centre = centred(big + mat_vec(ahat, shift, ZETAS) + times(c, t0) - 2 * PS.gamma2 * w1).astype(float)
        base = chance(centre, hidden, shift.astype(float), wide)
        out["model"].append(base)
        if len(out["model"]) % 8 == 0:
            for at, f in enumerate(raw):
                move = v[list(f)].sum(axis=0)
                out["raw"][at] += 8 * (base - chance(centre - move[PS.n1:], hidden, shift + move[:PS.n1], wide))
    out["spread"] = []
    for rank in sorted(set(row.ranks), key=row.ranks.index):
        sums = np.zeros(3)
        for _ in range(sessions):
            live = [j for j in rng.choice(attempts, row.k, replace=False) if power[j] is not None]
            said = [power[j] for j in live if rng.random() < exp(-rank.ell / (64 * rank.v))]
            if said:
                one = max(ones) * len(said)
                sums += (*spread(np.array(said), one, rank), spread(np.array(said), one, rank, 0.95)[0])
        out["spread"].append(list(sums / sessions))
    out["raw"] = list(out["raw"] / attempts)
    return out


def measure(row, keys, attempts, sessions, pool):
    jobs = [(row, attempts, sessions, None, 1000 * row.t + 100 * row.n + i) for i in range(keys)]
    jobs += [(row, attempts, sessions, x, 7000 + 10 * row.t + row.n + x) for x in (0, 1023)]
    *runs, low, high = pool.map(run, jobs, 1)
    model = np.array([np.mean(r["model"]) for r in runs])
    picks = sum(r["picks"] for r in runs) / (keys * attempts)
    counted = picks * sum(r["counted"] for r in runs) / sum(r["weight"] for r in runs)
    by_key = np.array([r["spread"] for r in runs])
    size = lambda x: [i for i, f in enumerate(f for y in range(1, row.t) for f in combinations(range(row.t), y)) if len(f) == x]
    return dict(t=row.t, n=row.n, attempts=keys * attempts, counted=counted, error=sqrt(counted * (1 - counted) / (keys * attempts)),
                model=model.mean(), least_key=model.min(), key_error=model.std(ddof=1) / sqrt(keys),
                drop=[max(np.mean([r["raw"][i] for r in runs]) for i in size(x)) for x in range(1, row.t)],
                spread=by_key[:, :, 0].mean(axis=0).max(), worst_key=by_key[:, :, 0].max(), estimate=by_key[:, :, 1].mean(axis=0).max(),
                lowered=by_key[:, :, 2].mean(axis=0).max(), others=[max(x[0] for x in r["spread"]) for r in (low, high)],
                signed=sum(r["signed"] for r in runs), verified=sum(r["verified"] for r in runs), forged=sum(r["forged"] for r in runs))


def show(m):
    print(f"{m['t']} of {m['n']}: {m['attempts']} attempts; p_c counted {m['counted']:.3f} +- {m['error']:.3f}, "
          f"by the model {m['model']:.3f} +- {m['key_error']:.3f}, least key {m['least_key']:.3f}; "
          f"largest drop under raw nonces {max(m['drop']):.5f}")
    print(f"    Spread, log2: mean bound {log2(m['spread']):.1f}, worst key {log2(m['worst_key']):.1f}, other cells 0 and 1023 "
          f"{log2(m['others'][0]):.1f} {log2(m['others'][1]):.1f}, estimate of the rate {log2(m['estimate']):.1f}, "
          f"thresholds times 0.95 {log2(m['lowered']):.1f}; verified {m['verified']} of {m['signed']}, changed message {m['forged']}")
    return abs(m["counted"] - m["model"]) < 3.5 * m["error"] and m["verified"] == m["signed"] and not m["forged"] and m["lowered"] > 2**-9


if __name__ == "__main__":
    with Pool(2) as pool:
        if sys.argv[1:] == ["--all"]:
            found = [measure(row, 8, 512, 400, pool) for row in open_rows()]
            json.dump(found, open("_open_rates.json", "w"), indent=0)
        else:
            found = [measure(row, 4, 256, 100, pool) for row in open_rows() if (row.t, row.n) in ((2, 3), (3, 5))]
    ok = all([show(m) for m in found])
    if len(sys.argv) == 1:
        print("the stored run of all rows")
        ok &= all([show(m) for m in json.load(open("_open_rates.json"))])
    print("pass" if ok else "FAIL")
    sys.exit(not ok)
