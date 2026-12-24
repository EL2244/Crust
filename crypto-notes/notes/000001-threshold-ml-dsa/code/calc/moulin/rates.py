#!/usr/bin/env python3
"""The chance that one honest attempt gives a signature, by simulation on ideal nonces.

Run: python3 rates.py        (a few minutes; add --figure to print the data of the figure on offsets)
Keys, hashes, offsets, hints and encodings are real, and the package cryptography verifies each signature.
The estimate multiplies the exact rate of the test, the normal tail of z and the mean chance that at most 55 hints
are needed, which is computed for each attempt over a fresh y'. The direct count of signatures must agree with it.
"""
import json
import random
import sys
from math import sqrt
from multiprocessing import Pool

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa
from scipy import special

from _mldsa import *
from _pick import *
from _moulin import *

PER_KEY = 100
ROOTS = np.exp(2j * np.pi * np.arange(128) / 128)[:, None]
SQUARES = {x * x % 43 for x in range(1, 43)}
H44 = np.array([[1 if a == b or a == 0 else -1 if b == 0 else 1 if (b - a) % 43 in SQUARES else -1 for b in range(44)] for a in range(44)])
H256 = np.array([[1 - 2 * (bin(i & j).count("1") & 1) for j in range(256)] for i in range(256)])


def new_key(rng, s):
    half = lambda w, n: (2 * rng.integers(0, 2, (n, len(w))) - 1) @ np.array(w) // 2
    while True:
        key = rng.integers(-4, 5, 2816) if s["key"] == "standard" else np.concatenate([half((1, 2, 4, 8, 15), 1280), half((1, 1, 2, 2), 1536)])
        turns = [rotations(key[i:i + 256]) for i in range(0, 2816, 256)]
        gamma = sum((1 if i < 5 else (s["g"][1] // s["g"][0]) ** 2) * (m.T @ m[:, 0]) for i, m in enumerate(turns))[:128]
        if gamma[0] <= s["caps"][0] and (gamma[1:] ** 2).sum() <= s["caps"][1]:
            return key, np.concatenate(turns)


def block(rng):
    signs, ones = 2 * rng.integers(0, 2, (11264, 14)) - 1, rng.integers(0, 2, (11264, 7)).sum(1)
    entries = (signs @ np.array(WT) + signs @ np.array(WT2) * ones) // 2
    return ((H44 @ entries.reshape(44, 256) @ H256).reshape(-1) * (2 * rng.integers(0, 2, 11264) - 1)).reshape(4, 2816)


def hint_counts(distance, width):
    """The distribution of the number of hints, for independent normal y' + c s_2 of the given width."""
    p = 0.5 * special.erfc((GAMMA2 - np.abs(distance)) / width / sqrt(2))
    p = p[p > 1e-10]
    return np.fft.fft(np.prod(1 - p + p * ROOTS, axis=1)).real / 128


def one_key(job):
    name, signers, mode, seed = job
    s, rng, coins = SETS[name], np.random.default_rng(seed), random.Random(seed)
    key, turns = new_key(rng, s)
    rho = rng.bytes(32)
    a = expand_a(rho)
    matrix, offsets = Matrix(a), Offsets(a)
    t1, t0 = power2round((matrix.times(key[:1280]) + key[1280:]) % Q)
    pk = rho + pack(t1, 10)
    verifier = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    t0_turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)]).astype(np.float64)
    turns = turns.astype(np.float64)
    g, e = (np.repeat(x, (1280, 1536)) for x in (s["g"], dither_width(name)))
    x = np.concatenate([block(rng) for _ in range(PER_KEY // 4)]) if mode == "exact nonce" else np.rint(rng.normal(0, sqrt(VAR), (PER_KEY, 2816))).astype(np.int64)
    y = np.rint(x * (1 - 1 / P) / (2 * g) + rng.normal(0, 1, x.shape) * np.sqrt(signers * e * e + signers / 12)).astype(np.int64)
    w = (matrix.times(y[:, :1280].T).T + y[:, 1280:]) % Q
    rest, w14 = w.copy(), np.zeros_like(w)
    for j in range(signers):          # the parts of w are uniform given their sum, and each is rounded apart
        part = rng.integers(0, Q, w.shape)
        rest = (rest - part) % Q
        w14 += rng.integers(0, 2**14, w.shape) if mode == "false part" and j == 0 else rd(part)
    w14 = (w14 + rd(rest)) % 2**14
    width, out = widths(name, signers)[1], dict(signed=0, refused=0, changed=0, filtered=0, fits=[], counts=np.zeros(128))
    assert (offsets.scores(w14[0]) == offsets.scores(w14[0], native=False)).all()
    for i in range(PER_KEY):
        message = rng.bytes(16)
        mu = message_representative(pk, message)
        chosen = (None, *challenge(mu, w14[i])) if mode == "no offset" else pick(mu, w14[i], offsets)
        if chosen is None:
            out["fits"].append(0.0)
            continue
        k, w1, c_tilde, c, auto = chosen
        passes = (auto[1:] ** 2).sum() <= FILTER
        out["filtered"] += passes
        cs, ct0 = (turns @ c).astype(np.int64), (t0_turns @ c).astype(np.int64)
        base = w[i] + ct0 + (0 if k is None else offsets.product(k))
        counts = hint_counts(centre(base - w1 * 2 * GAMMA2, Q), width)
        out["counts"] += counts
        out["fits"].append(counts[:OMEGA_HINTS + 1].sum() * passes)
        masks = [r for r in (coins.getrandbits(44), coins.getrandbits(44)) if r < P]
        theta = -12 * int((g * x[i] * cs).sum() + (g * g * cs * cs).sum())
        if not (passes and masks and admits((theta + noise(coins.getrandbits) + masks[0]) % P, masks[0] >> 37, s["window"])):
            continue
        z = y[i, :1280] + cs[:1280] + (0 if k is None else offsets.vector(k))
        hints = decompose((base - y[i, 1280:] - cs[1280:]) % Q)[0] != w1
        if hints.sum() > OMEGA_HINTS or np.abs(z).max() >= GAMMA1 - BETA:
            continue
        signature = encode_signature(c_tilde, z, hints)
        for label, candidate in (("signed", signature), ("changed", signature[:100] + bytes([signature[100] ^ 1]) + signature[101:])):
            try:
                verifier.verify(candidate, message)
                out[label] += 1
            except InvalidSignature:
                out["refused"] += label == "signed"
    return out


def cell(pool, name, signers, keys, mode=""):
    runs = pool.map(one_key, [(name, signers, mode, 1000 * signers + 100000 * list(SETS).index(name) + i) for i in range(keys)])
    n, fits = keys * PER_KEY, np.concatenate([r["fits"] for r in runs])
    fixed = (1 - VOID) * test_rate(name) * response_fits(widths(name, signers)[0])
    per_key = fits.reshape(keys, -1).mean(1)
    total = lambda label: sum(r[label] for r in runs)
    return dict(p=fixed * fits.mean(), error=fixed * per_key.std(ddof=1) / sqrt(keys), direct=total("signed") / n, n=n,
                refused=total("refused"), changed=total("changed"), signed=total("signed"), filtered=total("filtered") / n,
                counts=total("counts") / n)


if __name__ == "__main__":
    with Pool() as pool:
        steered, plain = cell(pool, "small", 17, 24), cell(pool, "small", 17, 24, "no offset")
        if "--figure" in sys.argv:
            print(json.dumps({k: [round(max(x, 0), 5) for x in v["counts"][20:95]] for k, v in (("none", plain), ("best", steered))} | {"first": 20}))
            sys.exit()
        signed = 0
        for (name, signers), attempts in ATTEMPTS.items():
            r = steered if (name, signers) == ("small", 17) else cell(pool, name, signers, 16)
            assert abs(r["p"] - 1 / attempts) < 4 * r["error"] + 5e-4, (name, signers, r["p"], r["error"])
            assert abs(r["direct"] - r["p"]) < 4 * sqrt(r["p"] * (1 - r["p"]) / r["n"]) and r["refused"] == r["changed"] == 0
            signed += r["signed"]
            print(f"{name}, {signers} signers: p = {r['p']:.3f} (one deviation {r['error']:.3f}), listed {1 / attempts:.3f} "
                  f"or {attempts:.2f} attempts; direct count {r['direct']:.2f}")
        print(f"the stock verifier accepted all {signed} signatures and refused each with one bit changed")
        for label, r in (("no offset", plain), ("best offset", steered)):
            print(f"17 signers, {label}: mean hints {r['counts'] @ np.arange(128):.1f}, at most 55 in {100 * r['counts'][:56].sum():.0f}%, "
                  f"p = {r['p']:.2f}")
        print(f"a challenge passes the filter with chance {plain['filtered']:.2f}")
        exact, false = cell(pool, "small", 17, 16, "exact nonce"), cell(pool, "small", 17, 4, "false part")
        assert abs(exact["direct"] - steered["p"]) < 4 * sqrt(0.25 / exact["n"]) and false["signed"] == 0
        print(f"control, nonces from signs and the Hadamard mix: direct count {exact['direct']:.2f}")
        print(f"plant, one party's part of w is false: {false['signed']} of {false['n']} attempts sign")
