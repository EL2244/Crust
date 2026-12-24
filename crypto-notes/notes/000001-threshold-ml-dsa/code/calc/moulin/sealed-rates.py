#!/usr/bin/env python3
"""Sealed attempts with one number: the chance that the tests pass, the share of released responses that sign, and their product, the chance that an
attempt signs (ideas/test-hidden/sealed-scalar.md). variants/sealed_scalar_costs.py reads these figures.

Run: python3 sealed-rates.py   (about ten minutes)
Nonces and dithers are ideal: rounded normal vectors at the widths of the parameters. Shares, pads and MACs are left out, since they cancel in an honest
run. Keys, hashes, Pick on the sum of the rounded commitments, the test of each dealer, the short modulus, Lifts, hints and encodings are real, and the
package cryptography verifies each signature. The estimate multiplies three chances: at most 55 hints, which is computed for each attempt over a fresh
second part of the response, the bound on z, and a search that does not run out. Its deviation is taken over keys. The direct count must agree with it.
"""
import random
from math import sqrt
from multiprocessing import Pool

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa import *
from _moulin import *
from _pick import *
from _sealed import GAMMA_CAPS, PROFILES, deviations, lifts, past_cheapest, read
from rates import hint_counts

KEYS, PER_KEY = (250, 250, 1000, 1000), 80
COUNTS = ("ended", "tests", "passed", "released", "signed", "refused", "changed", "lost", "wrong", "trials")


def turns_of(v):
    return np.concatenate([rotations(v[i:i + 256]) for i in range(0, len(v), 256)])


def new_part(rng, name):
    while True:
        part = rng.integers(-4, 5, 2816)
        gamma = sum(SETS[name]["g"][i >= 1280] ** 2 * (rotations(part[i:i + 256]).T @ part[i:i + 256]) for i in range(0, 2816, 256))[:128]
        if gamma[0] <= GAMMA_CAPS[name][0] and (gamma[1:] ** 2).sum() <= GAMMA_CAPS[name][1]:
            return part


def one_key(job):
    number, mode, seed = job
    (_, dealers, name, m), rng, coins = PROFILES[number], np.random.default_rng([number, seed]), random.Random(1000 * seed + number)
    parts = [new_part(rng, name) for _ in range(dealers)]
    rho = rng.bytes(32)
    a = expand_a(rho)
    matrix, offsets = Matrix(a), Offsets(a)
    image = lambda v: (matrix.times(v[..., :1280].T).T + v[..., 1280:]) % Q
    t1, t0 = power2round(image(sum(parts)))
    pk = rho + pack(t1, 10)
    verifier = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    turns, low, high = [turns_of(s).astype(np.float64) for s in parts], turns_of(t0).astype(np.float64), turns_of(t1 << 13).astype(np.float64)
    first_row = np.concatenate([rotations(a[0, j]) for j in range(5)], axis=1) * m % Q
    g, e = (np.repeat(x, (1280, 1536)) for x in (SETS[name]["g"], dither_width(name)))
    x = [np.rint(rng.normal(0, sqrt(VAR), (PER_KEY, 2816))).astype(np.int64) for _ in parts]
    y = [np.rint(v * (1 - 1 / P) / (2 * g) + rng.normal(0, 1, v.shape) * e).astype(np.int64) for v in x]
    w = [image(v) for v in y]
    w14, w = sum(rd(v) for v in w) % 2**14, sum(w) % Q
    if mode == "false commitment":
        w14 = rng.integers(0, 2**14, w14.shape)
    width, out = deviations(dealers, name)[1], dict.fromkeys(COUNTS, 0) | dict(fits=[], best=[])
    for i in range(PER_KEY):
        message = rng.bytes(16)
        mu = message_representative(pk, message)
        chosen = pick(mu, w14[i], offsets)
        if chosen is None:
            out["ended"] += 1
            continue
        k, w1, c_tilde, c, _ = chosen
        distance = centre(w[i] + (low @ c).astype(np.int64) + offsets.product(k) - w1 * 2 * GAMMA2, Q)
        out["fits"].append(hint_counts(distance, width)[:OMEGA_HINTS + 1].sum())
        if mode == "one dealer fewer":
            out["best"].append(hint_counts(distance, deviations(dealers - 1, name)[1])[:OMEGA_HINTS + 1].sum())
        shifts, passed = [(s @ c).astype(np.int64) for s in turns], 0
        for v, cs in zip(x, shifts):
            theta, r = -12 * int((g * v[i] * cs).sum() + (g * g * cs * cs).sum()), coins.randrange(P)
            passed += admits((theta + noise(coins.getrandbits) + r) % P, r >> 37, SETS[name]["window"])
        out["tests"] += dealers
        out["passed"] += passed
        if passed < dealers:
            continue
        out["released"] += 1
        true = sum(v[i, :1280] + cs[:1280] for v, cs in zip(y, shifts))
        short, ct1 = read(true, m), (high @ c).astype(np.int64)
        sign = np.where(short <= 0, 1, -1)
        seen = (matrix.times(short + offsets.vector(k)) - ct1) % Q
        fits = lambda s: (decompose((seen[:256] + first_row[:, s] @ sign[list(s)]) % Q)[0] != w1[:256]).sum() < 128
        places, trials = lifts(short, m, fits)
        if places is None:
            out["lost"] += 1
            continue
        out["trials"] += trials
        z = short + offsets.vector(k)
        z[list(places)] += m * sign[list(places)]
        out["wrong"] += (z != true + offsets.vector(k)).any()
        hints = decompose((matrix.times(z) - ct1) % Q if places else seen)[0] != w1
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


def cell(pool, number, keys, mode=""):
    runs = pool.map(one_key, [(number, mode, seed) for seed in range(keys)])
    _, dealers, name, m = PROFILES[number]
    width = deviations(dealers, name)[0]
    rest, per_key = response_fits(width) * (1 - past_cheapest(width, m)), np.array([np.mean(r["fits"]) for r in runs])
    return {k: sum(r[k] for r in runs) for k in COUNTS} | dict(share=rest * per_key.mean(), error=rest * per_key.std(ddof=1) / sqrt(keys), spread=rest * per_key.std(ddof=1),
                                                               best=rest * np.mean([x for r in runs for x in r["best"]] or [0]))


if __name__ == "__main__":
    near = lambda count, of, p, error=0.0: abs(count / of - p) < 4 * sqrt(p * (1 - p) / of + error * error)
    print(f"{PER_KEY} attempts on each key; keys in the four rows: " + ", ".join(f"{k:,}" for k in KEYS))
    with Pool() as pool:
        rows = [cell(pool, number, keys) for number, keys in enumerate(KEYS)]
        for (label, dealers, name, m), r in zip(PROFILES, rows):
            test, counted = test_rate(name), r["signed"] / r["released"]
            assert near(r["passed"], r["tests"], test) and near(r["signed"], r["released"], r["share"], r["error"]) and r["refused"] == r["changed"] == r["wrong"] == 0
            print(f"{label}: all tests pass with {test ** dealers:.4f}, responses sign with {r['share']:.4f} (one deviation {r['error']:.4f}), an attempt signs with {test ** dealers * r['share']:.4f}")
            print(f"   one test {test:.4f}, counted {r['passed'] / r['tests']:.4f} in {r['tests']:,}; responses counted {r['signed']:,} of {r['released']:,}, {counted:.4f} "
                  f"(one deviation {sqrt(counted * (1 - counted) / r['released']):.4f}); from key to key the share deviates by {r['spread']:.3f} on {PER_KEY} attempts")
            print(f"   Pick ended {r['ended']} attempts; Lifts ran out {r['lost']} times, lifted wrongly {r['wrong']} times and took {r['trials'] / (r['released'] - r['lost']):.2f} trials in the mean")
        print(f"the stock verifier accepted all {sum(r['signed'] for r in rows):,} signatures and refused each with one bit changed")
        fewer, false = cell(pool, 3, 40, "one dealer fewer"), [one_key((0, "false commitment", 0))]
        assert not near(fewer["signed"], fewer["released"], fewer["best"]) and false[0]["signed"] == 0 and false[0]["lost"] == false[0]["released"] > 0
        print(f"plant, three dealers under the noise of two: the estimate gives {fewer['best']:.2f}, and {fewer['signed']} of {fewer['released']} responses sign")
        print(f"plant, a false commitment: Lifts runs out on {false[0]['lost']} of {false[0]['released']} responses")
