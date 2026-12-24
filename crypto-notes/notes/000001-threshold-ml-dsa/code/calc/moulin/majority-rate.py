#!/usr/bin/env python3
"""The chance that one honest attempt of majority Moulin gives a signature, by the size of the group.

Run: python3 majority-rate.py        (a few minutes)
It serves section 13 of specs/moulin-majority.md, the forms that round in the same way (packed, helped, three rounds)
and the rate and the count of products in section 5 of tour.md. The form is that of sections 7.2 and 8 of the specification:
2f + 1 parties add a part of the dither, 2f + 2 roundings enter the nonce, and w is rounded once.
Keys, hashes, offsets, hints and encodings are real, and the package cryptography verifies each signature. Nonces and
summed dithers are ideal: normal draws of the nominal variance. Keys pass the key test, and the range test is left out.
The estimate is that of rates.py: the exact rate of the test, times the normal tail of z, times the mean chance that at
most 55 hints are needed over a fresh y'. All attempts serve the estimate at every f, since only the widths of y and y' read f.
The first and the last size have the narrowest and the widest dithers. The direct count takes a sixth of the keys for each
size. It must agree with the estimate at each size, and among the attempts that pass the test the share that signs must
agree with the estimated chance on hints, which is the factor that the simulation gives.
"""
import random
from math import isqrt, sqrt
from multiprocessing import Pool

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _majority_model as model
import counts
from _mldsa import *
from _pick import *
from _moulin import *
from rates import hint_counts, new_key

KEYS, PER_KEY = 1200, 50
SET = SETS["small"]
SIZES = ((3, 5), (7, 10), (17, 25), (67, 100), (86, 128), (123, 128))


def part(draws, last, f):
    """The variance of one party's dither over P^2, by the rule of section 7.2."""
    square = -(-(sum(a * a for a in CHAIN[:draws]) + last * last) // (f + 1))
    n = max(n for n in range(1, 21) if square >= sum(a * a for a in CHAIN[:n]))
    rest = square - sum(a * a for a in CHAIN[:n])
    step = 1 << max((rest.bit_length() + 1) // 2 - 10, 0)
    root = isqrt(rest - 1) + 1 if rest else 0
    return float(chain_variance(n, -(-root // step) * step) / P**2)


def summed(f):
    """The variances of all 2f + 1 dithers, on both parts of the nonce."""
    return tuple((2 * f + 1) * part(*d, f) for d in SET["dither"])


def width(dithers, roundings):
    return tuple(sqrt(VAR / (4 * g * g) + d + roundings / 12) for g, d in zip(SET["g"], dithers))


WHOLE = tuple(e * e for e in dither_width("small"))
FORMS = {t: width(summed((t - 1) // 2), 2 * ((t - 1) // 2) + 2) for t, _ in SIZES}
FORMS["one dither"], FORMS["whole dithers"] = width(WHOLE, 1), width([17 * d for d in WHOLE], 18)
PAIR = widths("small", 2)


def one_key(seed):
    size = SIZES[seed % len(SIZES)][0]
    f = (size - 1) // 2
    rng, coins = np.random.default_rng(seed), random.Random(seed)
    key, turns = new_key(rng, SET)
    rho = rng.bytes(32)
    a = expand_a(rho)
    matrix, offsets = Matrix(a), Offsets(a)
    t1, t0 = power2round((matrix.times(key[:1280]) + key[1280:]) % Q)
    pk = rho + pack(t1, 10)
    verifier = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    t0_turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)]).astype(np.float64)
    turns = turns.astype(np.float64)
    g, d = (np.repeat(x, (1280, 1536)) for x in (SET["g"], summed(f)))
    x = np.rint(rng.normal(0, sqrt(VAR), (PER_KEY, 2816))).astype(np.int64)
    y = np.rint(x * (1 - 1 / P) / (2 * g) + rng.normal(0, 1, x.shape) * np.sqrt(d + (2 * f + 1) / 12)).astype(np.int64)
    w = (matrix.times(y[:, :1280].T).T + y[:, 1280:]) % Q
    one, two = rng.integers(0, Q, (2, *w.shape))
    in_parts = (rd(one) + rd(two) + rd((w - one - two) % Q)) % 2**14
    fits, out = {name: 0.0 for name in [*FORMS, "pair"]}, dict(signed=0, refused=0, changed=0, passed=0, fit=0.0, bare=0.0)

    def gap(i, chosen):
        k, w1, _, c, _ = chosen
        base = w[i] + (t0_turns @ c).astype(np.int64) + offsets.product(k)
        return base, centre(base - w1 * 2 * GAMMA2, Q)

    for i in range(PER_KEY):
        message = rng.bytes(16)
        mu = message_representative(pk, message)
        if other := pick(mu, in_parts[i], offsets):
            fits["pair"] += hint_counts(gap(i, other)[1], PAIR[1])[:OMEGA_HINTS + 1].sum() / PER_KEY
        if (chosen := pick(mu, rd(w[i]), offsets)) is None:
            continue
        k, w1, c_tilde, c, _ = chosen
        base, distance = gap(i, chosen)
        fit = {name: hint_counts(distance, deviation)[:OMEGA_HINTS + 1].sum() for name, (_, deviation) in FORMS.items()}
        for name in fit:
            fits[name] += fit[name] / PER_KEY
        cs = (turns @ c).astype(np.int64)
        masks = [r for r in (coins.getrandbits(44), coins.getrandbits(44)) if r < P]
        theta = -12 * int((g * x[i] * cs).sum() + (g * g * cs * cs).sum())
        if not (masks and admits((theta + noise(coins.getrandbits) + masks[0]) % P, masks[0] >> 37, SET["window"])):
            continue
        bare = centre(w[i] + offsets.product(k) - w1 * 2 * GAMMA2, Q)
        out["passed"] += 1
        out["fit"] += fit[size]
        out["bare"] += hint_counts(bare, FORMS[size][1])[:OMEGA_HINTS + 1].sum()
        z = y[i, :1280] + cs[:1280] + offsets.vector(k)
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
    return fits, out


if __name__ == "__main__":
    doses = {f: [s / e for s, e in zip(summed(f), WHOLE)] for f in range(1, 64)}
    low, high = ((SIZES[end][0] - 1) // 2 for end in (0, -1))
    assert all((low, high) == tuple(end(doses, key=lambda f: doses[f][j]) for end in (min, max)) for j in (0, 1))
    print(f"all 2f + 1 dithers over one whole dither, in variance, for f up to 63: least at f = {low} and largest at f = {high} "
          f"in both parts, {doses[low][1]:.3f} and {doses[high][1]:.3f} on y'")
    with Pool() as pool:
        runs = pool.map(one_key, range(KEYS))
    ahead = (1 - VOID) * test_rate("small")

    def estimate(name, deviation):
        per_key = ahead * response_fits(deviation) * np.array([fits[name] for fits, _ in runs])
        return per_key.mean(), per_key.std(ddof=1) / sqrt(KEYS)

    print(f"{KEYS} keys of {PER_KEY} attempts; the test accepts {test_rate('small'):.4f}, and {100 * VOID:.2f}% of attempts are void")
    rates = {}
    for j, (t, n) in enumerate(SIZES):
        rates[t], error = estimate(t, FORMS[t][0])
        own = [out for _, out in runs[j::len(SIZES)]]
        count, tries = sum(out["signed"] for out in own), PER_KEY * len(own)
        spread = sqrt(rates[t] * (1 - rates[t]) / tries)
        assert abs(count / tries - rates[t]) < 4 * spread
        print(f"{t} of {n}, f = {(t - 1) // 2}: width of y' {FORMS[t][1]:,.0f}; p = {rates[t]:.4f} (one deviation {error:.4f}); "
              f"direct count {count:,} of {tries:,}, {count / tries:.3f} (one deviation {spread:.3f})")
    signed, passed, fit, bare = (sum(out[label] for _, out in runs) for label in ("signed", "passed", "fit", "bare"))
    tries, miss = KEYS * PER_KEY, 1 - signed / passed
    assert not any(out["refused"] or out["changed"] for _, out in runs)
    print(f"the stock verifier accepted all {signed:,} signatures, {signed / tries:.4f} of attempts "
          f"(one deviation {sqrt(0.25 / tries):.4f}), and refused each with one bit changed")
    assert abs(passed / tries - ahead) < 4 * sqrt(0.25 / tries)
    print(f"{passed:,} attempts passed the test, {passed / tries:.4f} (one deviation {sqrt(0.25 / tries):.4f}), where the exact rates give {ahead:.4f}")
    spread = sqrt(miss * (1 - miss) / passed)
    assert abs(signed - fit) / passed < 4 * spread < abs(signed - bare) / passed
    print(f"of these {signed / passed:.4f} signed (one deviation {spread:.4f}), where the estimate gives {fit / passed:.4f}")
    print(f"control, an estimate that leaves out c t0: it gives {bare / passed:.4f}, and this check refuses it")
    least, most = min(rates.values()), max(rates.values())
    assert round(least, 3) == round(most, 3) == model.STANDARD
    print(f"p lies between {least:.4f} and {most:.4f}, and the counts of _majority_model.py take {model.STANDARD:.3f}")
    ideal, error = estimate("one dither", FORMS["one dither"][0])
    print(f"one whole dither and one rounding, as on an ideal engine: p = {ideal:.4f} (one deviation {error:.4f})")
    pair, error = estimate("pair", PAIR[0])
    assert abs(pair - 1 / ATTEMPTS["small", 2]) < 4 * error + 5e-4
    print(f"two whole dithers and w rounded in three parts, as in the first row of rates.py: p = {pair:.4f} (one deviation {error:.4f})")
    whole, error = estimate("whole dithers", FORMS["whole dithers"][0])
    assert round(whole, 3) != model.STANDARD
    print(f"control, a whole dither at each of 17 parties: p falls to {whole:.4f} (one deviation {error:.4f})")
    products = counts.SIGNS + counts.FIELD_PRODUCTS + counts.BIT_PRODUCTS
    print(f"products with no MACs: {products:,} an attempt; for a signature {round(products / ideal, -2):,.0f} on an ideal engine, "
          f"{round(products / rates[17], -2):,.0f} at 17 of 25, and {round(products * ATTEMPTS['small', 17], -2):,.0f} at the "
          f"{ATTEMPTS['small', 17]} attempts that _moulin.py lists and rates.py checks for 17 unaided signers")
