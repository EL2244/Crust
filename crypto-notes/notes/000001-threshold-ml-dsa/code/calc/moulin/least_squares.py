#!/usr/bin/env python3
"""How many copies under fresh dithers give the key of unaided Moulin by least squares (security/randomness-moulin-unaided-graupel.md).

Run: python3 least_squares.py          (about five minutes on four cores)
     python3 least_squares.py --long   writes _least_squares.txt, 800 more trials for part 1 (about seven minutes)
Part 1, one nonce, by averaging alone. An observer of the packed w and of z learns y' + c s_2 up to the rounding of Pack (specs/moulin-signing.md, sections 4.3 and 7.3). Corrupt
signers take off their own dithers and roundings, and the fit takes off the nonce, which all copies share. With noise of deviation sigma, n responses
leave each coefficient an error of deviation sigma / sqrt(49 n). One count is the least n at which all 1,536 coefficients round to their values with
chance 90%. Since t is public, A s_1 = t - s_2 needs only 1,280 true values, so the other count asks this of the 1,290 that lie nearest to an integer.
The fit runs once at full size, and many times with all noise 16 times smaller. Each copy is taken to pass the test.
Part 2, a batch of 32, with the scalar v. A copy keeps E and the mask r of each attempt, so differences of v are exact and linear in u = sum g x s*
and Gamma. The mean of the shown responses gives x up to noise, which makes them linear in s and Gamma. The test is that of the specification.
Both parts model the noise and not the messages. Dithers and nonce are normal, w is uniform modulo q, and challenges are uniform among those
that pass the filter. No lattice step follows the estimate.
"""
import platform
import random
import sys
from math import erfc, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.fft import fft, ifft
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import brentq

import _pick
from _moulin import CAPS, CELL, FILTER, P, Q, SETS, TAU, UNIT, VAR, density_constant, dither_width

STEP = Q / 2**14                                   # the step of rd
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)
BATCH, SCALE, TRIALS, SURE = 2048, 16, 200, 1290


def count(deviation, coefficients, chance=0.9):
    k = brentq(lambda k: (1 - erfc(k / sqrt(2))) ** coefficients - chance, 1, 10)
    return (2 * k * deviation) ** 2 / TAU


def surest(estimate):
    """The places of the estimates that lie nearest to a value in the key's range."""
    return np.abs(estimate - np.clip(np.rint(estimate), -4, 4)).argsort(-1)[..., :SURE]


def sure_right(key, error):
    estimate = key + error
    return (np.take_along_axis(np.clip(np.rint(estimate), -4, 4) == key, surest(estimate), -1)).all(-1)


def sure_error(trials=4000):
    """The deviation of the error at which the surest values are all right in 90% of these trials."""
    rng = np.random.default_rng(2)
    key, unit = rng.integers(-4, 5, (trials, 1536)), rng.normal(size=(trials, 1536))
    return brentq(lambda e: sure_right(key, e * unit).mean() - 0.9001, 0.1, 0.3, xtol=1e-4)


def solve(job):
    """Elimination modulo q on the rows of A at the surest values. Tells whether it returns s_1."""
    key, error = job
    rng = np.random.default_rng(3)
    s2, s1, a = np.random.default_rng(key).integers(-4, 5, 1536), rng.integers(-4, 5, 1280), rng.integers(0, Q, (6, 5, 256))
    i, j = np.arange(256)[:, None], np.arange(256)
    matrix = np.block([[np.where(j <= i, 1, -1) * a[r, c][(i - j) % 256] % Q for c in range(5)] for r in range(6)])
    t, estimate = (matrix @ s1 + s2) % Q, s2 + error.ravel()
    rows = surest(estimate)
    m = np.column_stack([matrix[rows], (t - np.clip(np.rint(estimate), -4, 4).astype(np.int64))[rows] % Q])
    for c in range(1280):
        p = c + np.flatnonzero(m[c:, c])[0]
        m[[c, p]] = m[[p, c]]
        m[c, c:] = m[c, c:] * pow(int(m[c, c]), -1, Q) % Q
        factor = m[:, c].copy()
        factor[c] = 0
        m[:, c:] = (m[:, c:] - np.outer(factor, m[c, c:])) % Q
    return bool((m[:1280, -1] == s1 % Q).all())


def noise(name, part, honest):
    """The deviation that the observer cannot take off. Only the second part passes through Pack."""
    each = dither_width(name)[part] ** 2 + 1 / 12 + (STEP**2 / 12 if part else 0)
    return sqrt(honest * each)


def embed(x):
    """Values at one root of each conjugate pair of X^256 + 1."""
    return fft((x[..., :128] + 1j * x[..., 128:]) * TWIST, axis=-1)


def unembed(v):
    x = ifft(v, axis=-1) / TWIST
    return np.concatenate([x.real, x.imag], -1)


def challenges(rng, n):
    out = []
    while sum(map(len, out)) < n:
        c = np.zeros((n, 256))
        np.put_along_axis(c, rng.random((n, 256)).argpartition(TAU, axis=1)[:, :TAU], 2.0 * rng.integers(0, 2, (n, TAU)) - 1, 1)
        v = embed(c)
        out.append(v[(np.abs(v) ** 2).var(1) / 2 <= FILTER + 0.5])
    return np.concatenate(out)[:n]


def sums(job):
    """The sums that least squares reads, over copies of one attempt."""
    seed, key, copies, scale = job
    fixed, rng = np.random.default_rng(key), np.random.default_rng(seed)
    s2 = embed(fixed.integers(-4, 5, (6, 256)).astype(float))
    nonce = fixed.normal(0, sqrt(VAR) / (2 * SETS["small"]["g"][1]), (6, 256))
    total = [0, 0, 0, 0]
    for start in range(0, copies, BATCH):
        n = min(BATCH, copies - start)
        c, w = challenges(rng, n), rng.integers(0, Q, (n, 6, 256))
        rounding = ((w << 15) + Q) // (2 * Q) * STEP - w
        lifted = nonce + rng.normal(0, dither_width("small")[1] / scale, (n, 6, 256))
        z = embed((np.rint(lifted) if scale == 1 else lifted) + rounding / scale) + c[:, None] * s2
        for i, x in enumerate(((np.conj(c)[:, None] * z).sum(0), z.sum(0), c.sum(0), (np.abs(c) ** 2).sum(0))):
            total[i] = total[i] + x
    return copies, total


def errors(key, parts):
    n, (cz, z, c, cc) = sum(p[0] for p in parts), [sum(p[1][i] for p in parts) for i in range(4)]
    estimate = unembed((cz - np.conj(c) * z / n) / (cc - np.abs(c) ** 2 / n))
    return estimate - np.random.default_rng(key).integers(-4, 5, (6, 256))


def steady(name, share=0.99):
    """The chance over E and the mask that a copied attempt passes for this share of challenges, for a normal theta at the mean key."""
    g1, g2 = SETS[name]["g"]
    spread = sqrt(4 * TAU * (g1 * g1 * 1280 + g2 * g2 * 1536) * 20 / 3 / VAR)
    room = brentq(lambda k: erfc(k / sqrt(2)) / 2 - (1 - share), 0, 10) * spread + spread**2 / 2
    lo, hi = (x / UNIT for x in SETS[name]["window"])
    at = np.linspace(0, CELL / UNIT, 201)
    return density_constant() * np.mean(np.exp(-(lo + at + room)) - np.exp(-(hi - (CELL / UNIT - at) - room)))


def further(i):
    """One more trial of part 1: the largest error, the number of wrong values and the sum of squares."""
    small = round(count(sqrt(noise("small", 1, 1) ** 2 - 1 / 12) / SCALE, 1536))
    e = errors(90000 + i, [sums((50000 + i, 90000 + i, small, SCALE))])
    return np.abs(e).max(), (np.abs(e) > 0.5).sum(), (e * e).sum()


def on_gamma(p):
    """The weights on Gamma_0 to Gamma_127 in the inner product of p with the self-conjugate Gamma."""
    return np.concatenate([p[..., :1], p[..., 1:128] - p[..., :128:-1]], -1)


def batch(job):
    """The nonces that pass at least once, and the least number of copies, in steps of ten, at which the surest values of s_2 are right."""
    seed, honest, fresh_mask, most = job
    rng, coins, g = np.random.default_rng(seed), random.Random(seed), np.repeat(SETS["small"]["g"], (5, 6))[:, None]
    while True:
        s = rng.integers(-4, 5, (11, 256))
        gamma = np.rint(unembed((g * g * np.abs(embed(s)) ** 2).sum(0)))
        if gamma[0] <= 25 * CAPS[0] and (gamma[1:128] ** 2).sum() <= 625 * CAPS[1]:
            break
    width, seen = np.repeat([noise("small", 0, honest), noise("small", 1, honest)], (5, 6))[:, None], []
    for _ in range(32):
        x, c = np.rint(rng.normal(0, sqrt(VAR), (11, 256))), challenges(rng, most)
        u = np.rint(unembed((g * embed(x) * np.conj(embed(s))).sum(0)))
        form = -12 * (np.rint(unembed(c)) @ u + np.rint(unembed(np.abs(c) ** 2)) @ gamma)
        e, masks = _pick.noise(coins.getrandbits), [coins.randrange(P) for _ in range(most if fresh_mask else 1)]
        v = [(int(t) + e + masks[k % len(masks)]) % P for k, t in enumerate(form)]
        passed = np.array([_pick.admits(v[k], masks[k % len(masks)] // CELL, SETS["small"]["window"]) for k in range(most)])
        shown = embed(x / (2 * g) + rng.normal(size=(most, 11, 256)) * width) + c[:, None] * embed(s)
        seen.append((c, np.array([(w - v[0] + P // 2) % P - P // 2 for w in v]) / -12, passed, shown))
    for copies in range(120, most + 1, 10):        # the observer reads c, v and the responses of the copies that pass
        rows, values = [], []
        for c, d, passed, shown in seen:
            use = passed[:copies]
            if use.any():
                c, z = c[:copies], shown[:copies][use].mean(0)
                row = np.concatenate([unembed(2 * g * g * z * np.conj(c)[:, None]).reshape(copies, -1),
                                      on_gamma(unembed(np.abs(c) ** 2 - 2 * c * np.conj(c[use].mean(0))))], 1)
                rows.append((row - row.mean(0)) * sqrt(use.sum()))
                values.append((d[:copies] - d[:copies].mean()) * sqrt(use.sum()))
        if (copies - 1) * len(rows) > 2816 + 128:
            a = np.concatenate(rows)
            size = np.sqrt((a * a).sum(0))
            a /= size
            fit = cho_solve(cho_factor(a.T @ a), a.T @ np.concatenate(values)) / size
            if sure_right(s[5:].ravel(), fit[1280:2816] - s[5:].ravel()):
                return len(rows), copies
    return len(rows), None


if __name__ == "__main__":
    stored = Path(__file__).with_name("_least_squares.txt")
    if "--long" in sys.argv:
        with Pool() as pool:
            stored.write_text("# python3 least_squares.py --long\n" + "".join("%.6f %d %.6f\n" % r for r in pool.map(further, range(800), 4)))
        sys.exit()
    rng = np.random.default_rng(1)
    a, b = rng.integers(-4, 5, (2, 256)).astype(float)
    full = np.convolve(a, b)
    assert np.allclose(unembed(embed(a) * embed(b)), full[:256] - np.append(full[256:], 0)), "control: products modulo X^256 + 1"
    sure = sure_error()
    print(f"Part 1. The error must reach {sqrt(1 / (TAU * count(1, 1536))):.4f} for all values and {sure:.3f} for the surest {SURE:,} (4,000 trials on normal errors)")
    for name in ("small", "large"):
        for honest in (1, 17) if name == "small" else (1, 67):
            print(f"{name} set, {honest} honest: deviation {noise(name, 1, honest):,.0f}, "
                  f"2^{log2(count(noise(name, 1, honest), 1536)):.2f} responses for all of s_2, 2^{log2((noise(name, 1, honest) / sure) ** 2 / TAU):.1f} for the surest values; "
                  f"2^{log2(count(noise(name, 0, honest), 1280)):.2f} for s_1 from z alone")
        print(f"{name} set: {steady(name):.2f} of attempts pass for at least 99% of challenges when E and the mask stay")
    deviation = noise("small", 1, 1)
    n = round(count(deviation, 1536))
    small = round(count(sqrt(deviation**2 - 1 / 12) / SCALE, 1536))
    with Pool(4) as pool:
        parts = pool.map(sums, [(100 + i, 7, n // 32 + (i < n % 32), 1) for i in range(32)], 1)
        halves = pool.map(sums, [(1000 + i, 2000 + i // 2, small // 2 + (i % 2) * (small % 2), SCALE) for i in range(2 * TRIALS)], 4)
        few = round(32 * (deviation / sure) ** 2 / TAU / n)
        found = pool.map(solve, [(7, errors(7, parts[:k])) for k in (few, 4)])
        more, again = np.loadtxt(stored), np.array(pool.map(further, range(4)))
        runs = pool.map(batch, [(seed, honest, False, 260) for honest in (1, 17) for seed in range(5)] + [(5, 1, True, 200)], 1)
    for label, some in (("all", parts), ("control, a quarter of the", parts[:8])):
        e, used = errors(7, some), sum(p[0] for p in some)
        print(f"full size, {label} copies ({used:,}): deviation of the error {e.std():.4f} against {deviation / sqrt(TAU * used):.4f}, "
              f"{int((np.abs(e) > 0.5).sum())} of 1,536 coefficients round to another value")
    assert (np.abs(errors(7, parts[:8])) > 0.5).sum() > 20, "control"
    print(f"full size, {sum(p[0] for p in parts[:few]):,} copies: elimination on the surest values gives s_1: {found[0]}; control, an eighth of the copies: {found[1]}")
    assert not found[1], "control"
    right = lambda take: sum(bool((np.abs(errors(2000 + t, halves[2 * t:2 * t + take])) < 0.5).all()) for t in range(TRIALS))
    whole, half = right(2), right(1)
    error = sqrt(0.9 * 0.1 / TRIALS)
    print(f"noise over {SCALE}, {small:,} copies: {whole} of {TRIALS} trials give s_2 ({whole / TRIALS:.3f}, one deviation {error:.3f}); control, half of the copies: {half} of {TRIALS}")
    keys = np.array([np.random.default_rng(2000 + t).integers(-4, 5, 1536) for t in range(TRIALS)])
    print(f"on half of the copies the surest values are all right in {sure_right(keys, np.array([errors(2000 + t, halves[2 * t:2 * t + 1]).ravel() for t in range(TRIALS)])).sum()} of {TRIALS} trials")
    pooled = np.array([errors(2000 + t, halves[2 * t:2 * t + 2]) for t in range(TRIALS)])
    width = sqrt(deviation**2 - 1 / 12) / SCALE / sqrt(TAU * small)
    print(f"over these trials: deviation of the error {pooled.std():.4f} against {width:.4f}; {int((np.abs(pooled) > 0.5).sum())} of {pooled.size:,} "
          f"coefficients round to another value, against a mean of {pooled.size * erfc(0.5 / width / sqrt(2)):.1f}")
    assert abs(whole / TRIALS - 0.9) < 4 * error and half < TRIALS / 20 and abs(pooled.std() / width - 1) < 0.006
    assert platform.machine() != "x86_64" or np.allclose(more[:4], again, atol=1e-5), "the stored trials are repeated"      # they were drawn on x86-64
    good, total = whole + int((more[:, 0] < 0.5).sum()), TRIALS + len(more)
    print(f"with the {len(more)} stored trials: {good} of {total:,} give s_2 ({good / total:.3f}, one deviation {sqrt(0.09 / total):.3f}); on the stored ones the deviation is "
          f"{sqrt(more[:, 2].mean() / 1536):.4f}, and {int(more[:, 1].sum())} values are wrong against a mean of {1536 * len(more) * erfc(0.5 / width / sqrt(2)):.1f}")
    for label, some in (("Part 2. One honest signer", runs[:5]), ("17 honest signers", runs[5:10]), ("control, a fresh mask in each copy, up to 200 copies", runs[10:])):
        print(label + ": " + "; ".join(f"{n} nonces pass, " + (f"{k} copies give the surest values" if k else "no count gives them") for n, k in some))
    assert runs[10][1] is None, "control"
