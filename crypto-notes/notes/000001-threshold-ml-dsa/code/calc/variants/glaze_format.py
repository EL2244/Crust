#!/usr/bin/env python3
"""The format share and the hint share of Glaze on the rows of Table 3 of proofs/glaze.md, by simulation. glaze_format_87.py runs it on the rows for ML-DSA-87,
and glaze_format_65_finer.py on those for ML-DSA-65 with cells of 11 bits.
Run: python3 glaze_format.py [KEYS ATTEMPTS]   (from code/calc/variants; needs numpy and numba; about ten minutes on four cores)

The experiment is formatShare of Statement/Signing.lean in lean/Glaze/Game and lean/Ml87/Glaze/Game under the printed rules of steering: one uniform image
for each signer, fresh challenges, and independent normal noise, over which the count of hints is summed exactly. As in that definition, the factor for long
coefficients is one less their expected number. This is a union bound. The last column takes the exact product over the coefficients in its place,
which gives the chance that the format passes, up to 0.004 more. Two limits: the noise is
normal on the reals, and the keys are synthetic (uniform columns and t0, a normal s less the rests). The controls steer no offset and take the
first admissible challenge, or centre the cells for no signer, and must give a smaller share. The deviation over keys holds the noise of a finite
number of attempts, which is printed beside it. The row with the least share runs again on five times as many keys with twice as many attempts.
"""
import os
import sys
from math import comb, erfc, isqrt, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit

Q, G2 = 8380417, 261888
# T, N, the signers, the two total deviations, the variance of a piece, of the dealer's noise on a recentred row, and the two deviations of the key
ROWS65 = [(t, n, t, d1, d2, a, a0, 7.2, 1.475) for t, n, d1, d2, a, a0 in [
    (5, 7, 115000, 20250, 3.703, 0), (6, 9, 117500, 20750, 4.836, 0), (7, 10, 120000, 21250, 5.026, 0),
    (8, 12, 122500, 22000, 6.701, 0), (9, 13, 125000, 22500, 6.746, 0), (11, 15, 127500, 23500, 6.828, 0),
    (13, 19, 132500, 24250, 10.17, 100), (14, 20, 132500, 24750, 10.21, 100), (8, 8, 115000, 20500, 1, 0),
    (12, 12, 122500, 22000, 1, 0), (16, 16, 127500, 23250, 1, 0), (20, 20, 130000, 24500, 1, 0)]]
ROWS87 = [(17, 25, 17, 120000, 22750, 13.63, 100, 1, .663), (13, 19, 13, 112500, 21250, 10.17, 100, 1, .663),
          (17, 25, 25, 107500, 20250, 13.63, 100, 1, .663), (13, 19, 19, 105000, 19500, 10.17, 100, 1, .663),
          (17, 25, 17, 120000, 23750, 13.63, 100, 1, 1), (13, 19, 13, 115000, 22750, 10.17, 100, 1, 1),
          (5, 7, 5, 105000, 19250, 3.703, 0, 1, .663), (5, 7, 6, 105000, 18500, 3.703, 0, 1, .663),
          (5, 7, 7, 105000, 18250, 3.703, 0, 1, .663), (5, 5, 5, 105000, 18500, 1, 0, 1, .663),
          (8, 8, 8, 105000, 19000, 1, 0, 1, .663), (17, 17, 17, 110000, 20750, 1, 0, 1, .663)]
FINER65 = [(t, n, s, d1, d2, a, a0, 7.2, 1.475) for t, n, s, d1, d2, a, a0 in [
    (17, 25, 18, 132500, 24000, 13.63, 100), (13, 19, 13, 130000, 23500, 10.17, 100), (17, 25, 25, 122500, 22000, 13.63, 100),
    (13, 19, 19, 120000, 21250, 10.17, 100), (5, 7, 5, 120000, 21000, 3.703, 0), (5, 7, 6, 117500, 20500, 3.703, 0), (5, 7, 7, 115000, 20250, 3.703, 0)]]
# The rows, the two of them that get controls (the second has the least share), the shape, the weight of a challenge, 100 times the bound on admissible ones, hints, beta and cells
ROWS, ENDS, K, L, TAU, FIT, OMEGA, BETA, CELLS = {
    "87": (ROWS87, (0, 4), 8, 7, 60, 5490, 75, 120, 2048), "65 finer": (FINER65, (2, 0), 6, 5, 49, 4476, 55, 196, 2048),
    "65": (ROWS65, (0, 7), 6, 5, 49, 4476, 55, 196, 1024)}[os.environ.get("GLAZE_SET", "65")]
CELL = (Q - 1) // CELLS


@njit
def rot(v, e):
    out = np.empty_like(v)
    for r in range(v.shape[0]):
        for k in range(256):
            j = (k - e) % 512
            out[r, k] = v[r, j] if j < 256 else -v[r, j - 256]
    return out


@njit
def times(c, v):
    out = np.zeros(v.shape)
    for e in range(256):
        if c[e] != 0:
            out += c[e] * rot(v, e)
    return out


@njit
def challenge():
    c = np.zeros(256, np.int64)
    for i in np.random.permutation(256)[:TAU]:
        c[i] = 1 if np.random.random() < 0.5 else -1
    total = 0
    for k in range(1, 128):
        u = 0
        for i in range(256):
            u += c[i] * c[i + k] if i + k < 256 else -c[i] * c[i + k - 256]
        total += u * u
    return c, 20000 * total <= FIT ** 2


@njit
def beyond(t, s):
    return 0.5 * erfc(t / s / sqrt(2.0))


@njit
def attempt(a0, a1, c0, p1, t0, s1, s2, t, d1, d2, r0, r1, steer, centre):
    """The chance of a fit of the hints, of at most OMEGA hints, one less the expected number of long coefficients, and the chance of none."""
    cells, rest = np.zeros((K, 256), np.int64), np.zeros((K, 256), np.int64)
    for _ in range(t):
        w = np.random.randint(0, Q - 1, (K, 256))
        cells += w // CELL
        rest += w % CELL
    x = cells % CELLS
    rest -= cells // CELLS + CELL // 2 * centre
    summed = (CELL * x + CELL // 2 * centre) % Q
    phase = (summed * 65536 + Q // 2) // Q % 65536
    score = np.array([max(r0 - min(u, 256 - u), 0) ** 2 for u in range(256)])
    best, bb, be = 1 << 60, 0, 0
    for b in range(8 if steer else 1):
        c1 = (phase + p1[b] + 2048 + 8) % 65536 // 16 % 256
        for e in range(512 if steer else 1):
            s = 0
            for r in range(K):
                for k in range(256):
                    s += score[(c1[r, k] + c0[e, r, k]) & 255]
            if s < best:
                best, bb, be = s, b, e
    point = (summed + rot(a0, be) + rot(a1, bb)) % Q
    low = point % (2 * G2)
    low = np.where(low > G2, low - 2 * G2, low)
    low = np.where(point - low == Q - 1, low - 1, low)
    flat = low.ravel()
    near = np.argsort(-np.abs(flat), kind="mergesort")[:6]
    least, found, y, pick = 1e300, False, np.zeros((K, 256)), np.zeros(256, np.int64)
    for j in range(64):
        c, fit = challenge()
        if not fit:
            continue
        yj = low + times(c, t0)
        for n in range(6):
            if (j >> n) & 1:
                yj[near[n] // 256, near[n] % 256] -= 2 * G2 * (1 if flat[near[n]] >= 0 else -1)
        g = G2 - np.abs(yj)
        m = np.maximum(r1 - np.abs(g), 0.0) ** 2
        cost = np.where(g >= 0, m, 2 * r1 * r1 - m).sum()
        if cost < least:
            least, found, y, pick = cost, True, yj, c
        if x[0, 0] % 16 == 0 or not steer:
            break
    if not found:
        return 0.0, 0.0, 0.0, 0.0
    y = y + rest - times(pick, s2)
    few, fits = np.zeros(OMEGA + 1), np.zeros(OMEGA + 1)
    few[0] = fits[0] = 1.0
    for v in y.ravel():
        p = beyond(G2 - v, d2) + beyond(G2 + v, d2)
        far = beyond(2 * G2 - v, d2) + beyond(2 * G2 + v, d2)
        if p > 1e-12:
            few[1:] = few[1:] * (1 - p) + few[:-1] * p
            fits[1:] = fits[1:] * (1 - p) + fits[:-1] * (p - far)
            few[0] *= 1 - p
            fits[0] *= 1 - p
    long, none = 0.0, 1.0
    for v in times(pick, s1).ravel():
        p = beyond(524288 - BETA - v, d1) + beyond(524288 - BETA + v, d1)
        long += p
        none *= 1 - p
    return fits.sum(), few.sum(), max(1 - long, 0.0), none


@njit
def one_key(seed, t, d1, d2, r0, r1, w1, w2, n, steer, centre):
    np.random.seed(seed)
    a0, a1 = np.random.randint(0, Q, (K, 256)), np.random.randint(0, Q, (K, 256))
    t0 = np.random.randint(-4095, 4097, (K, 256)).astype(np.float64)
    s1, s2 = np.random.normal(0, 1, (L, 256)) * w1, np.random.normal(0, 1, (K, 256)) * w2
    p0, p = (a0 * 65536 + Q // 2) // Q % 65536, (a1 * 65536 + Q // 2) // Q % 65536
    c0, p1 = np.empty((512, K, 256), np.int64), np.empty((8, K, 256), np.int64)
    for e in range(512):
        c0[e] = (rot(p0, e) + 8) % 65536 // 16 % 256
    for b in range(8):
        p1[b] = rot(p, b) % 65536
    form = hint = form2 = hint2 = passes = 0.0
    for _ in range(n):
        fits, few, short, none = attempt(a0, a1, c0, p1, t0, s1, s2, t, d1, d2, r0, r1, steer, centre)
        form += fits * short
        hint += few
        form2 += (fits * short) ** 2
        hint2 += few ** 2
        passes += fits * none
    return form / n, hint / n, (form2 / n - (form / n) ** 2) / (n - 1), (hint2 / n - (hint / n) ** 2) / (n - 1), passes / n


@njit
def fit_share(n):
    np.random.seed(1)
    hits = 0
    for _ in range(n):
        hits += challenge()[1]
    return hits / n


def run(job):
    (t, n, signers, d1, d2, alpha, alpha0, w1, w2), s, attempts, steer, centre = job
    r0, r1 = isqrt(d2 * d2 + TAU * 2 ** 26 // 12) * 24 // 10 * 65536 // Q // 16, d2 * 24 // 10
    width = 0.0 if t == n else sqrt((alpha0 or comb(n, t - 1) * alpha) + 2.3 * signers)
    noise = sqrt(d2 * d2 - signers * CELL ** 2 / 12)
    return one_key(1000 * signers + 37 * n + s, signers, float(d1), noise, r0, float(r1), w1 * width, w2 * width, attempts, steer, centre)


def name(r):
    return "%d of %d" % r[:2] + (", %d signers" % r[2] if r[2] > r[0] else "") + (", wider key" if r[8] == 1 else "")


def main(keys, attempts):
    if len(sys.argv) > 2:
        keys, attempts = map(int, sys.argv[1:3])
    ends = [ROWS[e] for e in ENDS]
    groups = [(r, keys, attempts, True, r[2]) for r in ROWS] + [(ends[1], 5 * keys, 2 * attempts, True, ends[1][2])] + \
        [(r, 4, attempts, False, r[2]) for r in ends] + [(r, 4, attempts, True, 0) for r in ends]
    with Pool() as pool:
        done = iter(pool.map(run, [(r, s, a, steer, centre) for r, n, a, steer, centre in groups for s in range(n)], chunksize=1))
    out = [np.array([next(done) for _ in range(g[1])]) for g in groups]
    print("share of admissible challenges: %.3f" % fit_share(200000))
    print("row, keys, attempts | format share, then hint share: mean, deviation over keys, noise of the attempts, least | the format passes: mean")
    for g, x in zip(groups[:len(ROWS) + 1], out):
        print("%s, %d, %d" % (name(g[0]), g[1], g[2]) +
              "".join(" | %.3f, %.4f, %.4f, %.3f" % (x[:, c].mean(), x[:, c].std(ddof=1), sqrt(x[:, c + 2].mean()), x[:, c].min()) for c in (0, 1)) +
              " | %.3f" % x[:, 4].mean())
    x = out[len(ROWS)]
    form, hint = np.sqrt(np.maximum(x[:, :2].var(axis=0, ddof=1) - x[:, 2:4].mean(axis=0), 1e-12))
    print("last line without the noise: deviations %.4f and %.4f; 0.6 lies %.1f deviations under the mean format share" % (form, hint, (x[:, 0].mean() - 0.6) / form))
    for control, r, x, e in zip(["no steering"] * 2 + ["cells centred for no signer"] * 2, ends * 2, out[len(ROWS) + 1:], ENDS * 2):
        assert x[:, 0].mean() < out[e][:, 0].min() / 2
        print("control, %s, %s: %.3f" % (control, name(r), x[:, 0].mean()))


if __name__ == "__main__":
    main(40, 100)
