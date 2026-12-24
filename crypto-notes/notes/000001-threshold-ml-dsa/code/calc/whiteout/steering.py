"""How wide a second nonce the 55 hints of ML-DSA-65 allow, with and without steering (tour.md, section 2; ideas/test-skipped/flooding.md).

Run: python3 steering.py        (about five minutes on four cores)

The rule is Steer of specs/whiteout.md, section 6, in its integers: the best of 2^13 public shifts of the nonce, and then the
best of 256 challenges, one for each choice of cells at the eight coefficients nearest an edge. The script runs no step of it,
each step alone and both, and prints the chance that at most 55 hints close the gap between w and the verifier's value.
Where the second step is off, an attempt has one challenge, on the cells as they fall, and the first table puts no filter on it.
The last line gives the chance that a challenge passes the filter of section 4.
Ideal: w, two columns of A and the low bits t0 are uniform, challenges are uniform in place of hashes, and z' = y' + c s2 is
a normal vector of the stated deviation. For each attempt the chance is computed over z'. A direct count, with one draw of z'
and UseHint of FIPS 204, must agree.
"""
from math import isqrt, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.special import ndtr

Q, K, TAU, OMEGA = 8380417, 6, 49, 55
G2 = (Q - 1) // 32
KEYS, PER_KEY = 40, 25
WIDTHS = (10000, 10500, 11000, 12000, 14000, 16000, 18000, 19000, 20000, 21000, 22000, 23000, 24000, 24500, 25000, 26000)
RULES = ("none", "shifts", "challenges", "both")
COS = np.round(2**24 * np.cos(np.pi * np.arange(512) / 256))
SLOT = np.arange(256)[:, None] * (2 * np.arange(128) + 1)[None]
RE, IM = COS[SLOT % 512], COS[(SLOT + 384) % 512]


def layout(a, modulus):
    """Rows (-a, a, -a), so that a product with a power of X is a slice."""
    return np.concatenate([-a % modulus, a, -a % modulus], axis=1)


def turned(rows, e):
    at = 256 - e if e < 256 else 768 - e
    return rows[:, at:at + 256]


def phase(x):
    return (65536 * x + Q // 2) // Q % 65536


def place(v):
    return (v + 8) % 65536 // 16 % 256


@njit(cache=False)
def best_shift(bases, coarse, reach):
    best, shift = np.int64(1) << 62, 0
    for b in range(16):
        for a in range(512):
            at = 256 - a if a < 256 else 768 - a
            s = np.int64(0)
            for r in range(K):
                for j in range(256):
                    g = (bases[b, r, j] + coarse[r, at + j]) & 255
                    d = max(reach - min(g, 256 - g), 0)
                    s += d * d
                if s >= best:
                    break
            if s < best:
                best, shift = s, a + 512 * b
    return shift


@njit(cache=False)
def best_mask(off, near, places, signs, low, reach, good):
    best, pick, full = np.int64(1) << 62, -1, 2 * (reach // 4) ** 2
    x = np.empty(256, np.int32)
    for mask in range(256):
        if not good[mask]:
            continue
        o = off.copy()
        for b in range(8):
            if (mask >> b) & 1:
                o[near[b] // 256, near[b] % 256] += 32768
        s = np.int64(0)
        for r in range(K):
            x[:] = o[r]
            for i in range(TAU):
                at, sign = 256 - places[mask, i], signs[mask, i]
                for j in range(256):
                    x[j] += sign * low[r, at + j]
            for j in range(256):
                d = 16384 - abs(((x[j] + 32768) & 65535) - 32768)
                g = max(reach - abs(d), 0) // 4
                s += g * g if d >= 0 else full - g * g
            if s >= best:
                break
        if s < best:
            best, pick = s, mask
    return pick


@njit(cache=False)
def at_most(p, most):
    """The chance that at most this many of independent events with the chances p take place."""
    law = np.zeros(most + 1)
    law[0] = 1.0
    for x in p:
        for k in range(most, 0, -1):
            law[k] = law[k] * (1 - x) + law[k - 1] * x
        law[0] *= 1 - x
    return law.sum()


def decompose(r):
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * G2)), np.where(top, r0 - 1, r0)


def steer(rng, key, w, hidden, rule):
    """The shifted commitment, its cells w1, the product of the challenge with t0, its 128 values of Spec, and the share that the filter passes."""
    first, second, p0, p1, coarse, t0, low = key
    pw = phase(w)
    if rule in ("shifts", "both"):
        total = isqrt(hidden**2 + TAU * 2**26 // 12)
        bases = np.array([place(pw + turned(p1, b)) ^ 128 for b in range(16)], np.int32)
        b, a = divmod(best_shift(bases, coarse, (total * 24 // 10 * 4096 + Q // 2) // Q), 512)
        w, pw = (w + turned(first, a) + turned(second, b)) % Q, (pw + turned(p0, a) + turned(p1, b)) % 65536
    w1, off = (pw + 2048) % 65536 // 4096, 8 * ((pw + 2048) % 4096 - 2048)
    places = np.argsort(rng.random((256, 256)), axis=1)[:, :TAU]
    signs = rng.choice([-1, 1], (256, TAU))
    c = np.zeros((256, 256))
    np.put_along_axis(c, places, signs, axis=1)
    re, im = (np.abs(c @ x).astype(np.int64) + TAU for x in (RE, IM))
    spec = (re**2 + im**2 >> 40) + 1
    good = (spec <= 256 * 392).all(axis=1)
    if rule in ("challenges", "both"):
        near = np.argsort(-np.abs(off).ravel(), kind="stable")[:8]
        mask = best_mask(off.astype(np.int32), near, places, signs, low, hidden * 24 // 10 * 2**19 // Q, good)
        moved = near[(mask >> np.arange(8)) & 1 == 1]
        w1 = w1.ravel()
        w1[moved] = (w1[moved] + np.where(off.ravel()[moved] >= 0, 1, -1)) % 16
        w1 = w1.reshape(K, 256)
    else:
        mask = 0
    return w, w1, sum(s * t0[:, 256 - e:512 - e] for e, s in zip(places[mask], signs[mask])), spec[mask], good.mean()


def draw_key(rng):
    a0, a1 = rng.integers(0, Q, (2, K, 256))
    t0 = rng.integers(-4095, 4097, (K, 256))
    fine = ((t0 + Q) * 2**19 + Q // 2) // Q - 2**19
    p0, p1 = layout(phase(a0), 65536), layout(phase(a1), 65536)
    return (layout(a0, Q), layout(a1, Q), p0, p1, place(p0).astype(np.int32), np.concatenate([-t0, t0], axis=1),
            np.concatenate([-fine, fine], axis=1).astype(np.int32))


def run(job):
    hidden, rule = job
    rng = np.random.default_rng([hidden, RULES.index(rule)])
    chance, blind, share, count = [], [], [], 0
    for _ in range(KEYS):
        key = draw_key(rng)
        for _ in range(PER_KEY):
            w, w1, ct0, _, fits = steer(rng, key, rng.integers(0, Q, (K, 256)), hidden, rule)
            share.append(fits)
            for gap, out in ((ct0, chance), (0, blind)):
                x = ((w + gap - 2 * G2 * w1 + Q // 2) % Q - Q // 2).ravel()  # from the middle of the cell w1
                out.append(at_most(ndtr((x - G2 - 0.5) / hidden) + ndtr((-x - G2 + 0.5) / hidden), OMEGA))
            r1, r0 = decompose((w + ct0 - np.rint(rng.normal(0, hidden, (K, 256))).astype(np.int64)) % Q)
            hint = r1 != w1
            count += hint.sum() <= OMEGA and (np.where(hint, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1) == w1).all()
    chance = np.array(chance)
    by_key = chance.reshape(KEYS, PER_KEY).mean(axis=1)
    return {"rate": by_key.mean(), "error": by_key.std(ddof=1) / sqrt(KEYS), "count": count / len(chance), "blind": np.mean(blind),
            "spread": np.mean(chance * (1 - chance)), "share": np.mean(share)}


def reach(points, level):
    """The width at which the rate falls to this level, on straight lines between the points, and its standard error."""
    for (w, p, e), (v, r, f) in zip(points, points[1:]):
        if p >= level > r:
            x = (p - level) / (p - r)
            return w + (v - w) * x, (v - w) / (p - r) * sqrt(((1 - x) * e) ** 2 + (x * f) ** 2)


if __name__ == "__main__":
    jobs = [(w, rule) for w in WIDTHS for rule in RULES]
    with Pool() as pool:
        got = dict(zip(jobs, pool.map(run, jobs, 1)))
    n = KEYS * PER_KEY
    print(f"Chance of at most {OMEGA} hints (standard error) on {n} attempts under {KEYS} keys for each cell")
    print("deviation of z' | no steering | 2^13 shifts alone | 256 challenges alone | both")
    for w in WIDTHS:
        print(f"{w} | " + " | ".join(f"{got[w, r]['rate']:.3f} ({got[w, r]['error']:.3f})" for r in RULES))
    for level in (0.92, 0.9):
        wide = {r: reach([(w, got[w, r]["rate"], got[w, r]["error"]) for w in WIDTHS], level) for r in RULES}
        print(f"width at a rate of {level}: " + " | ".join(f"{round(x, -2):.0f} ({round(e, -1):.0f})" for x, e in wide.values())
              + "; over no steering: " + " | ".join(f"{wide[r][0] / wide['none'][0]:.1f}" for r in RULES[1:]))
    far = lambda what: max(abs(g["count"] - g[what]) / max(sqrt(g["spread"] / n), 1 / n) for g in got.values())
    print(f"the direct count lies within four standard errors of the chance in all cells: {far('rate') < 4}")
    print(f"control, the chance with c t0 left out of the gap: {far('blind') < 4}")

    print(f"\nA challenge passes the filter with chance {np.mean([g['share'] for g in got.values()]):.3f} ({256 * n * len(got)} challenges)")
