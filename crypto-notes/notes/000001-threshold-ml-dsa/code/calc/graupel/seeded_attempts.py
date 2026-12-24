"""Seeded Graupel: attempts a signature by the number K of pieces, the cap J, and the two forms with other widths.

Run: python3 seeded_attempts.py (needs numpy, numba, scipy and mpmath; about seven minutes)
It serves ideas/test-hidden/graupel-seeded.md.
An attempt is valid if the test accepts, z keeps its bound and the hints fit. As in attempts.py an accepted response is normal and free of the
key. A sample draws two columns of A and the opened w, and picks modulo 16,381 as the crate does. For each of 16 draws of t0 (2 in parts 2 and 3)
the chance that the hints fit is then summed over the noise, in which the roundings of the pieces count as normal. Blocks that fail their noise
test are left out.
Parts 2 and 3 are rough, and good to two digits: the test has an ideal exponential noise, a free scale and at both ends the margin that the
specified window keeps above the start of the noise. At 18 bits the sum is rounded once more to 14 bits for the pick. The rejection theorem is
proved for the widths of part 1 alone.
"""
import contextlib
import hashlib
import io
import math
import re
import runpy
from multiprocessing import Pool
from pathlib import Path

import mpmath
import numpy as np
from numba import njit
from scipy.interpolate import CubicSpline

from _window import L, M, Q, SMOOTHING, UNIT_VARIANCE, accept, noise_terms
from attempts import DITHER1, DITHER2, GAMMA2, SCALE, SIGMA1, TWIST, admissible, challenge, high_bits, turned

HERE = Path(__file__).resolve().parent
ROUNDED, SIGMA2, SAMPLES, DIRECT = 16381, 32876 * SCALE, 16000, 3000
GRID = np.arange(6000.0, 45001.0, 1000.0)
rounded = lambda x: (2 * ROUNDED * x + Q) // (2 * Q) % ROUNDED
second = lambda K, sigma=SIGMA2, dither=DITHER2: math.sqrt(sigma**2 + K * dither**2 + (K + 1) * (Q / ROUNDED)**2 / 12)


@njit
def scores(opened, runs):
    """The score of each offset k = e + 512 j. Each run holds the rounded values of -a, a and -a for one entry a of A."""
    out, base = np.zeros(8192, np.int64), np.zeros(1536, np.int32)
    for j in range(16):
        for m in range(1536):
            base[m] = (opened[m] + runs[1, m >> 8, 256 - j + (m & 255)]) % ROUNDED
        for e in range(512):
            start, total = 256 - e if e < 256 else 768 - e, 0
            for row in range(6):
                for n in range(256):
                    p = base[256 * row + n] + runs[0, row, start + n]
                    past = abs(((p - ROUNDED * (p >= ROUNDED) + 512) & 1023) - 512) - 390
                    total += past * past * (past > 0)
            out[e + 512 * j] = total
    return out


@njit
def fits(centres, widths):
    """For each width, the chance that no place lies over two buckets from w1 and at most 55 places take a hint."""
    out = np.zeros(len(widths))
    for i, width in enumerate(widths):
        mass, s = np.zeros(56), width * math.sqrt(2)
        mass[0] = 1
        for x in centres:
            if GAMMA2 - abs(x) > 6 * s:
                continue
            far = (math.erfc((2 * GAMMA2 - x) / s) + math.erfc((2 * GAMMA2 + x) / s)) / 2
            hint = (math.erfc((GAMMA2 - x) / s) + math.erfc((GAMMA2 + x) / s)) / 2 - far
            for h in range(55, 0, -1):
                mass[h] = mass[h] * (1 - hint - far) + mass[h - 1] * hint
            mass[0] *= 1 - hint - far
        out[i] = mass.sum()
    return out


def sample(job):
    """One pick. With pieces named, it also rounds each part of w, draws the noise and counts the hints on integers."""
    seed, widths, pieces = job
    rng = np.random.default_rng(seed)
    columns, t0 = rng.integers(0, Q, (2, 6, 256)), rng.integers(-4095, 4097, (16, 6, 256))
    parts = rng.integers(0, Q, (pieces + 1, 1536))
    opened = rounded(parts).sum(0) % ROUNDED if pieces else rng.integers(0, ROUNDED, 1536)
    runs = rounded(np.concatenate([-columns % Q, columns, -columns % Q], axis=2)).astype(np.int32)
    for k in np.argsort(scores(opened.astype(np.int32), runs), kind="stable")[:16]:
        offsets = [turned(columns[0], k % 512) % Q, turned(columns[1], k // 512) % Q]
        w1 = (opened + sum(rounded(o).ravel() for o in offsets) + 512) % ROUNDED // 1024
        c = challenge(hashlib.shake_256(w1.astype(np.uint8).tobytes()).digest(48))
        if admissible(c):
            break
    else:
        raise ValueError("no pick")
    ct0 = sum(c[i] * turned(t0, i) for i in np.flatnonzero(c)).reshape(16, 1536)
    centre = lambda x: (opened * Q / ROUNDED + sum(offsets).ravel() + x - 2 * GAMMA2 * w1 + Q / 2) % Q - Q / 2
    if not pieces:
        return np.concatenate([np.mean([fits(centre(x), widths) for x in ct0], 0), np.mean([fits(centre(x), GRID) for x in ct0[:2]], 0)])
    noise = np.rint(rng.normal(0, math.sqrt(SIGMA2**2 + pieces * DITHER2**2), 1536)).astype(np.int64)
    high, low = high_bits((parts.sum(0) + sum(offsets).ravel() + ct0[0] + noise) % Q)
    used = np.where(high != w1, (high + np.where(low > 0, 1, -1)) % 16, high)
    return (high != w1).sum() <= 55 and (used == w1).all(), fits(centre(ct0[0]), widths)[0], fits(centre(0), widths)[0]


short = lambda K, sigma=SIGMA1, dither=DITHER1: math.exp(1280 * math.log1p(-math.erfc(524091.5 / math.sqrt(2 * (sigma**2 + K * dither**2)))))


def gate(shift, margin):
    """The best rate of a window of whole groups among 32, for a period of our choice. In units of L it starts 8.6 shifts and the margin above
    the start of the noise, and its copy one period lower ends 16.8 shifts and the margin below it (proofs/graupel.md, section 6). The margin
    counts in shifts too, since the smoothing term has the deviation of a shift over the root of 120."""
    best, low = 0, (8.6 + margin) * shift
    for groups in range(2, 32):
        cell = (25.4 + 2 * margin) * shift / (32 - groups)
        best = max(best, -math.expm1(-cell) / cell * math.exp(-low) * -math.expm1(-(groups - 1) * cell) / -math.expm1(-32 * cell))
    return best


def key_bounds(ratios, count=20000):
    """The bound of the key test that 99.25% of the keys of FIPS 204 pass, for each ratio of the two widths (key-test.py at ratio 6)."""
    rng, found = np.random.default_rng(1), {r: [] for r in ratios}
    for _ in range(count // 2000):
        power = np.abs(np.fft.fft(rng.integers(-4, 5, (2000, 11, 256)) * TWIST, axis=2))**2
        for r in ratios:
            a = (np.fft.ifft(power[:, :5].sum(1) + r * r * power[:, 5:].sum(1), axis=1) / TWIST).real
            found[r] += list(np.sqrt(49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:128]**2).sum(1))))
    return {r: np.quantile(found[r], 0.9925) for r in ratios}


if __name__ == "__main__":
    rate, sizes = accept(noise_terms(), 7661000000, 5, 25), (4, 21, 29, 47, 56, 108, 120, 192, 226, 283, 448, 715)
    widths = np.array([second(K) for K in sizes])
    with Pool(4) as pool:
        chances = np.array(pool.map(sample, [([0, i], widths, 0) for i in range(SAMPLES)], 50))
        direct = {K: np.array(pool.map(sample, [([K, i], np.array([second(K)]), K) for i in range(DIRECT)], 50)) for K in (120, 226)}
    mean, error = chances.mean(0), chances.std(0) / math.sqrt(SAMPLES)

    print(f"1. Graupel's widths. The test accepts {rate:.4f}, and hints are a mean over {SAMPLES:,} picks.")
    print("   K: z fits; hints fit; attempts; least J with (1 - 1/a)^(7J) under 2^-128")
    attempts = {K: 1 / (rate * short(K) * mean[i]) for i, K in enumerate(sizes)}
    for i, (K, a) in enumerate(attempts.items()):
        last = f"{a:.4f} +- {a * error[i] / mean[i]:.4f}; {math.ceil(128 / (-7 * math.log2(1 - 1 / a)))}" if a < 100 else f"2^{math.log2(a):.1f}"
        print(f"   {K}: {short(K):.4g}; {mean[i]:.4f} +- {error[i]:.4f}; {last}")
    for K, rows in direct.items():
        good, gap, spread = int(rows[:, 0].sum()), rows[:, 0] - rows[:, 1:].T, math.sqrt(DIRECT)
        near, blind = abs(gap.mean(1)) / gap.std(1) * spread
        print(f"   control at K = {K}: hints fit in {good:,} of {DIRECT:,} counts on integers, {near:.1f} errors from the sum; without c t0 the sum is {blind:.0f} errors away")
        assert near < 3 and blind > 6
    print(f"   six cheaters among 25 need {math.ceil(math.comb(25, 6) / math.comb(12, 6))} pieces or more, by the count C(25, 6) / C(12, 6)")

    edges = re.search(r"units of L: (0\.\d+) .*\n.*copy: \S+ (\S+)", (HERE / "proof-numbers.out").read_text())
    margin, smooth = (float(edges[1]) - float(edges[2])) / 0.06115, math.sqrt(sum(n * w * w for n, w in SMOOTHING) * UNIT_VARIANCE) / L / 0.06115
    bounds, curve = key_bounds((4, 5, 6, 7, 8)), CubicSpline(GRID, np.log(mean[len(sizes):] / (1 - mean[len(sizes):])))
    print(f"2. Other widths. The margin of the specified window is {margin:.3f} of the largest shift. Its smoothing term has the deviation {smooth:.4f}, and 120^-1/2 is {120**-0.5:.4f}.")
    print(f"   control: at the key bound 5,280 the ideal test accepts {gate(5280 / SIGMA1, margin):.4f}, and {gate(5280 / SIGMA1, 0):.4f} with no margin;", f"the bound at ratio 6 is {bounds[6]:.0f}")
    assert abs(gate(5280 / SIGMA1, margin) - rate) < 0.004 < abs(gate(5280 / SIGMA1, 0) - rate) and abs(bounds[6] - 5280) < 15
    with contextlib.redirect_stdout(io.StringIO()):
        smoothing = runpy.run_path(str(HERE / "proof-numbers.py"))["mean_smoothing"]

    def tuned(K, layers):
        """The least count of attempts over the first width s and the ratio r. Theorem 2 asks for noise of width s / 120^(1/2) beside the
        nonce. Each dither has this width, or a second layer has it and the dithers are ten times finer."""
        best = (math.inf,)
        for r in bounds:
            for s in range(10000, 110001, 1000):
                d, both = (s / math.sqrt(120), s) if layers == 1 else (s / math.sqrt(12000), s * math.sqrt(121 / 120))
                wide = second(K, s / r, d / r) if layers == 1 else math.sqrt(second(0, both / r)**2 + K * (d / r)**2 + (K + 1) * (Q / 2**18)**2 / 12)
                if GRID[0] <= wide <= GRID[-1] and short(K, both, d) > 0:
                    hints = 1 / (1 + math.exp(-curve(wide)))
                    best = min(best, (1 / (gate(bounds[r] / s, margin) * short(K, both, d) * hints), s, r, d, gate(bounds[r] / s, margin), hints))
        return best

    print("   K: attempts; first width, ratio of widths, dithers; the test accepts, hints fit; log2 of the excess of collisions in w; log2 of the distance")
    print("   from uniform over 2^60 attempts, outside 2^-128 of all A")
    for K in (120, 226, 283, 320, 360, 400, 448, 715, 4368):
        a, s, r, d, g, h = tuned(K, 1)
        excess = smoothing((d * math.sqrt(2), d / r * math.sqrt(2)))
        print(f"   {K}: {a:.2f}; {s:,}, {r}, {d:.0f} and {d / r:.0f}; {g:.3f}, {h:.3f}; {float(mpmath.log(excess, 2)):.0f}; {min(0, 59 + float(mpmath.log(excess, 2) + 128) / 2):.0f}")
    print("3. A second layer, ten times finer, and w at 18 bits. K: attempts; first width, ratio of widths; the test accepts, hints fit")
    for K in (120, 226, 448, 715, 4368, 27132):
        a, s, r, d, g, h = tuned(K, 2)
        print(f"   {K}: {a:.2f}; {s:,}, {r}; {g:.3f}, {h:.3f}")
