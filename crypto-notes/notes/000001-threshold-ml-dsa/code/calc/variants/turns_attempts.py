"""Graupel by turns: the chance that an accepted response fits FIPS 204, by the size of the crew and by the bits sent for w.

Run: python3 turns_attempts.py
The model is that of graupel/attempts.py. An accepted response is normal and free of the key, and w is uniform.
For each draw of the opened sum, two columns of A and t0, all fresh in each draw, it picks the offset as the protocol does. It then takes the
chance of a hint at each place from the normal tail and the chance of at most 55 hints by an exact recursion, so one
draw serves all widths. Controls: sampling the roundings and the response directly gives the same rate, the rate of
the main form at 17 signers is the printed one, and 8 bits fail.
"""
import hashlib
import math

import numpy as np
from numba import njit
from scipy.special import ndtr

Q = 8380417
GAMMA2 = (Q - 1) // 32
SIGMA1, SIGMA2, DITHER1, DITHER2 = 86354.6, 14392.4, 7887.62, 1315.04
ACCEPT = 0.504802  # graupel/attempts.out
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
DRAWS = 2000


def turned(x, e):
    y = np.roll(x, e % 256, axis=-1)
    y[..., : e % 256] *= -1
    return -y if e % 512 >= 256 else y


def challenge(seed):
    stream, c = hashlib.shake_256(seed).digest(1000), np.zeros(256, dtype=np.int64)
    signs, at = int.from_bytes(stream[:8], "little"), 8
    for i in range(256 - 49, 256):
        while stream[at] > i:
            at += 1
        c[i], c[stream[at]] = c[stream[at]], 1 - 2 * (signs & 1)
        signs, at = signs >> 1, at + 1
    return c


def admissible(c):
    a = np.rint(np.fft.ifft(abs(np.fft.fft(c * TWIST)) ** 2) / TWIST).real
    return (a[1:128] ** 2).sum() <= 1250 and abs(a[1:128]).max() <= 12 and (abs(np.fft.fft(c * TWIST)) ** 2).max() <= 392


def rounded(x, bits=14):
    return (x * 2 ** (bits + 1) + Q) // (2 * Q) % 2**bits


@njit
def turns(column, count):
    """The column times X^e for e below count, rounded to 14 bits."""
    out = np.empty((count, 1536), dtype=np.int16)
    for e in range(count):
        for p in range(6):
            for i in range(256):
                j = i + e % 256
                x = column[p, i] if (j >= 256) == (e >= 256) else (Q - column[p, i]) % Q
                out[e, 256 * p + j % 256] = (x * 32768 + Q) // (2 * Q) % 16384
    return out


@njit
def score(first, second, opened):
    out, base = np.empty(16 * 512, dtype=np.int32), np.empty(1536, dtype=np.int16)
    for e in range(16):
        for i in range(1536):
            base[i] = (opened[i] + second[e, i] + 512) & 1023
        for k in range(512):
            total = np.int32(0)
            for i in range(1536):
                over = max(abs(np.int32((base[i] + first[k, i]) & 1023) - 512) - 390, 0)
                total += over * over
            out[512 * e + k] = total
    return out


def high_low(r):
    low = (r + GAMMA2 - 1) % (2 * GAMMA2) - (GAMMA2 - 1)
    return np.where(r - low == Q - 1, 0, (r - low) // (2 * GAMMA2)), np.where(r - low == Q - 1, low - 1, low)


@njit
def at_most(p, most=55):
    """The chance of at most 55 successes among independent trials, for each row of p."""
    out = np.empty(p.shape[0])
    for r in range(p.shape[0]):
        d = np.zeros(most + 1)
        d[0] = 1
        for x in p[r]:
            if x > 1e-12:
                for k in range(most, 0, -1):
                    d[k] = d[k] * (1 - x) + d[k - 1] * x
                d[0] *= 1 - x
        out[r] = d.sum()
    return out


def width(t, bits):
    """Deviation of z' and of all roundings together."""
    return math.sqrt(SIGMA2**2 + t * DITHER2**2 + t * (Q / 2**bits) ** 2 / 12)


def run(bits, cells, seed, direct=None):
    """Mean chance that the hints fit, for each size of crew, and a sampled count at one of them."""
    rng, total, square, picks, good = np.random.default_rng(seed), np.zeros(len(cells)), np.zeros(len(cells)), 0, 0
    widths = np.array([width(t, bits) for t in cells])[:, None]
    for draw in range(DRAWS):
        columns, t0 = rng.integers(0, Q, (2, 6, 256)), rng.integers(-4095, 4097, (6, 256))
        first, second = turns(columns[0], 512), turns(columns[1], 16)
        assert draw or (first[300] == rounded(turned(columns[0], 300) % Q).ravel()).all()
        shares = rng.integers(0, Q, (direct or 2, 1536))
        opened = ((rounded(shares, bits).sum(0) % 2**bits) << (14 - bits)).astype(np.int16)
        scores = score(first, second, opened)
        for k in np.argsort(scores, kind="stable")[:16]:
            w1 = ((opened.astype(np.int64) + first[k % 512] + second[k // 512] + 512) % 2**14) // 1024
            c = challenge(hashlib.shake_256(w1.astype(np.uint8).tobytes()).digest(48))
            if admissible(c):
                break
        else:
            picks += 1
            continue
        picks += 1
        shift = (turned(columns[0], k % 512) + turned(columns[1], k // 512) + sum(c[i] * turned(t0, i) for i in np.flatnonzero(c))).ravel()
        centre = (opened.astype(np.float64) * Q / 2**14 + shift - w1 * 2.0 * GAMMA2 + Q / 2) % Q - Q / 2
        chance = at_most(ndtr((centre - GAMMA2) / widths) + ndtr((-GAMMA2 - centre) / widths))
        total, square = total + chance, square + chance**2
        if direct:
            gap = np.rint(rng.normal(0, math.sqrt(SIGMA2**2 + direct * DITHER2**2), 1536)).astype(np.int64)
            high, low = high_low((shares.sum(0) + shift - gap) % Q)
            hint = high != w1
            good += hint.sum() <= 55 and (np.where(hint, (high + np.where(low > 0, 1, -1)) % 16, high) == w1).all()
    return total / picks, good, np.sqrt((square / picks - (total / picks) ** 2) / picks)


def z_fits(t):
    return (1 - math.erfc(524091.5 / math.sqrt(2 * (SIGMA1**2 + t * DITHER1**2)))) ** 1280


if __name__ == "__main__":
    cells = (2, 3, 4, 5, 7, 9, 13, 17, 22, 30, 34, 50, 67, 128)
    fit = {}
    for bits in (14, 12, 11, 10, 9, 8):
        rates, good, error = run(bits, cells, [bits, 1], direct=9 if bits in (10, 9) else None)
        fit[bits] = {t: r * z_fits(t) for t, r in zip(cells, rates)}
        print(f"{bits} bits: fit", " ".join(f"{t}: {fit[bits][t]:.4f}" for t in cells))
        print("   standard error", " ".join(f"{t}: {x:.4f}" for t, x in zip(cells, error)))
        if bits in (10, 9):
            rate = rates[cells.index(9)]
            print(f"   sampled in a crew of 9: {good} of {DRAWS}, expected {rate * DRAWS:.1f}")
            assert abs(good - rate * DRAWS) < 4 * math.sqrt(DRAWS * rate * (1 - rate)) + 2
    printed = {3: 1.984, 17: 1.987, 67: 2.028, 128: 2.297}  # attempts per signature of the main form
    assert all(abs(fit[14][t] - 1 / (ACCEPT * a)) < 0.001 + 0.00004 * t for t, a in printed.items()) and fit[8][9] < 0.5
    print("controls hold: 14 bits give the printed attempts of the main form at 3, 17, 67 and 128 signers; 8 bits fit under a half in a crew of 9")
