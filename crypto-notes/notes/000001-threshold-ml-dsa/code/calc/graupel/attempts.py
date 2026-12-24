"""Attempts a signature: the test's rate times the chance that an accepted response fits FIPS 204.

Run: python3 attempts.py
An accepted response is normal and free of the key, and w is uniform, so the model needs no key. It draws w, the
parties' roundings, two columns of A, t0 and the second part z' of the response, picks the offset as the protocol
does, and counts hints. The bound on z and the loss in the lock are computed. Each cell has its own fixed seed.
The typical shift is the root mean square of c s over keys and challenges, in deviations of the nonce. The bounds of
the key test and the two keys are those of Table 1 in proofs/graupel.md.
"""
import hashlib
import math
from multiprocessing import Pool

import numpy as np

from _window import L, M, Q, UNIT_VARIANCE, accept, noise_terms

GAMMA2, DRAWS = (Q - 1) // 32, 2400
SCALE = Q / M * math.sqrt(2 * UNIT_VARIANCE * 20480)
SIGMA1, DITHER1, DITHER2 = 197256 * SCALE, 7887.62, 1315.04
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)


def turned(x, e):
    """x times X^e, on each polynomial."""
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


def high_bits(r):
    low = (r + GAMMA2 - 1) % (2 * GAMMA2) - (GAMMA2 - 1)
    return np.where(r - low == Q - 1, 0, (r - low) // (2 * GAMMA2)), np.where(r - low == Q - 1, low - 1, low)


def score(moved):
    """How near the moved values lie to the edges of the buckets of w1, for each of 512 offsets."""
    over = np.maximum(np.abs(((moved + 512) & 1023).view(np.int16) - 512) - 390, 0)
    return (over * over).sum(1, dtype=np.int32)


def rounded(x):
    return (x * 2**15 + Q) // (2 * Q) % 2**14


def hints_fit(job):
    """Counts attempts whose hints fit, among those with a pick."""
    signers, sigma2, dither2, steer, seed = job
    rng, good = np.random.default_rng(seed), 0
    columns, t0 = rng.integers(0, Q, (2, 6, 256)), rng.integers(-4095, 4097, (6, 256))
    first = np.array([rounded(turned(columns[0], e) % Q).ravel() for e in range(512)], dtype=np.uint16)
    second = np.array([rounded(turned(columns[1], e) % Q).ravel() for e in range(16)], dtype=np.uint16)
    for _ in range(DRAWS // 12):
        shares = rng.integers(0, Q, (signers, 1536))
        w, opened = shares.sum(0) % Q, (rounded(shares).sum(0) % 2**14).astype(np.uint16)
        scores = np.concatenate([score(first + (opened + second[e])) for e in range(16)])
        for k in np.argsort(scores, kind="stable")[:16] if steer else range(16):
            w1 = ((opened.astype(np.int64) + first[k % 512] + second[k // 512] + 512) % 2**14) // 1024
            c = challenge(hashlib.shake_256(w1.astype(np.uint8).tobytes()).digest(48))
            if admissible(c):
                break
        else:
            continue
        gap = np.rint(rng.normal(0, math.sqrt(sigma2**2 + signers * dither2**2), (6, 256))).astype(np.int64)
        gap -= sum(c[i] * turned(t0, i) for i in np.flatnonzero(c))
        moved = (w.reshape(6, 256) + turned(columns[0], k % 512) + turned(columns[1], k // 512) - gap).ravel() % Q
        high, low = high_bits(moved)
        hint = high != w1
        used = np.where(hint, (high + np.where(low > 0, 1, -1)) % 16, high)
        good += hint.sum() <= 55 and (used == w1).all()
    return good


def rest(signers):
    """The chance that z keeps its bound and that the lock decodes."""
    z = math.erfc(524091.5 / math.sqrt(2 * (SIGMA1**2 + signers * DITHER1**2)))
    bits = 4 if signers <= 8 else 3 if signers <= 32 else 2
    place = math.erfc((2 ** (10 - bits) - 0.5) / math.sqrt(2 * signers * 4.250945**2))
    return (1 - z) ** 1280 * (1 - place) ** (-(-256 // bits) * signers)


def typical(variances, kappa2):
    return math.sqrt(49 * (1280 * variances[0] / SIGMA1**2 + 1536 * variances[1] / (kappa2 * SCALE) ** 2))


if __name__ == "__main__":
    terms, stock, lopsided = noise_terms(), (20 / 3, 20 / 3), (77.5, 2.5)
    print(f"log2 L = {math.log2(L):.3f}")
    forms = (  # name, offset, window, kappa_2, dither on y', variances of s1 and s2
        ("stock key", 7661000000, (5, 25), 32876, DITHER2, stock),
        ("lopsided key", 2844651925, (4, 26), 32876, DITHER2, lopsided),
        ("stock key, wider second part", 2844651925, (4, 26), 41095, 1643.3, stock),
    )
    for name, bound, variances in (("stock key", 5280, stock), ("lopsided key", 4042, lopsided)):
        shift = typical(variances, 32876)
        print(f"the key test's bound on the {name}: {bound / SIGMA1:.4f}, {bound / SIGMA1 / shift:.2f} times the typical shift {shift:.4f}")
    with Pool(6) as pool:
        fits = {}
        for name, offset, window, kappa2, dither2, variances in forms:
            rate, shift = accept(terms, offset, *window), typical(variances, kappa2)
            print(f"{name}: the test accepts {rate:.6f}, and {accept(terms, offset, *window, shift):.6f} over a typical shift")
            assert abs(rate - accept(terms, offset, *window, shift)) < 1e-6
            for signers in (3, 17, 67, 128):
                if (signers, kappa2) not in fits:
                    jobs = [(signers, kappa2 * SCALE, dither2, True, [signers, kappa2, i]) for i in range(12)]
                    fits[signers, kappa2] = sum(pool.map(hints_fit, jobs))
                good = fits[signers, kappa2]
                fit = good / DRAWS * rest(signers)
                error = rest(signers) * math.sqrt(max(good * (DRAWS - good), DRAWS) / DRAWS) / DRAWS
                print(f"  T = {signers}: hints fit {good} of {DRAWS}; fit {fit:.4f} +- {error:.4f}; attempts {1 / (rate * fit):.3f}")
        blind = sum(pool.map(hints_fit, [(17, 32876 * SCALE, DITHER2, False, [17, 0, i]) for i in range(12)]))
    print(f"control: with no choice of offset, hints fit {blind} of {DRAWS} at T = 17")
    early = accept(terms, 7661000000, 1, 25, typical(stock, 32876)) - accept(terms, 7661000000, 1, 25)
    print(f"control: a window that starts at group 1 moves by {early:.4f} over a typical shift")
    assert blind < 0.9 * DRAWS and abs(early) > 1e-4
