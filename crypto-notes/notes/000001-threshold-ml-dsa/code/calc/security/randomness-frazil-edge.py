"""Frazil in three rounds once a blind on the number D is known: the key from responses that open at the edge of the circle (security/randomness-seeds.md, other forms).

Run:  python3 randomness-frazil-edge.py   (about nine minutes on four cores)

A copied signer shows the blind of few signers, or the lock key of outside signers (randomness-frazil-alone.py, randomness-frazil-outside.py). The coordinator can then report any D, and a response opens if the verdict bit at the told cell is 1.
The last value of the coin holds its whole tail. So some cells under the true D the verdict falls from sure to one in five within one cell, and the responses that open lean on c s2 by about twelve shifts.
The play runs on values at full size and at the full count, with the coin, the cells and the level of the rows, and tables cut to 16 bits. A response, the digits of Commit and t give the narrow part of the nonce plus noise plus c s2.
Least squares gives a multiple of s2, the scale is the one that puts it nearest to integers, t gives s1, and s1 signs under the stock verifier. In the control D is true.
"""
import importlib
import sys
from multiprocessing import Pool
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import mpmath  # noqa: F401
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_tables")).items() if not k.startswith("_")})      # constants, tables, the coin and FIPS 204

KEY = Key(np.random.default_rng(79))
ROWS = {"3s": Consts(3, 2, 3, 5, 10, var=("34/15", "34/5"), bits=(45, 58), hid=(3.1, 1.72), k2=44, G=32, k0=1, level=9.14), "3": Consts(3, 1, 2, 3, 3, r=11)}
ft, back = lambda x: np.fft.fft(x * TW), lambda x: (np.fft.ifft(x) * TW.conj()).real
SPECTRUM = ft(KEY.s.reshape(11, 256))


def verdicts(C, theta, cells, rng):
    """The bit at the told cell, for a fresh kit."""
    n, lo = len(theta), 0
    for at, size, keep, to in C.digits:
        j = rng.integers(size, size=n)
        lo = lo + (np.where(rng.integers(2 ** 47, size=n) < np.array(keep)[j], j, np.array(to)[j]) << at)
    o, hi = rng.integers(2 ** RING, size=n), np.minimum(rng.geometric(1 - C.step / 2 ** 47, n) - 1, C.G)
    j = np.ceil(C.G * ((-theta / C.L + (o - lo) / 2 ** RING - cells / C.G) % 1 + C.up / 2 ** 40)).astype(np.int64)
    return ((o >> C.low) - j - C.k0 - 1) % C.G + C.k0 + 1 - C.G + hi >= 0


def gather(job):
    row, cells, count, seed = job
    C, rng, num, den, got, tried = ROWS[row], np.random.default_rng(seed), 0, 0, 0, 0
    cut = [t.xs[np.searchsorted(np.cumsum(t.p), (np.arange(2 ** 16) + .5) / 2 ** 16)].astype(np.float32) for t in C.tab]
    noise = ((C.T2 - C.f) * (C.V2 + (Q / 2 ** C.r) ** 2 / 12)) ** .5
    while got < count:
        c = np.zeros((256, 256))
        np.put_along_axis(c, np.argpartition(rng.random((256, 256), np.float32), 49, 1)[:, :49], rng.choice((-1, 1), (256, 49)), 1)
        F = ft(c)
        F = F[(back(abs(F) ** 2)[:, 1:128] ** 2).sum(1) < FILTER + .5]
        nu = np.rint(back(F[:, None] * SPECTRUM)).reshape(len(F), -1)
        x1, x2 = (t[rng.integers(2 ** 16, size=(len(F), n), dtype=np.uint16)] for t, n in zip(cut, (1280, 1536)))
        a, b = nu[:, :1280], nu[:, 1280:]
        theta = -((x1 * a).sum(1) + WU * (x2 * b).sum(1) + ((a * a).sum(1) + WG * (b * b).sum(1)) / (2 * C.d1)) / (C.var * C.d1)
        keep = np.flatnonzero(verdicts(C, theta, cells, rng))
        z = C.d2 * x2[keep] + b[keep] + noise * rng.standard_normal((len(keep), 1536), np.float32)
        num, den = num + (F[keep, None].conj() * ft(z.reshape(-1, 6, 256))).sum(0), den + (abs(F[keep]) ** 2).sum(0)
        got, tried = got + len(keep), tried + len(F)
    return num, den, got, tried


def signs(s1):
    rng, mu = np.random.default_rng(5), message_representative(KEY.pk, b"never approved")
    for _ in range(300 if abs(s1).max() <= 4 else 0):
        y = rng.integers(1 - 2 ** 19, 2 ** 19, 1280)
        w1, ct, ch, _ = challenge(mu, rd(KEY.A.times(y % Q)))
        if KEY.finish(b"never approved", y + times(ch, s1), w1, ct, ch):
            return True
    return False


def play(row, cells, count):
    """Positions tried, the scale, the right coefficients of s2, and whether the key signs."""
    with Pool(4) as pool:
        num, den, got, tried = (sum(x) for x in zip(*pool.map(gather, [(row, cells, count // 16, i) for i in range(16)])))
    est = back(num / den).ravel()
    rough = np.std(est) / (20 / 3) ** .5
    scale = min(rough * np.linspace(.9, 1.1, 401), key=lambda s: np.mean((est / s - np.rint(est / s)) ** 2))
    s2 = np.clip(est / scale, -4, 4)
    at = np.argsort(abs(s2 - np.rint(s2)))[:1280]
    s1 = solve((KEY.A.low.astype(np.int64) + (KEY.A.high.astype(np.int64) << 11))[at] % Q, (KEY.t[at] - np.rint(s2[at]).astype(np.int64)) % Q).ravel()
    return log2(tried), est @ KEY.s[1280:] / (KEY.s[1280:] @ KEY.s[1280:]), int((np.rint(s2) == KEY.s[1280:]).sum()), signs(centre(s1, Q))


if __name__ == "__main__":
    bad = 0
    print("log2 of the positions; slope on s2; right coefficients of s2, of 1,536; whether the key signs")
    for text, row, cells, bits, want in (("few signers, row 3s, 2^21 responses on a D told 13 of 32 cells lower", "3s", 13, 21, True), ("outside signers, row 3, 2^21.5 responses on a D told 52 of 128 cells lower", "3", 52, 21.5, True),
                                         ("control: row 3s, 2^19 responses on the true D", "3s", 0, 19, False)):
        a = play(row, cells, int(2 ** bits))
        good = a[3] == want and (a[2] > 1530 if want else abs(a[1]) < .2 and a[2] < 300)
        bad += not good
        print(("ok   " if good else "FAIL ") + "%s: %.1f; %.1f; %d; %s" % (text, a[0], abs(a[1]), a[2], a[3]), flush=True)
    sys.exit(bad)
