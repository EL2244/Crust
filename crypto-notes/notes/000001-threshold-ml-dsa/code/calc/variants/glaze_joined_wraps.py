"""A rest on the grid that is kept modulo q (proofs/glaze-joined-keys.md, section 7, the rule on rests).

Run: python3 glaze_joined_wraps.py   (about two minutes on four cores)
1. The mean number of entries of a scaled rest past q/2, on each row with N > T, at the scale D' = 64 D. 2. On row 213, 2,000 rests and their centred residues modulo q
under GridCheck, in the integers of specs/reference/glaze_joined_late.py, and under the test on short rests of specs/glaze-joined.md, section 3. The check forms kappa from
the residue, as Keys does on a stored rest. A load that compares kappa with that of the whole rest refuses. 3. Releases of one honest signer that tests the residue x' of
its rest x, beside 16 corrupt ones. The reader holds the share less x, which the games hand out (K4) and a coalition does not hold. The response less c times this vector
is a centred nonce plus c (x - x'), and least squares over the releases estimates x - x'. Ideal: rests are normal at the variance of their class, as in the rates of the rows, and rounded to the
scale; the joint test is exact, so the nonce plus c x' is normal at the deviation of one signer. Challenges are sparse and admissible.
Controls: a rest wider by 15% fails GridCheck, a residue modulo q/4 fails the test on short rests, and releases on a whole rest show no place.
"""
import sys
from importlib import import_module
from math import log, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import norm

from _glaze_joined import NARROWER, ROWS, Q

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
J, grid_check = import_module("glaze_joined"), import_module("glaze_joined_late").grid_check

ROW = next(r for r in ROWS if r.no == 213)
SCALE, SHORT, WRITTEN = 64 * ROW.scale, 2402, J.Row(213, (3, 192))  # SHORT: the number v of the test on short rests for 17 signers at 17 of 25
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
deviations = lambda r: [64 * r.scale * w / 1000 * sqrt(r.rest) for w in r.widths]
residue = lambda x, p=Q: (x + p // 2) % p - p // 2
roots = lambda a: np.fft.fft(a * TWIST)


def rest(seed, more=1.0):
    return np.rint(np.random.default_rng(seed).standard_normal((11, 256)) * np.repeat(deviations(ROW), (5, 6))[:, None] * more).astype(np.int64)


def long_enough(x):
    return all(sum(int(v) ** 2 for v in part.ravel()) >= 256 * len(part) * (w * SCALE) ** 2 * SHORT // 10 ** 9 // 2 for part, w in zip((x[:5], x[5:]), ROW.widths))


def tested(seed):
    x = rest(seed)
    whole, cut = (grid_check(WRITTEN, y.tolist(), SCALE) for y in (x, residue(x)))
    return (x != residue(x)).sum(), bool(whole) and long_enough(x), bool(cut) and long_enough(residue(x)), whole != cut


def releases(seed, count=2 ** 15, batch=2 ** 11):
    """Sums at the roots over these releases: conj(c) z for the residue and for the whole rest, and |c|^2."""
    rng, x = np.random.default_rng(seed), rest(0)[:5]
    offset, sums = roots((x - residue(x)) / SCALE), np.zeros((3, 5, 256), complex)
    for _ in range(count // batch):
        c = np.zeros((7 * batch, 256))
        np.put_along_axis(c, np.argpartition(rng.random(c.shape), ROW.fmt.tau, 1)[:, :ROW.fmt.tau], rng.choice([-1.0, 1.0], (len(c), ROW.fmt.tau)), 1)
        c = roots(c)
        c = c[(abs(c) ** 4).mean(1) - ROW.fmt.tau ** 2 <= ROW.fmt.spread ** 2][:batch, None]
        assert len(c) == batch
        nonce = roots(np.rint(rng.standard_normal((batch, 5, 256)) * ROW.dev1 / sqrt(ROW.signers)))
        sums += [(c.conj() * (nonce + c * offset)).sum(0), (c.conj() * nonce).sum(0), np.repeat((abs(c) ** 2).sum(0), 5, 0)]
    return sums


if __name__ == "__main__":
    print("1. row | q/2 in deviations of an entry, on both parts | entries past q/2 in the mean")
    for r in ROWS + NARROWER:
        if r.n > r.t:
            at = [Q / 2 / d for d in deviations(r)]
            mean = np.logaddexp(*(log(2 * n) + norm.logsf(a) for n, a in zip(r.sizes, at))) / log(2)
            print("  %d | %.1f, %.1f | %s" % (r.no, *at, "%.1f" % 2 ** mean if mean > 0 else "2^%.0f" % mean if mean > -999 else "under 2^-999"))
    with Pool() as pool:
        seen, sums = np.array(pool.map(tested, range(2000), 20)), np.cumsum(pool.map(releases, range(1, 17), 1), 0)
    wraps = seen[:, 0]
    print("2. row 213, %d rests | entries past q/2: mean %.1f +- %.1f, least %d, most %d | pass both tests: rests %d, residues %d | residues with another kappa: %d"
          % (len(seen), wraps.mean(), wraps.std(ddof=1) / sqrt(len(seen)), wraps.min(), wraps.max(), *seen[:, 1:].sum(0)))
    wide, narrow = sum(bool(grid_check(WRITTEN, rest(s, 1.15).tolist(), SCALE)) for s in range(20)), sum(long_enough(residue(rest(s), Q // 4)) for s in range(20))
    print("  controls on 20 rests: wider by 15%%, %d pass GridCheck; modulo q/4, %d pass the test on short rests" % (wide, narrow))
    ok = SHORT == int(1000 * ROW.rest) and wide == narrow == 0 and seen[:, 1:].all()
    x = rest(0)[:5]
    true, half = np.sign(x - residue(x)), Q / SCALE / 2
    print("3. an offset of q/D' = %.1f at %d of 1,280 places: releases | deviation of the estimate, by formula and seen; the offset in deviations | estimates past half of it: places with their sign, other places | control, a whole rest"
          % (2 * half, abs(true).sum()))
    for parts in (1, 4, 16):
        cut, whole = ((np.fft.ifft(s / sums[parts - 1][2]) / TWIST).real for s in sums[parts - 1][:2])
        shown = np.sign(cut) * (abs(cut) > half)
        noise = ROW.dev1 / sqrt(ROW.signers * ROW.fmt.tau * (parts << 15))
        print("  2^%d | %.1f, %.1f; %.1f | %d, %d | %d" % (log(parts << 15, 2) + 0.5, noise, whole.std(), 2 * half / noise, (shown * true > 0).sum(), (shown != 0)[true == 0].sum(), (abs(whole) > half).sum()))
    ok = ok and (shown == true).all() and not (abs(whole) > half).any()
    print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
