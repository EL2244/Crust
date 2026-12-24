"""Moulin's nonce with no last sign: four shifts along one column of the mix read one entry, and real responses part from simulated ones (ideas/test-hidden/nonce-from-signs.md).

Run: python3 attacks-moulin-no-last-sign.py   (about three minutes on four cores; needs numpy and numba)

The game is that of proofs/moulin-rejection.md, section 2: the environment names shifts of length B, which challenges of a real key do not let it do. Lengths are in deviations of the nonce.
The move: the four shifts of a block are the four parts of b U e, for one column U e of the orthogonal mix and b = 2B. The log-ratios of the four tests add up to -b t - b^2/2, for t = <x, U e>.
So all four pass with chance g^4 exp(-b t - b^2/2), and then the responses show t + b under noise of variance 1/160. In the ideal game they pass with g^4 and show t under this noise.
With no last sign t is one entry of section 4.1 of specs/moulin-signing.md, since U is orthogonal, so these lines draw the entry and compute no mix.
With the signs D it is a sum over all entries, with weights from the transpose of U times D U.
The environment adds up the log-ratio of the two densities that hold with no sign. The judge gives the gap between the two games in deviations of this sum.
Ideal: the tests follow g e^theta with no clip. The control mixes 256 entries in place of 11,264, which smooths less.
"""
from math import comb, exp, log2, sqrt
from multiprocessing import Pool

import numba
import numpy as np

import _mldsa65 as m

WT = np.array((3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430))
WT2 = np.array((102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440))
B, G, NOISE, STEP, MIX = 0.05226282, 0.591, 1 / sqrt(160), 0.004, 256
SIGNS = 1 - 2 * (np.arange(2 ** 14)[:, None] >> np.arange(14) & 1)
ONES = np.array([bin(k).count("1") for k in range(128)])
ENTRY = np.stack([SIGNS @ (WT + k * WT2) / 2 for k in range(8)])
MASS = np.repeat([comb(7, k) / 2 ** 21 for k in range(8)], 2 ** 14)
assert round(11264 * (MASS * ENTRY.ravel() ** 2).sum()) == 472433829120
ENTRY /= sqrt((MASS * ENTRY.ravel() ** 2).sum())
b = 2 * B


def smoothed(at, mass):
    kernel = np.exp(-(np.arange(-200, 201) * STEP / NOISE) ** 2 / 2)
    return np.convolve(np.bincount(np.rint((at + 8) / STEP).astype(np.int64), mass, 4000), kernel / kernel.sum(), "same")


ideal, real = smoothed(ENTRY.ravel(), MASS), smoothed(ENTRY.ravel() + b, MASS * np.exp(-b * ENTRY.ravel() - b * b / 2))
known = (ideal > 1e-14) & (real > 1e-14)
RATIO = np.where(known, np.log(np.where(known, real, 1) / np.where(known, ideal, 1)), 0)
TOP = exp(6 * b)        # blocks that no value of t lets pass are counted and not drawn


@numba.njit
def play(seed, shown, shifted, signed, entry, ones, ratio):
    """Draws blocks until this many have four passes. Gives the blocks drawn, and the sum of the log-ratio and of its square."""
    np.random.seed(seed)
    a, drawn, got, total, square = np.empty(MIX), 0, 0, 0.0, 0.0
    while got < shown:
        drawn += 1
        if signed:
            for h in range(MIX):
                a[h] = 1.0 if np.random.random() < 0.5 else -1.0
            size = 1
            while size < MIX:
                for start in range(0, MIX, 2 * size):
                    for i in range(start, start + size):
                        a[i], a[i + size] = a[i] + a[i + size], a[i] - a[i + size]
                size *= 2
            t = 0.0
            for h in range(MIX):
                r = np.random.randint(0, 2 ** 21)
                t += a[h] / MIX * entry[ones[r >> 14], r & 16383]
        else:
            r = np.random.randint(0, 2 ** 21)
            t = entry[ones[r >> 14], r & 16383]
        if np.random.random() * TOP < (np.exp(-b * t - b * b / 2) if shifted else 1.0):
            u = t + (b if shifted else 0.0) + NOISE * np.random.randn()
            x = ratio[min(max(int(np.rint((u + 8) / STEP)), 0), 3999)]
            got, total, square = got + 1, total + x, square + x * x
    return drawn, total, square


def part(task):
    return play(*task, ENTRY, ONES, RATIO)


if __name__ == "__main__":
    loss = (real[known] * RATIO[known]).sum()
    print(f"no last sign, computed: distance 2^{log2(np.abs(real - ideal).sum() / 2):.1f} and divergence 2^{log2(loss):.1f} for a block with four passes; the theorem has a factor under 1 + 2^-58 for a block with four uses, before the root of order 512")
    with Pool(4) as pool:
        for kind, text, signed, log in (("too few", "no last sign", False, 18), ("event", "no last sign", False, 23), ("event", "no last sign", False, 25), ("control", "the last sign", True, 23)):
            runs = [np.sum(pool.map(part, [(64 * log + 16 * signed + 2 * k + shifted, 2 ** log // 4, shifted, signed) for k in range(4)]), 0) for shifted in (True, False)]
            gap = (runs[0][1] - runs[1][1]) / sqrt(sum(r[2] - r[1] ** 2 / 2 ** log for r in runs))
            blocks = log2(runs[0][0] / (TOP * G ** 4))
            m.report(kind, f"{text}, 2^{log} blocks with four passes among 2^{blocks:.1f}: a gap of {gap:.1f} deviations, by the count {0 if signed else sqrt(loss * 2 ** log):.1f}", gap > 4, ("told apart", "not told apart"))
