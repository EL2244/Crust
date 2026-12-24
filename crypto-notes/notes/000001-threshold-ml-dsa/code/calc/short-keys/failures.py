"""How often a session fails, with honest signers and with T - 1 signers who stay just inside the response test.

The commitment is uniform, hashes are ideal and noise is continuous. Rates are in percent.
Run: python3 failures.py
"""
import math
from multiprocessing import Pool

import numpy as np
from scipy.stats import norm

from _plays import PLAYS, cheated, honest, spikes
from _ring import steered
from _rows import FLURRY, NILAS, flurry, nilas, width

N = 6000


def nilas_job(t):
    rng, row = np.random.default_rng(t), nilas(t)
    low = steered(rng, N, row["R"])
    out = [honest(rng, low, row, t, t)] + [cheated(rng, low[: N // 2], row, p) for p in PLAYS]
    return f"{t} " + " ".join(f"{x:.1f}" for x in out) + f" {spikes(row):.0e}"


def offsets_job(k):
    rng, row = np.random.default_rng(1000 + k), nilas(17)
    low = steered(rng, 3000, row["R"], k)
    return f"{k} " + " ".join(f"{honest(rng, low, row, 17, 17, s):.1f}" for s in (1.0, 1.1, 1.2, 1.3))


def flurry_job(cell):
    t, n = cell
    rng, row = np.random.default_rng(2000 + n), next(f for f in map(flurry, FLURRY) if f["n"] >= n)
    low = steered(rng, 3000, row["R"])
    long = lambda s: 256000 * norm.sf(524092 / math.sqrt(s * width(row["y1"]) ** 2 + n * 49 * width(row["s1"]) ** 2))
    return f"{t} {n} " + " ".join(f"{honest(rng, low, row, s, n) + long(s):.1f}" for s in (n, t))


def control(_):
    rng, row = np.random.default_rng(3), nilas(17)
    return cheated(rng, steered(rng, 300, row["R"]), row, ("t0", 128, True), rotate=False)


if __name__ == "__main__":
    pool = Pool()
    jobs = [pool.map_async(f, a) for f, a in ((nilas_job, NILAS), (offsets_job, (1, 4, 16, 64, 256)),
            (flurry_job, ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100))), (control, (0,)))]
    print("Nilas: T, honest; cheaters with Gaussian, flat, or 15, 24, 48 roots of t0; one root with no spectral test; spikes in z (a union bound)")
    print(*jobs[0].get(), sep="\n")
    print("\nOffsets in Steer at T = 17: number, honest failures with y' scaled by 1.0, 1.1, 1.2, 1.3")
    print(*jobs[1].get(), sep="\n")
    print("\nFlurry: T, N, honest failures with N and with T signers")
    print(*jobs[2].get(), sep="\n")
    print(f"\ncontrol: aligned cheaters with no rotation must always spoil: {jobs[3].get()[0]:.0f}")
