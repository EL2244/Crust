"""The chance that an honest run of Graupel's key generation fails one of the checks K1 to K4 (specs/graupel-keygen.md, section 6).

Each tested vector has 512 values, a projection by the ternary matrix plus a mask. Given the projected vector x, the rows are
independent and a value has the variance |x|^2 / 2 plus that of the mask. The count takes such a value as normal and averages
the chi-square tail over the norm of x. Chernoff's bound stands beside it. Given the norm, this bound also holds for the
ternary matrix and the tables' draws, whose tails lie under normal ones. Chances of groups and checks are added.
"""
import contextlib
import io
import math
from pathlib import Path

import numpy as np
from scipy.stats import chi2, norm

ROWS, LENGTH = 512, 61440
SQUARED = {"long": 42193**2, "seed": 2665511**2, "tie": 2**75, "K2": 2**63, "K3": 2**69}  # Table 5 and step 3 of round 26
limit = lambda kind, t: 88 * t * SQUARED[kind] / 128


def constants():
    """The names of keygen.py up to Lemma 7, without its draws of keys."""
    path = Path(__file__).resolve().parent / "keygen.py"
    names = {"__file__": str(path), "__name__": "keygen"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(path.read_text().split('print("== Lemma 7')[0].replace("range(50)", "range(0)"), names)
    return names


def tail(bound, energy, count, mask):
    """The normal count and Chernoff's bound on 512 squares passing bound. The projected vector has count entries and the mean squared norm energy."""
    if count:
        y = np.linspace(max(1 - 12 * math.sqrt(2 / count), 1e-9), 1 + 12 * math.sqrt(2 / count), 4001)
        weight = chi2.pdf(y * count, count)
    else:  # energy bounds the squared norm
        y, weight = np.ones(1), np.ones(1)
    ratio = bound / (ROWS * (energy * y / 2 + mask))
    both = chi2.sf(ROWS * ratio, ROWS), np.where(ratio > 1, np.exp(-ROWS / 2 * (ratio - 1 - np.log(ratio))), 1)
    return np.array([weight @ x / weight.sum() for x in both])


def parts(k, t):
    """Mean squared norm, entries and variance of the mask for the three kinds of group, summed over t uploaders."""
    var = lambda name: t * float(k["dev"](name)) ** 2
    rounding = t * (float(k["SG"]) ** 2 + 1 / 12) + 1 / 12  # each part of Gamma is a noisy rounding, and the public part a plain one
    return {"long": (LENGTH * var("row error"), LENGTH, var("projection mask, long")),
            "seed": (LENGTH * var("seed error"), LENGTH, var("projection mask, seed")),
            "tie": (128 * 2**48 * rounding, 128, var("tie, low limb") + 2**32 * var("tie, high limb"))}


def fails(k, t, runs, digits, move):
    """Chances to fail K1, K2, K3 and K4, each as (normal count, Chernoff's bound). runs lists the long and seed groups of each run of
    the engine, the first with the tie, and move bounds what the secrets add to a digit sum."""
    var = lambda name: t * float(k["dev"](name)) ** 2
    group = {kind: tail(limit(kind, t), *x) for kind, x in parts(k, t).items()}
    k1, k2, most = group["tie"].copy(), np.zeros(2), 0
    for i, (long, seed) in enumerate(runs):
        k1 += long * group["long"] + seed * group["seed"]
        masks = [(long, var("projection mask, long")), (seed, var("projection mask, seed")), (i == 0, var("tie, low limb")), (i == 0, var("tie, high limb"))]
        energy = sum(ROWS * n * v for n, v in masks)
        k2 += tail(limit("K2", t), energy, energy**2 / sum(ROWS * n * v * v for n, v in masks), var("m2"))
        most = max(most, energy)
    k3 = tail(limit("K3", t), float(k["u2"]), 0, var("m3"))  # u2 bounds the squared norm of u
    room = (math.sqrt(183 * 2**70 * t) - float(move)) / math.sqrt(var("mask on a digit") + most)
    return {"K1": k1, "K2": k2, "K3": k3, "K4": digits * np.array([2 * norm.sf(room), 2 * math.exp(-room * room / 2)])}
