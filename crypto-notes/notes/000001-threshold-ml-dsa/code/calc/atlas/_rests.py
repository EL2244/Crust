"""The variance of the part of a key that one signer tests (its rest), in units of the variance that stays hidden.

The key is a sum of pieces, one for each set of T - 1 parties that lack it, and a signer's share splits each piece evenly
among the signers that hold it (ideas/test-split/rime-wider.md). Groups of parties may hold noisy sums of the pieces that all of them
hold. A signer subtracts the best linear function of its own sums and tests what is left. The precision of the hidden part
is divided between its prior and the sums of each size, and the search finds the division with the shortest rest.
"""
from math import comb

import numpy as np
from scipy.optimize import minimize


def least(value, sizes):
    """The least value over divisions of the precision, from three fixed starts."""
    def of(x):
        weights = np.exp(x - x.max())
        return value(weights / weights.sum())
    runs = [minimize(of, np.random.default_rng(seed).normal(size=sizes + 1), method="Powell", options=dict(xtol=1e-4, ftol=1e-9))
            for seed in range(3)]
    return min(run.fun for run in runs)


def residual(mass, target, features, noise):
    """Least squares: what is left of target, under the weights mass, after the features with their noise are subtracted."""
    rows = np.vstack([(features * np.sqrt(mass)).T, np.diag(np.sqrt(noise))])
    rows /= np.linalg.norm(rows, axis=0)
    goal = np.concatenate([target * np.sqrt(mass), np.zeros(len(noise))])
    return float(((rows @ np.linalg.lstsq(rows, goal, rcond=None)[0] - goal) ** 2).sum())


def rest(signers, threshold, parties, corrupt, sizes=()):
    """signers >= threshold parties sign, corrupt parties are corrupt, and groups of the given sizes hold sums."""
    holders, idle = parties - threshold + 1, parties - signers
    hidden = comb(parties - corrupt, holders)                       # pieces that no corrupt party holds
    away = np.arange(max(0, holders - signers), min(idle, holders - 1) + 1)   # holders of a piece that do not sign
    count = np.array([comb(idle, j) * comb(signers - 1, holders - 1 - j) for j in away], float) / hidden
    part = 1 / (holders - away)
    if not sizes:
        return float((count * part ** 2).sum())
    features, groups, kind = [], [], []
    for index, size in enumerate(sizes):
        for inside in range(size):
            outside = size - 1 - inside
            number = comb(signers - 1, inside) * comb(idle, outside)
            if number:
                features.append([comb(holders - 1 - j, inside) * comb(j, outside) for j in away])
                groups.append(number)
                kind.append(index)
    features, groups = np.array(features, float), np.array(groups, float)
    # All honest groups of one size show the hidden sum with weight C(holders, size), through the sum of their noises.
    cost = np.array([comb(holders, size) ** 2 / comb(parties - corrupt, size) for size in sizes])
    return least(lambda w: residual(count / max(w[0], 1e-9), part, features, groups * (cost / np.maximum(w[1:], 1e-12))[kind]), len(sizes))
