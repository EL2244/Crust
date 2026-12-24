"""The split of clear Rime: the two least holders in the signer set take half of a piece each, and a sole holder all of it.

It differs from the even split only where a piece has three holders or more. use() makes the fitting tools take it.
Run: python3 _halves.py   (fits the rows of 3 of 5 again, and writes _rows_halves.json)
"""
import json
import os
from itertools import combinations
from multiprocessing import Pool

import numpy as np

import _fit
import _keycheck
import _renyi
import _simulate


def denominator(t, n, signers=None): return 1 if n == t else 2


def weights(t, n, signers=None):
    d, out = denominator(t, n), []
    for s in combinations(range(n), t):
        for i in s:
            carriers = [[j for j in s if j not in c][:2] for c in combinations(range(n), t - 1)]
            out.append([d // len(x) * (i in x) for x in carriers])
    return np.array(out)


def use():
    _keycheck.weights = _fit.weights = _simulate.weights = weights
    _keycheck.denominator = _renyi.denominator = denominator


def job(name):
    use()
    return _fit.fit((name, None, 3, 5, 3000, 0.987, False, 32, "flags"), quiet=True)


if __name__ == "__main__":
    with Pool(2) as pool:
        json.dump(pool.map(job, (65, 87)), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "_rows_halves.json"), "w"), indent=0)
