"""How wide must a Gaussian piece be to be covered by the stock distribution convolved with another distribution?

Run: python3 uniform_smoothing.py   (a few seconds)
A reduction from stock MLWE can add any independent noise chi to the stock secret. If every mass of a discrete
Gaussian P is at most r times that of (stock * chi), then each event under P has at most r^n times its chance under
(stock * chi), for n coordinates. A linear programme finds the least r. Only block 2 is counted, since block 1 can be
wide at little cost (its weight in the shift's length is 1/32).
"""
from math import log2

import numpy as np
from scipy.optimize import linprog


def least_ratio(eta, var):
    half = int(9 * var**0.5) + eta
    x = np.arange(-half, half + 1)
    p = np.exp(-x**2 / (2 * var))
    p /= p.sum()
    m = len(x) + 2 * eta
    conv = np.zeros((len(x), m))
    for i in range(len(x)):
        conv[i, i:i + 2 * eta + 1] = 1 / (2 * eta + 1)
    scale = np.convolve(p, np.ones(2 * eta + 1) / (2 * eta + 1))  # unknowns and rows are scaled to be near 1
    res = linprog(scale, A_ub=-conv * scale / p[:, None], b_ub=-np.ones(len(x)), bounds=(0, None), method="highs")
    return res.fun


for eta, n in ((4, 1536), (2, 2048)):
    stock = eta * (eta + 1) / 3
    for times in (2, 3, 3.5, 4, 4.5, 5, 6):
        print(f"eta {eta}, variance {times} times stock: {n * log2(least_ratio(eta, times * stock)):.1f} bits over {n}")
