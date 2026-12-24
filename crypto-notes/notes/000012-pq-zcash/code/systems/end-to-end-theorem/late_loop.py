"""Lemma 2: the probability that the late loop ends with neither a witness nor a collision."""
from math import comb
import numpy as np


def failure(strata, a_star, lead, delta, schedule):
    """schedule[i] is j, the number of new columns kept from sample i.

    The last round's error is ((a_star - 1) / t)^t over the product of the strata's sizes.
    """
    t, A, E = len(strata), a_star + 2, a_star - lead + 2
    a, e = np.arange(A)[:, None], np.arange(E)[None, :]
    # few[s]: a sample agrees with the table and has at most s positions outside the a good ones.
    few = [np.minimum(1 - delta, comb(t, s) * (a / t) ** (t - s) * float(max(strata)) ** s / ((a_star - 1) / t) ** t)
           for s in range(max(schedule))]
    # F[a, e]: failure from any state with at least a good and at most e bad columns.
    F = (a - e < lead).astype(float)
    for j in reversed(schedule):
        P = np.ones((A + j, E + j))  # more bad columns than we track count as failure
        P[:A, :E], P[A:, :E] = F, F[-1]
        F, used = delta * P[:A, j:], 0
        for s in range(j):
            F += (few[s] - used) * P[s:A + s, :E]
            used = few[s]
        F += (1 - delta - used) * P[j:, :E]
        F = np.maximum.accumulate(np.maximum.accumulate(F[::-1], axis=0)[::-1], axis=1)
    return F[0, 0]


for t in (14, 16, 17, 18):
    strata = [2 ** 16 >> (node.bit_length() - 1) for node in range(t, 2 * t)]
    eta = failure(strata, 861, 698, 0.1, [2] * 300 + [1] * 512)
    print(f"cell proof, t = {t}, delta_0 = 0.1,  M = 812: {eta:.4f}")
for t, a_star, lead in ((23, 306, 196), (25, 307, 198), (26, 307, 198), (27, 307, 198)):
    eta = failure([256] * t, a_star, lead, 0.16, [2] * 140 + [1] * 100)
    print(f"key proof,  t = {t}, delta_0 = 0.16, M = 240: {eta:.4f}")
