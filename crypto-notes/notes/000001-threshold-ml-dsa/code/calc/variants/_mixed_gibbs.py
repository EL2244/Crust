"""Paley's matrix, and a Gibbs sampler for the signs of a term that rows of this matrix mix."""
import math

import numpy as np
from numba import njit


def paley(q):
    """The Hadamard matrix of order q + 1, for a prime q that is 3 mod 4, as in specs/signs-on-lines.md."""
    chi = -np.ones(q, np.int8)
    chi[np.arange(q) ** 2 % q] = 1
    had = np.ones((q + 1, q + 1), np.int8)
    had[1:, 1:], had[1:, 0] = np.lib.stride_tricks.sliding_window_view(np.tile(chi, 2), q)[q:0:-1], -1
    return had


@njit(fastmath=True)
def sweep(m, size, eps, res, sweeps, seed):
    """The term at place i is the sum over k of m[k, i] size[i] eps[k], and res[i] is size[i] times the view less the term."""
    np.random.seed(seed)
    square = size * size
    norm = square.sum()
    for _ in range(sweeps):
        for k in range(m.shape[0]):
            h = eps[k] * norm
            for i in range(m.shape[1]):
                h += m[k, i] * res[i]
            new = 1.0 if np.random.random() < 1 / (1 + math.exp(-2 * h)) else -1.0
            if new != eps[k]:
                for i in range(m.shape[1]):
                    res[i] -= (new - eps[k]) * m[k, i] * square[i]
                eps[k] = new


def mixer(had, n, th, rng):
    """Rows of had that rng picks, as one line for each sign, and the size of an entry at each place, for groups of n places with shares th."""
    return np.ascontiguousarray(had[rng.permutation(len(had))[:sum(n)]].T), np.repeat(np.sqrt(np.array(th) / len(had)), n)


def chain(m, size, rng, run, parts=2, cold=False):
    """One view, and a chain that starts at its true signs, or at random ones (cold). Gives the means of the piece over parts of 300 sweeps, with 250 sweeps
    before the first part (750 if cold) and 100 between parts, and the overlap of the last signs with the true ones."""
    eps, res, means = rng.choice([-1.0, 1.0], m.shape[0]), rng.standard_normal(m.shape[1]) * size, []
    true = eps.copy()
    if cold:
        eps = rng.choice([-1.0, 1.0], m.shape[0])
        res += (true - eps) @ m * size**2
    for part in range(parts):
        sweep(m, size, eps, res, 100 if part else 750 if cold else 250, 8500 + 500 * part + run if part else run)
        total = np.zeros(m.shape[1])
        for j in range(60):
            sweep(m, size, eps, res, 5, 1000 * run + 100 * part + j + 50)
            total += res
        means.append(total / 60 / size)
    return means, eps @ true / len(eps)
