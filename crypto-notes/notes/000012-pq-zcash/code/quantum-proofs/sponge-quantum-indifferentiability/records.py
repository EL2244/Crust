#!/usr/bin/env python3
"""Lemmas 8 and 9 and one step of Theorem 4, as exact norms on the permutations of N points."""

import itertools
from math import factorial

import numpy as np
from scipy.linalg import null_space


def records(X, Y, t):
    return [frozenset(zip(d, i)) for d in itertools.combinations(X, t) for i in itertools.permutations(Y, t)]


def harmonic(X, Y, t):
    """An orthonormal basis of the harmonic vectors of size t (Definition 5), as columns."""
    R = records(X, Y, t)
    sums = {}
    for i, I in enumerate(R):
        for x, y in I:
            for line in (("row", x), ("column", y)):
                sums.setdefault((I - {(x, y)}, line), []).append(i)
    A = np.zeros((len(sums), len(R)))
    for row, members in enumerate(sums.values()):
        A[row, members] = 1
    return R, null_space(A) if t else np.eye(1)


def gram(N, left, right):
    """The inner products of v_I and v_J, by counting the permutations that extend both."""
    G = np.zeros((len(left), len(right)))
    for i, I in enumerate(left):
        for j, J in enumerate(right):
            both = I | J
            if len({x for x, _ in both}) == len({y for _, y in both}) == len(both):
                G[i, j] = factorial(N - len(both)) / (factorial(N - len(I)) * factorial(N - len(J))) ** 0.5
    return G


def compression(N, basis, x):
    """pC_x on the span of the given records."""
    number = {I: i for i, I in enumerate(basis)}
    C = np.eye(len(basis))
    for J in basis:
        free = [y for y in range(N) if all(y != b for _, b in J)]
        if all(a != x for a, _ in J) and J | {(x, free[0])} in number:
            z = np.zeros(len(basis))
            z[number[J]] = 1
            z[[number[J | {(x, y)}] for y in free]] = -len(free) ** -0.5
            C -= np.outer(z, z)
    return C


def main(N, q):
    points, x = range(N), 0
    eta = q * q / ((N - 2 * q) * (N - 3 * q))
    # all records of size at most q, and those of size q + 1 that are defined at x
    basis = [I for t in range(q + 1) for I in records(points, points, t)]
    basis += [I for I in records(points, points, q + 1) if any(a == x for a, _ in I)]
    number = {I: i for i, I in enumerate(basis)}
    G = gram(N, basis, basis)

    def embed(blocks):
        """Columns in the space of records, and the same columns scaled as Psi scales them."""
        plain = np.zeros((len(basis), sum(B.shape[1] for _, B, _ in blocks)))
        scale, at = [], 0
        for R, B, factor in blocks:
            plain[np.ix_([number[I] for I in R], range(at, at + B.shape[1]))] = B
            scale += [factor] * B.shape[1]
            at += B.shape[1]
        return plain, plain * np.array(scale)

    V, PsiV = embed([(*harmonic(points, points, t), ((N - t) / N) ** 0.5) for t in range(q + 1)])
    blocks = []
    for t in range(q + 1):
        for y in points:
            R, B = harmonic([a for a in points if a != x], [b for b in points if b != y], t)
            blocks.append(([I | {(x, y)} for I in R], B, ((N - 1 - t) / (N - 1)) ** 0.5))
    W, PsiW = embed(blocks)

    spectrum = lambda P: np.linalg.eigvalsh(P.T @ G @ P)
    a, b = spectrum(PsiV), spectrum(PsiW)
    # least squares for Psi^x Lambda = Psi
    Lambda = W @ np.linalg.solve(PsiW.T @ G @ PsiW, PsiW.T @ G @ PsiV)
    residual = np.linalg.eigvalsh(
        PsiV.T @ G @ PsiV - PsiV.T @ G @ PsiW @ np.linalg.solve(PsiW.T @ G @ PsiW, PsiW.T @ G @ PsiV)
    )
    gap = np.linalg.norm(Lambda - compression(N, basis, x) @ V, 2) ** 2
    print(
        "N %d q %d  Lemma 8: spectrum in [%.4f, %.4f] and [%.4f, %.4f], bound %.4f  Lambda exists: %s"
        "  Lemma 9: %.4f, bound %.4f, times N - 1: %.3f"
        % (
            N,
            q,
            a[0],
            a[-1],
            b[0],
            b[-1],
            1 + eta,
            abs(residual).max() < 1e-9,
            gap,
            (1 / (N - 1) + 4 * eta) * (1 + eta) ** 0.5,
            gap * (N - 1),
        ),
        flush=True,
    )


if __name__ == "__main__":
    for N, q in ((4, 1), (5, 1), (6, 1), (8, 1), (10, 1), (12, 1), (7, 2)):
        main(N, q)
