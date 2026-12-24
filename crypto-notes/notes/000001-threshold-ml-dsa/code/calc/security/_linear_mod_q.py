"""Elimination modulo q = 8380417 in blocks of columns, for systems with a thousand or more unknowns."""
import numpy as np

Q, BLOCK = 8380417, 64


def times(A, B):
    """A B mod q for entries in [0, q) and at most 2^18 terms a sum. Each sum of floats stays under 2^53, so it is exact."""
    B = B.astype(np.float64)
    part = lambda x: (x.astype(np.float64) @ B).astype(np.int64) % Q
    return (part(A >> 12) * 4096 + part(A & 4095)) % Q


def pivots(P):
    """Rows and columns of a largest invertible block of P."""
    P, rows, cols = P.copy(), [], []
    left = np.ones(len(P), bool)
    for c in range(P.shape[1]):
        found = np.flatnonzero(left & (P[:, c] != 0))
        if len(found):
            r = found[0]
            rows.append(r), cols.append(c)
            left[r] = False
            P[left, c:] = (P[left, c:] - P[left, c, None] * (P[r, c:] * pow(int(P[r, c]), -1, Q) % Q)) % Q
    return rows, cols


def invert(B):
    W = np.c_[B, np.eye(len(B), dtype=np.int64)]
    for c in range(len(B)):
        r = c + np.flatnonzero(W[c:, c])[0]
        W[[c, r]] = W[[r, c]]
        W[c] = W[c] * pow(int(W[c, c]), -1, Q) % Q
        f = W[:, c].copy()
        f[c] = 0
        W = (W - f[:, None] * W[c]) % Q
    return W[:, len(B):]


def reduce(W, n):
    """Clears the first n columns. Gives the rank there, and the rows with the pivot rows first, in the order of their columns."""
    W, top = W % Q, 0
    for at in range(0, n, BLOCK):
        rows, cols = pivots(W[top:, at:min(at + BLOCK, n)])
        if rows:
            rest = np.setdiff1d(np.arange(len(W) - top), rows)
            W[top:] = W[top + np.r_[rows, rest].astype(np.int64)]
            cols, end = at + np.array(cols), top + len(rows)
            W[top:end, at:] = times(invert(W[top:end, cols]), W[top:end, at:])
            for part in (slice(0, top), slice(end, None)):
                W[part, at:] = (W[part, at:] - times(W[part, cols], W[top:end, at:])) % Q
            top = end
    return top, W


def solve_all(M, Y):
    """The solutions of M x = y for the columns y of Y, as rows, from pivot rows. None if M lacks full column rank."""
    rank, W = reduce(np.c_[M, Y], M.shape[1])
    return W[:rank, M.shape[1]:].T if rank == M.shape[1] else None


def without(W, n):
    """The rows in the span of W that are 0 in the first n columns, less these columns."""
    rank, W = reduce(W, n)
    return W[rank:, n:]
