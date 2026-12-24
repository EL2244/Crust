"""A form other than the specified Varve tests long vectors on weighted sums. Raw weights from a known source let
a false share pass.

Run: python3 randomness-varve-weights.py
Models: the opening of 226 shared values modulo 3329 at degree f. A receiver folds the vector of each sender into 21
sums under weights of its own. It looks for 2f + 1 senders whose sums lie on polynomials of degree f, and opens the
values from the lowest f + 1 of them. The f liars have the lowest numbers, and know the receiver's source.
Controls: the weights hash a lasting secret beside the bytes of the source, or the receiver reads each column with no
weights, as Varve does.
"""
from hashlib import shake_256
from itertools import combinations

import numpy as np

P, LONG, SUMS = 3329, 226, 21


def values(count, *what):
    return np.frombuffer(shake_256(repr(what).encode()).digest(4 * count), dtype="<u4").astype(np.int64) % P


def through(xs, rows, at):
    total = 0
    for x, row in zip(xs, rows):
        weight = 1
        for other in xs:
            if other != x:
                weight = weight * (at - other) * pow(x - other, -1, P) % P
        total = (total + weight * row) % P
    return total


def kernel(m):
    """A nonzero vector that the matrix maps to zero."""
    m, pivots = m.copy(), []
    for row in range(len(m)):
        column = int(np.nonzero(m[row])[0][0])
        m[row] = m[row] * pow(int(m[row, column]), -1, P) % P
        for other in range(len(m)):
            if other != row:
                m[other] = (m[other] - m[other, column] * m[row]) % P
        pivots.append(column)
    free = next(c for c in range(m.shape[1]) if c not in pivots)
    out = np.zeros(m.shape[1], dtype=np.int64)
    out[free], out[pivots] = 1, -m[:, free] % P
    return out


def receive(f, sent, fold):
    """The honest receiver."""
    folded = {j: fold(row) for j, row in sent.items()}
    for base in combinations(sent, f + 1):
        fit = [j for j in sent if (through(base, [folded[i] for i in base], j) == folded[j]).all()]
        if len(fit) >= 2 * f + 1:
            return through(fit[:f + 1], [sent[j] for j in fit[:f + 1]], 0)


for n in (4, 7, 10):
    f, source, secret = (n - 1) // 3, f"bytes {n}", f"secret {n}"
    rows = [values(LONG, "coefficient", n, d) for d in range(f + 1)]
    sent = {j: sum(pow(j, d, P) * rows[d] for d in range(f + 1)) % P for j in range(1, n + 1)}
    weights = lambda *seed: values(SUMS * LONG, "weights", *seed).reshape(SUMS, LONG)
    lie = kernel(weights(source))
    for j in range(1, f + 1):
        sent[j] = (sent[j] + j * lie) % P
    folds = {"raw weights": lambda row: weights(source) @ row % P,
             "hashed weights": lambda row: weights(source, secret) @ row % P, "no weights": lambda row: row}
    wrong = {name: int((receive(f, sent, fold) != rows[0]).sum()) for name, fold in folds.items()}
    assert wrong["raw weights"] > 0 and wrong["hashed weights"] == wrong["no weights"] == 0
    print(f"N = {n}, f = {f}: false values among the {LONG} opened:", ", ".join(f"{k} with {name}" for name, k in wrong.items()))
