"""The signs in Lemma 1, at a toy size with no security.

Encrypt two bits as X = A Y - x G, evaluate NAND as -G - X1 G^{-1}(-X2), take the column that
serves as a cell, add the mask A rho, and decrypt with s = (r, -1).
"""

import random

n, a, B = 1, 24, 2
q = 1 << a
width = 3 * a  # columns of G for each row
m = (n + 1) * width
rng = random.Random(1)


def mul(X, Y):
    columns = list(zip(*Y))
    return [[sum(x * y for x, y in zip(row, col)) % q for col in columns] for row in X]


def sub(X, Y):
    return [[(x - y) % q for x, y in zip(r, t)] for r, t in zip(X, Y)]


def scale(c, X):
    return [[c * x % q for x in row] for row in X]


def binary(rows, cols):
    return [[rng.getrandbits(1) for _ in range(cols)] for _ in range(rows)]


G = [[pow(2, k - i * width, q) if k // width == i else 0 for k in range(m)] for i in range(n + 1)]


def G_inverse(X):
    """Binary decomposition: G * G_inverse(X) = X."""
    return [[(x >> (k % width)) & 1 for x in X[k // width]] for k in range(m)]


def keygen():
    r = [rng.randint(-B, B) for _ in range(n)]
    A = [[rng.randrange(q) for _ in range(m)] for _ in range(n)]
    A.append([(sum(r[i] * A[i][k] for i in range(n)) + rng.randint(-B, B)) % q for k in range(m)])
    return A, r + [-1]


def encrypt(A, x):
    return sub(mul(A, binary(m, m)), scale(x, G))


def nand(X1, X2):
    return sub(scale(-1, G), mul(X1, G_inverse(scale(-1, X2))))


def decrypt(s, cell):
    phase = sum(u * v for u, v in zip(s, cell)) % q
    return int(q // 4 <= phase < 3 * q // 4)


u0 = G_inverse([[0]] * n + [[q // 2]])
right = total = 0
for _ in range(25):
    A, s = keygen()
    for x in (0, 1):
        for y in (0, 1):
            column = mul(nand(encrypt(A, x), encrypt(A, y)), u0)
            mask = mul(A, binary(m, 1))
            cell = [(c[0] + t[0]) % q for c, t in zip(column, mask)]
            total += 1
            right += decrypt(s, cell) == 1 - x * y
print(f"NAND, cell, mask, decrypt: {right} of {total} right")
