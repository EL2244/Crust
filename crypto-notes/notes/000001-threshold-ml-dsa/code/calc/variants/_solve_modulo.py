"""Dense linear systems modulo a prime p below 2^28, by blocks. Entries are centred integers, and each product is exact in double precision."""
import numpy as np


def red(x, p): return x - np.rint(x / p) * p      # exact for integers below 2^52


def mm(a, b, p):
    out = 0.0
    for k in range(0, a.shape[1], 1024):
        x, y = np.asarray(a[:, k:k + 1024], float), np.asarray(b[k:k + 1024], float)
        hi = np.rint(y / 16384)
        out = red(out + red(x @ hi, p) * 16384 + x @ (y - hi * 16384), p)
    return out


def inverse(a, p):
    n = len(a)
    if n == 1:
        return red(np.array([[float(pow(int(a[0, 0]), -1, p))]]), p)
    h = n // 2
    i = inverse(a[:h, :h], p)
    u, v = mm(i, a[:h, h:], p), mm(a[h:, :h], i, p)
    j = inverse(red(a[h:, h:] - mm(a[h:, :h], u, p), p), p)
    w = mm(u, j, p)
    return np.block([[red(i + mm(w, v, p), p), -w], [-mm(j, v, p), j]])


def solve(A, p, step=512):
    """A has n rows and n + 1 columns of 32-bit integers, and is overwritten. There is no pivoting, which serves random rows."""
    n = len(A)
    for k in range(0, n, step):
        e = min(n, k + step)
        A[k:e, e:] = W = mm(inverse(A[k:e, k:e].astype(float), p), A[k:e, e:], p)
        hi = np.rint(W / 16384)
        lo = W - hi * 16384
        for r in range(e, n, step):
            x = A[r:r + step, k:e].astype(float)
            A[r:r + step, e:] = red(A[r:r + step, e:] - red(x @ hi, p) * 16384 - x @ lo, p)
    x = np.zeros((n, 1))
    for k in reversed(range(0, n, step)):
        e = min(n, k + step)
        x[k:e] = red(A[k:e, n:] - mm(A[k:e, e:n], x[e:], p), p)
    return x[:, 0].astype(np.int64) % p
