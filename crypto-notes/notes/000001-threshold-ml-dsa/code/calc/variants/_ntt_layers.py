"""The transforms of _fips204.py, one layer at a time: the same values in a tenth of the time."""
import numpy as np

from _fips204 import Q, _z

_Z = np.array(_z, dtype=np.int64)


def ntt(a):
    a = np.array(a, dtype=np.int64) % Q
    shape = a.shape
    for layer in range(8):
        n = 1 << layer
        a = a.reshape(shape[:-1] + (n, 2, 128 >> layer))
        t = _Z[n:2 * n, None] * a[..., 1, :] % Q
        a = np.stack([a[..., 0, :] + t, a[..., 0, :] - t], axis=-2) % Q
    return a.reshape(shape)


def intt(a):
    a = np.array(a, dtype=np.int64) % Q
    shape = a.shape
    for layer in range(7, -1, -1):
        n = 1 << layer
        a = a.reshape(shape[:-1] + (n, 2, 128 >> layer))
        x, y = a[..., 0, :], a[..., 1, :]
        a = np.stack([x + y, (Q - _Z[2 * n - 1:n - 1:-1, None]) * ((x - y) % Q)], axis=-2) % Q
    return a.reshape(shape) * 8347681 % Q
