"""ML-KEM-1024 (FIPS 203) on numpy arrays."""
import functools
import numpy as np
from numba import njit
from mlkem import H, J, G, PRF, ZETA, GAMMA, keygen, alg7_sample_ntt
import mldsa
Q = 3329
_Z, _G = np.array(ZETA, dtype=np.int64), np.array(GAMMA, dtype=np.int64)

@njit(cache=True)
def _ntt(f, z):
    f = f.copy()
    for r in range(f.shape[0]):
        i, n = 1, 128
        while n >= 2:
            for o in range(0, 256, 2 * n):
                for j in range(o, o + n):
                    t = z[i] * f[r, j + n] % 3329
                    f[r, j + n] = (f[r, j] - t) % 3329
                    f[r, j] = (f[r, j] + t) % 3329
                i += 1
            n //= 2
    return f

@njit(cache=True)
def _intt(f, z):
    f = f.copy()
    for r in range(f.shape[0]):
        i, n = 127, 2
        while n <= 128:
            for o in range(0, 256, 2 * n):
                for j in range(o, o + n):
                    t = f[r, j]
                    f[r, j] = (t + f[r, j + n]) % 3329
                    f[r, j + n] = z[i] * (f[r, j + n] - t) % 3329
                i -= 1
            n *= 2
    return f * 3303 % 3329

def dot(u, v):
    """Sum over the axis before the last of the products in the transformed domain."""
    a0, a1, b0, b1 = u[..., 0::2], u[..., 1::2], v[..., 0::2], v[..., 1::2]
    return np.stack([a0 * b0 + a1 * b1 % Q * _G, a0 * b1 + a1 * b0], -1).reshape(*np.broadcast(a0, b0).shape[:-1], 256).sum(axis=-2) % Q
@functools.lru_cache(512)
def matrix(rho): return np.array([[alg7_sample_ntt(rho + bytes([j, i])) for j in range(4)] for i in range(4)], dtype=np.int64)
def noise(seed, first, n):
    b = np.unpackbits(np.frombuffer(b''.join(PRF(seed, first + i) for i in range(n)), np.uint8), bitorder='little').reshape(n, 256, 4).astype(np.int64)
    return (b[..., 0] + b[..., 1] - b[..., 2] - b[..., 3]) % Q
comp = lambda d, f: ((f << (d + 1)) + Q) // (2 * Q) % (1 << d)
decomp = lambda d, f: (Q * f * 2 + (1 << d)) >> (d + 1)
vec = lambda b: mldsa.unpack(12, b).reshape(4, 256) % Q

def encrypt(ek, m, r):
    y, e = _ntt(noise(r, 0, 4), _Z), noise(r, 4, 5)
    w = _intt(np.concatenate([dot(matrix(ek[1536:]).transpose(1, 0, 2), y[None]), dot(vec(ek[:1536]), y)[None]]), _Z) + e
    w[4] += decomp(1, mldsa.unpack(1, m))
    return mldsa.pack(11, comp(11, w[:4].reshape(-1) % Q)) + mldsa.pack(5, comp(5, w[4] % Q))
def encaps(ek, m):
    key, r = G(m + H(ek))
    return key, encrypt(ek, m, r)
def decaps(dk, c):
    u, v = decomp(11, mldsa.unpack(11, c[:1408])).reshape(4, 256), decomp(5, mldsa.unpack(5, c[1408:]))
    m = mldsa.pack(1, comp(1, (v - _intt(dot(vec(dk[:1536]), _ntt(u, _Z))[None], _Z)[0]) % Q))
    key, r = G(m + dk[3104:3136])
    return key if encrypt(dk[1536:3104], m, r) == c else J(dk[3136:] + c)
def check_ek(ek): return len(ek) == 1568 and bool((mldsa.unpack(12, ek[:1536]) < Q).all())
