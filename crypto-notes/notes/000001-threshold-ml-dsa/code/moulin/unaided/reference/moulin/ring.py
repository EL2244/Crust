"""Rings of the engine (moulin-unaided-engine.md, section 1): O = Z[Z]/(Z^n + 1) with n = 16384, its subrings
O_e = Z[Z^16] and O_0 = Z[Z^128], residues modulo the primes of Table 2, and slots modulo P."""
import ctypes
import subprocess
import tempfile
from pathlib import Path
import numpy as np
from .field import P

with tempfile.TemporaryDirectory() as _folder:
    subprocess.check_call(["cc", "-O2", "-shared", "-fPIC", "-o", _folder + "/ring.so", str(Path(__file__).with_name("ring.c"))])
    _lib = ctypes.CDLL(_folder + "/ring.so")
_u64p = np.ctypeslib.ndpointer(dtype=np.uint64, flags="C_CONTIGUOUS")
_i64p = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
_lib.polymul_mod.argtypes = [_u64p, _u64p, _u64p, ctypes.c_uint64, ctypes.c_int, ctypes.c_int]
_lib.polymul_exact.argtypes = [_i64p, _i64p, _i64p, ctypes.c_int]
_lib.fwd_many.argtypes = [_i64p, _u64p, ctypes.c_int, ctypes.c_int]
_lib.dot_inv.argtypes = [_u64p, _u64p, _u64p, ctypes.c_uint64, ctypes.c_int, ctypes.c_int]
_lib.slots_init.argtypes = [ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64]
_lib.slots_fwd.argtypes = [_u64p, ctypes.c_int]
_lib.slots_inv_unscaled.argtypes = [_u64p, ctypes.c_int]

N = 16384
LOGN = {16384: 14, 1024: 10, 128: 7}
PRIMES = [2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103]
Q1 = PRIMES[0] * PRIMES[1] * PRIMES[2] * PRIMES[3]
Q2 = PRIMES[0] * PRIMES[1] * PRIMES[2]
Q3 = PRIMES[1] * PRIMES[2]
MODULI = {1: (0, 1, 2, 3), 2: (0, 1, 2), 3: (1, 2), 4: (1, 2, 3)}     # primes of Q_1, Q_2, Q_3, and p1 p2 p3 (the field ct_j)
QOF = {1: Q1, 2: Q2, 3: Q3, 4: PRIMES[1] * PRIMES[2] * PRIMES[3]}
BITS = [(p - 1).bit_length() for p in PRIMES]
RT = pow(7, (P - 1) // (2 * N), P)
_lib.slots_init(P, 14, RT)
assert all(p % 32 == 17 for p in PRIMES)
assert pow(RT, N, P) == P - 1


def polymul_mod(a, b, m):
    """a * b in Z_m[X]/(X^len + 1), for arrays of values in [0, m) with the same shape (..., len)."""
    a, b = np.broadcast_arrays(np.asarray(a, dtype=np.uint64), np.asarray(b, dtype=np.uint64))
    shape, n = a.shape, a.shape[-1]
    a, b = np.ascontiguousarray(a.reshape(-1, n)), np.ascontiguousarray(b.reshape(-1, n))
    out = np.empty_like(a)
    _lib.polymul_mod(a, b, out, int(m), LOGN[n], len(a))
    return out.reshape(shape)


def _mod(x, m):
    """Signed int64 or Python ints to uint64 residues in [0, m)."""
    x = np.asarray(x)
    if x.dtype == object:
        return np.asarray(x % m, dtype=object).astype(np.uint64)
    return (x.astype(np.int64) % np.int64(m)).astype(np.uint64)


class R:
    """An element, or an array of elements, modulo Q_iota by its residues: res has shape (primes, ..., len)."""

    def __init__(self, iota, res):
        self.iota, self.res = iota, res

    @property
    def primes(self):
        return [PRIMES[k] for k in MODULI[self.iota]]

    @property
    def shape(self):
        return self.res.shape[1:]

    @staticmethod
    def of(iota, x):
        """From integers (int64 array or Python ints)."""
        x = np.asarray(x)
        return R(iota, np.stack([_mod(x, PRIMES[k]) for k in MODULI[iota]]))

    @staticmethod
    def zeros(iota, shape):
        return R(iota, np.zeros((len(MODULI[iota]),) + tuple(shape), dtype=np.uint64))

    def to(self, iota):
        """Residues for a smaller product of primes."""
        keep = [MODULI[self.iota].index(k) for k in MODULI[iota]]
        return R(iota, self.res[keep])

    def _bin(self, o, f):
        if isinstance(o, R):
            assert o.iota == self.iota
            return R(self.iota, np.stack([f(a, b, p) for a, b, p in zip(self.res, o.res, self.primes)]))
        o = np.asarray(o)
        return R(self.iota, np.stack([f(a, _mod(o, p), p) for a, p in zip(self.res, self.primes)]))

    def __add__(self, o):
        return self._bin(o, lambda a, b, p: (a + b) % np.uint64(p))

    def __sub__(self, o):
        return self._bin(o, lambda a, b, p: (a + (np.uint64(p) - b)) % np.uint64(p))

    def __neg__(self):
        return R(self.iota, np.stack([(np.uint64(p) - a) % np.uint64(p) for a, p in zip(self.res, self.primes)]))

    def scale(self, c):
        """Times an integer."""
        return R(self.iota, np.stack([_mulmod(a, np.uint64(int(c) % p), p) for a, p in zip(self.res, self.primes)]))

    def __mul__(self, o):
        """The ring product, element by element, of operands with the same modulus and number of axes (a leading axis of length 1 broadcasts)."""
        if not isinstance(o, R):
            o = R.of(self.iota, o)
        a, b = np.broadcast_arrays(self.res, o.res)
        return R(self.iota, np.stack([polymul_mod(x, y, p).reshape(x.shape) for x, y, p in zip(a, b, self.primes)]))

    def __getitem__(self, k):
        return R(self.iota, self.res[(slice(None),) + (k if isinstance(k, tuple) else (k,))])

    def ints(self):
        """Values in [0, Q) as Python ints (object array)."""
        Q, out = QOF[self.iota], None
        for r, p in zip(self.res, self.primes):
            M = Q // p
            c = M * pow(M, -1, p)
            term = r.astype(object) * c
            out = term if out is None else out + term
        return out % Q

    def centred(self):
        Q = QOF[self.iota]
        v = self.ints()
        return np.where(v > Q // 2, v - Q, v)

    def __eq__(self, o):
        return self.iota == o.iota and np.array_equal(self.res, o.res)


def _mulmod(a, b, p):
    """Elementwise a b mod p for uint64 values below p < 2^51."""
    a, b = np.broadcast_arrays(np.asarray(a, dtype=np.uint64), np.asarray(b, dtype=np.uint64))
    af, bf = a.astype(np.float64), b.astype(np.float64)
    k = np.floor(af * bf / p).astype(np.int64)
    r = (a.astype(np.int64) * b.astype(np.int64) - k * np.int64(p))      # exact modulo 2^64
    r = r % np.int64(p)
    return r.astype(np.uint64)


def exact_product(a, b):
    """The exact negacyclic product of two int64 vectors whose product coefficients stay below 2^120."""
    a, b = np.ascontiguousarray(a, dtype=np.int64), np.ascontiguousarray(b, dtype=np.int64)
    out = np.empty(2 * len(a), dtype=np.int64)
    _lib.polymul_exact(a, b, out, LOGN[len(a)])
    lo, hi = out[0::2].astype(np.uint64).astype(object), out[1::2].astype(object)
    return hi * 2**64 + lo


def slots(x):
    """Slots modulo P of vectors in Z_P^n, by rising index: slot i is x(rt^(2i+1))."""
    a = np.ascontiguousarray(np.asarray(x, dtype=np.int64) % P, dtype=np.uint64).reshape(-1, N).copy()
    _lib.slots_fwd(a, len(a))
    return a.astype(np.int64).reshape(np.shape(x))


def unslot(w):
    """Unslot(w), centred modulo P (its slots are n w)."""
    a = np.ascontiguousarray(np.asarray(w, dtype=np.int64) % P, dtype=np.uint64).reshape(-1, N).copy()
    _lib.slots_inv_unscaled(a, len(a))
    a = a.astype(np.int64)
    return np.where(a > P // 2, a - P, a).reshape(np.shape(w))


def fwd(a):
    """Transforms of signed vectors (cnt, len) below 2^61, for dot."""
    a = np.ascontiguousarray(a, dtype=np.int64)
    a = a.reshape(-1, a.shape[-1])
    out = np.empty((len(a), 2, a.shape[1]), dtype=np.uint64)
    _lib.fwd_many(a, out, LOGN[a.shape[1]], len(a))
    return out


def dot(A, B, m):
    """The sum of the ring products of two transformed lists, modulo m."""
    out = np.empty(A.shape[2], dtype=np.uint64)
    _lib.dot_inv(A, B, out, int(m), LOGN[A.shape[2]], len(A))
    return out


def pack_comp(sk, uk):
    """pack(sk, uk) in O_e^32: the 16 components of sk over O_e (component k has the coefficients at
    16 i + k), then those of uk. Each is a vector of 1,024 coefficients."""
    s = np.asarray(sk)
    u = np.asarray(uk)
    return np.concatenate([s.reshape(s.shape[:-1] + (1024, 16)).swapaxes(-1, -2),
                           u.reshape(u.shape[:-1] + (1024, 16)).swapaxes(-1, -2)], axis=-2)


def spread(x, by):
    """An element of a subring, given by its own coefficients, as an element of O."""
    x = np.asarray(x)
    out = np.zeros(x.shape[:-1] + (N,), dtype=x.dtype)
    out[..., ::by] = x
    return out
