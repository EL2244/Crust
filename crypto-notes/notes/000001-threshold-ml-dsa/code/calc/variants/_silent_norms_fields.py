"""Small fields for the batch in silent_norms_inputs.py. F = GF(2^6) lies in L = GF(2^18). An element x + theta y of K or M is a pair on the last axis, over F or over L."""
import numpy as np

ORD = 2 ** 18 - 1
EXP, LOG, x = np.zeros(4 * ORD + 1, np.int64), np.full(ORD + 1, 2 * ORD, np.int64), 1
for i in range(ORD):
    EXP[i] = EXP[i + ORD] = x
    LOG[x] = i
    x = x << 1 ^ (0x40081 if x >> 17 else 0)      # X^18 + X^7 + 1 is primitive
assert x == 1 and (LOG[1:] < ORD).all()
mul = lambda a, b: EXP[LOG[a] + LOG[b]]
inv = lambda a: EXP[ORD - LOG[a]]
xor = lambda a, ax=0: np.bitwise_xor.reduce(np.asarray(a), axis=ax)
power = lambda a, e: np.where(np.asarray(e) == 0, 1, np.where(a == 0, 0, EXP[LOG[a] % ORD * e % ORD]))
W = EXP[ORD // 63]                                                                          # generates F
EMB = np.array([xor([power(W, i) * (v >> i & 1) for i in range(6)]) for v in range(64)])      # six bits to an element of F
BITS6 = np.full(ORD + 1, -1)
BITS6[EMB] = np.arange(64)
NU = next(v for v in EMB if xor([power(v, 2 ** i) for i in range(6)]) == 1)
BASIS = np.array([1, 2, 4])
_all = EMB[np.indices((64, 64, 64)).reshape(3, -1).T]
COORD = np.zeros((ORD + 1, 3), np.int64)
COORD[xor(mul(_all, BASIS), -1)] = _all
join = lambda c: xor(mul(c, BASIS), -1)
PHI = EMB[[xor([u * (v >> i & 1) for i, u in enumerate((3, 2, 6))]) for v in range(8)]]        # three bits, read at 0, 1 and infinity
READ = np.zeros(ORD + 1, np.int64)
READ[EMB] = [h & 1 | (bin(h).count("1") & 1) << 1 | (h >> 4 & 1) << 2 for h in range(64)]
assert all(READ[mul(PHI[a], PHI[b])] == a & b for a in range(8) for b in range(8))


def mul2(a, b):
    yw = mul(a[..., 1], b[..., 1])
    return np.stack([mul(a[..., 0], b[..., 0]) ^ mul(yw, NU), mul(a[..., 0], b[..., 1]) ^ mul(a[..., 1], b[..., 0]) ^ yw], -1)


conj = lambda a: np.stack([a[..., 0] ^ a[..., 1], a[..., 1]], -1)
norm = lambda a: mul2(a, conj(a))[..., 0]
trace = lambda a, b: mul2(a, conj(b))[..., 1]                                                # Tr(a b^sigma)
scale = lambda w, a: mul(np.asarray(w)[..., None], a)


def conv(a, b):
    """A product of polynomials over K, with coefficients on the axis before the last."""
    p, q = a.shape[-2], b.shape[-2]
    out = np.zeros(np.broadcast_shapes(a.shape[:-2], b.shape[:-2]) + (p + q, 2), np.int64)
    for i in range(p):
        out[..., i:i + q, :] ^= mul2(a[..., i:i + 1, :], b)
    return out


def lagrange(points, at):
    return np.array([_prod([mul(at ^ k, inv(i ^ k)) for k in points if k != i]) for i in points])


def _prod(xs):
    r = 1
    for v in xs:
        r = mul(r, v)
    return r


def kernel(rows, whole=False):
    """A nonzero combination over F or L of the rows that is zero, or None. With whole, a basis of all such."""
    rows, m = list(np.concatenate([rows, np.eye(len(rows), dtype=np.int64)], 1)), rows.shape[1]
    for col in range(m):
        p = next((i for i, v in enumerate(rows) if v[col]), None)
        if p is not None:
            top = rows.pop(p)
            rows = [v ^ mul(top, mul(v[col], inv(top[col]))) for v in rows]
    return [v[m:] for v in rows] if whole else rows[0][m:] if rows else None


N, T_, CE, ROWS = 21, 5, 2, 14
Y = power(power(W, 3), np.outer(np.arange(N), np.arange(N)) % N)                              # y^i for the 21 roots of Phi
_k = EMB[np.indices((64, 64)).reshape(2, -1).T]
_k5 = mul2(mul2(mul2(_k, _k), mul2(_k, _k)), _k)
_z = next(v for v, w in zip(_k, _k5) if tuple(w) == (1, 0) and tuple(v) != (1, 0))
ZP = [np.array([1, 0])]
for _ in range(T_ - 1):
    ZP.append(mul2(ZP[-1], _z))
Z = np.array(ZP)[np.outer(np.arange(T_), np.arange(T_)) % T_]                                 # z^b for the five roots z, in K
POINTS = EMB[:5]
V = power(POINTS[:, None], np.arange(3)[None])
LAM = lagrange(POINTS, 2)
at_points = lambda c: xor(mul(c[..., None, :, :], V[:, None, :]), -1)                          # coordinates (2, 3) of a value of M to its five values in K
lanes = lambda p: xor(mul(xor(p.reshape(p.shape[0], -1, N, *p.shape[2:]), 1)[None], Y.reshape(N, 1, N, *[1] * (p.ndim - 2))), 2)      # polynomials of columns to rows
