# GF(2^16) tables, subfields, F2 linear algebra.
import numpy as np

EXP = np.zeros(1 << 18, int)
LOG = np.zeros(1 << 16, int)
a = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = a
    LOG[a] = i
    a <<= 1
    if a >> 16:
        a ^= 0x1100B
assert a == 1
LOG[0] = 131070  # EXP is 0 from 131070 on


def mul(a, b):
    return EXP[LOG[a] + LOG[b]]


def mul1(a, b):
    return int(EXP[LOG[a] + LOG[b]])


def inv1(a):
    assert a
    return int(EXP[65535 - LOG[a]])


def pw1(a, i):
    return 1 if i == 0 else 0 if a == 0 else int(EXP[LOG[a] * i % 65535])


def fr(a, j):
    for _ in range(j):
        a = mul(a, a)
    return a


def xsum(a, ax):
    return np.bitwise_xor.reduce(a, axis=ax)


def xall(a):
    return np.bitwise_xor.reduce(np.asarray(a).ravel())


FB = [int(EXP[4369 * i]) for i in range(4)]
LB = [int(EXP[257 * i]) for i in range(8)]
sp = lambda B: [int(xall([0] + [b for i, b in enumerate(B) if s >> i & 1])) for s in range(1 << len(B))]
FEL = sp(FB)
LEL = sp(LB)
SYM = np.array(FEL)
XB = np.array([1, 2, 4, 8])
LS = set(LEL)
KC = {}
for s in range(65536):
    KC[int(xall(mul(SYM[[s & 15, s >> 4 & 15, s >> 8 & 15, s >> 12]], XB)))] = [
        s & 15,
        s >> 4 & 15,
        s >> 8 & 15,
        s >> 12,
    ]
assert len(KC) == 65536


def kcoord(x):
    return KC[x]


def outL(r):
    while True:
        x = r.getrandbits(16)
        if x not in LS:
            return x


def eq(r):
    o = np.array([1])
    for x in r:
        t = mul(o, x)
        o = np.concatenate([o ^ t, t])
    return o  # first coin = low bit


def matinv(M):
    n = len(M)
    A = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c])
        A[c], A[p] = A[p], A[c]
        v = inv1(A[c][c])
        A[c] = [mul1(v, t) for t in A[c]]
        for i in range(n):
            if i != c and A[i][c]:
                u = A[i][c]
                A[i] = [t ^ mul1(u, s) for t, s in zip(A[i], A[c])]
    return np.array([r[n:] for r in A])


def matvec(M, v):
    return xsum(mul(M, v[None, :]), 1)


def pack(v):
    return int.from_bytes(np.array(v, dtype='<u2').tobytes(), 'little')


def basis(rows):
    B = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h in B:
                r ^= B[h]
            else:
                B[h] = r
                break
    return B


def red(B, r):
    while r and r.bit_length() in B:
        r ^= B[r.bit_length()]
    return r


def rank2(v):
    return len(basis(v))


def same(a, A, b, B):
    return len(A) == len(B) and not red(A, a ^ b) and all(not red(A, r) for r in B.values())
