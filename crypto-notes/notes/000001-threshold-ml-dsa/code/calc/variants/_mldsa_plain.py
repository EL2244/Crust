"""The parts of FIPS 204 (ML-DSA-65) that the demo of Freshet needs. Polynomials are arrays of coefficients."""
import functools, hashlib, io
import numpy as np

def H(x, n): return hashlib.shake_256(x).digest(n)
Q, D, TAU, GAMMA1, GAMMA2, ETA, BETA, OMEGA, K, L = 8380417, 13, 49, 1 << 19, 261888, 4, 196, 55, 6, 5
ZETA, BLOCK = np.array([pow(1753, int(f"{k:08b}"[::-1], 2), Q) for k in range(256)]), 168
def intt(w):
    for n in (128, 64, 32, 16, 8, 4, 2, 1):
        v = w.reshape(n, 2, -1)
        w = np.stack([v[:, 0] + v[:, 1], -ZETA[n:2 * n][::-1, None] * (v[:, 0] - v[:, 1])], 1) % Q
    return w.reshape(256) * 8347681 % Q
def mul(a, v):  # a times each polynomial of v in Z[X]/(X^256 + 1); exact while the sums fit 63 bits
    full = np.array([np.append(np.convolve(a, p), 0) for p in v])
    return full[:, :256] - full[:, 256:]
def matvec(A, v): return np.array([sum(mul(a, [p % Q])[0] for a, p in zip(row, v)) for row in A]) % Q
def size(v): return int(np.abs(v).max())
def centre(v, m): return (v + (m - 1) // 2) % m - (m - 1) // 2  # mod+-: into (-m/2, m/2]
def pack(v, bits):  # SimpleBitPack on all coefficients in order
    b = (np.asarray(v).reshape(-1, 1) >> np.arange(bits)) & 1
    return np.packbits(b.astype(np.uint8), bitorder="little").tobytes()
def unpack(data, bits):
    b = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").reshape(-1, bits)
    return (b.astype(np.int64) @ (1 << np.arange(bits))).reshape(-1, 256)
def rej_q(st):  # the reading of RejNTTPoly, in whole blocks
    out = []
    while len(out) < 256:
        b = st.read(BLOCK)
        out += [v for i in range(0, BLOCK, 3) if (v := int.from_bytes(b[i:i + 3], "little") & 0x7FFFFF) < Q]
    return np.array(out[:256])
@functools.cache
def ExpandA(rho):  # returned in the coefficient domain
    entry = lambda r, s: intt(rej_q(io.BytesIO(hashlib.shake_128(rho + bytes([s, r])).digest(1680))))
    return np.array([[entry(r, s) for s in range(L)] for r in range(K)])
def Decompose(r):
    r0 = centre(r % Q, 2 * GAMMA2)
    top = r % Q - r0 == Q - 1
    return np.where(top, 0, (r % Q - r0) // (2 * GAMMA2)), r0 - top
def Power2Round(t): t0 = centre(t % Q, 1 << D); return (t % Q - t0) >> D, t0
def HighBits(r): return Decompose(r)[0]
def LowBits(r): return Decompose(r)[1]
def UseHint(h, r): r1, r0 = Decompose(r); return (r1 + h * np.where(r0 > 0, 1, -1)) % 16
def mu_of(tr, ctx, M): return H(tr + bytes([0, len(ctx)]) + ctx + M, 64)
def SampleInBall(ctilde):
    signs, st, c = int.from_bytes(H(ctilde, 8), "little"), iter(H(ctilde, 1088)[8:]), np.zeros(256, np.int64)
    for i in range(256 - TAU, 256):
        j = next(b for b in st if b <= i)
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i + TAU - 256) & 1)
    return c
def sigEncode(ctilde, z, h):
    spots, ends = bytes(int(j) for row in h for j in np.flatnonzero(row)), np.cumsum(h.sum(1))
    return ctilde + pack(GAMMA1 - z, 20) + spots + bytes(OMEGA - len(spots)) + bytes(ends.tolist())
