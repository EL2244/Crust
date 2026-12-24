"""The parts of ML-DSA (FIPS 204) and of cSHAKE256 that the reference uses, on flat arrays of integers. Nothing here runs in constant time."""
import functools, hashlib
import numpy as np

Q, I64 = 8380417, np.int64
LEVEL = 44
PARAMS = {  # l, k, tau, omega, beta, gamma1, gamma2, bits of z, bytes of c~, bytes read by SampleInBall, grid, free range of the score
    44: (4, 4, 39, 80, 78, 1 << 17, (Q - 1) // 88, 18, 32, 256, 44, 331),
    65: (5, 6, 49, 55, 196, 1 << 19, (Q - 1) // 32, 20, 48, 256, 16, 390),
    87: (7, 8, 60, 75, 120, 1 << 19, (Q - 1) // 32, 20, 64, 384, 16, 390)}
EL, KAY, TAU, OMEGA, BETA, GAMMA1, GAMMA2, ZB, HC, SB, GRID, A0 = PARAMS[LEVEL]
LEN1, LEN2, GM = 256 * EL, 256 * KAY, 1024 * GRID
CLASSES = (Q - 1) // (2 * GAMMA2)                           # values of HighBits

def pack(c, a):
    a = np.asarray(a, dtype=I64)
    bits = ((a[:, None] >> np.arange(c)) & 1).astype(np.uint8)
    return np.packbits(bits.reshape(-1), bitorder='little').tobytes()

def unpack(c, b):
    bits = np.unpackbits(np.frombuffer(b, dtype=np.uint8), bitorder='little').reshape(-1, c).astype(I64)
    return (bits << np.arange(c)).sum(axis=1)

def H(x, n): return hashlib.shake_256(x).digest(n)

def _left_encode(x):
    n = max(1, (x.bit_length() + 7) // 8)
    return bytes([n]) + x.to_bytes(n, 'big')

def cshake256_start(S):
    """The sponge of cSHAKE256 (SP 800-185) after the block that holds the empty name and the customization S."""
    enc = lambda b: _left_encode(8 * len(b)) + b
    z = _left_encode(136) + enc(b'') + enc(S)
    h = hashlib.new('KECCAK-KMAC-256')
    h.update(z + bytes(-len(z) % 136))
    return h

_C0 = cshake256_start(b'pair ML-DSA-%d v1' % LEVEL)

def _bitrev8(x): return int(format(x, '08b')[::-1], 2)

ZETA = np.array([pow(1753, _bitrev8(k), Q) for k in range(256)], dtype=I64)

def ntt(a):
    """Algorithm 41 on the last axis."""
    w = np.array(a, dtype=I64) % Q
    lead, n = w.shape[:-1], 128
    while n >= 1:
        k = 128 // n                                        # k blocks of 2 n entries, with zetas k .. 2 k - 1
        w = w.reshape(*lead, k, 2, n)
        t = w[..., 1, :] * ZETA[k:2 * k, None] % Q
        w = np.stack([(w[..., 0, :] + t) % Q, (w[..., 0, :] - t) % Q], axis=-2)
        n //= 2
    return w.reshape(*lead, 256)

def intt(a):
    """Algorithm 42 on the last axis."""
    w = np.array(a, dtype=I64) % Q
    lead, n = w.shape[:-1], 1
    while n < 256:
        k = 128 // n                                        # zetas 2 k - 1 down to k
        w = w.reshape(*lead, k, 2, n)
        z = ZETA[k:2 * k][::-1, None]
        w = np.stack([(w[..., 0, :] + w[..., 1, :]) % Q, (w[..., 1, :] - w[..., 0, :]) * z % Q], axis=-2)
        n *= 2
    return w.reshape(*lead, 256) * 8347681 % Q

def rej_ntt_poly(seed):
    b = np.frombuffer(hashlib.shake_128(seed).digest(1008), dtype=np.uint8).astype(I64).reshape(-1, 3)
    v = b[:, 0] + 256 * b[:, 1] + 65536 * (b[:, 2] & 127)
    v = v[v < Q][:256]
    return np.concatenate([v, np.zeros(256 - len(v), dtype=I64)])

@functools.lru_cache(8)
def expand_a(rho):
    """The matrix in the NTT domain, k x l x 256."""
    return np.array([[rej_ntt_poly(rho + bytes([s, r])) for s in range(EL)] for r in range(KAY)])

def sample_in_ball(ct):
    """On the bytes of c~ at the start of ct."""
    b = H(ct[:HC], SB)
    signs, pos, c = int.from_bytes(b[:8], 'little'), 8, [0] * 256
    for i in range(256 - TAU, 256):
        while pos < SB and b[pos] > i: pos += 1
        if pos == SB: break
        j = b[pos]; pos += 1
        c[i] = c[j]
        c[j] = 1 - 2 * ((signs >> (i + TAU - 256)) & 1)
    return np.array(c, dtype=I64)

def mul_a(rho, x1):
    """A x1 mod q for l polynomials x1."""
    return intt((expand_a(rho) * ntt(x1.reshape(EL, 256))[None] % Q).sum(axis=1)).reshape(-1)

def img(rho, x): return (mul_a(rho, x[:LEN1]) + x[LEN1:]) % Q

_K = np.arange(256)

_ROT, _SGN = (_K[None, :] - _K[:, None]) % 256, np.where(_K[None, :] >= _K[:, None], 1, -1)

def mul_c(c, v):
    """c v in Z[X]/(X^256 + 1), over the integers, on each polynomial of v."""
    return (v.reshape(-1, 256) @ (c[_ROT] * _SGN)).reshape(-1)

def monomial(e):
    """X^e for e < 512."""
    m = np.zeros(256, dtype=I64)
    m[e % 256] = 1 if e < 256 else -1
    return m

def centred(a, m):
    """a mod+- m."""
    r = a % m
    return np.where(r > m // 2, r - m, r)

def decompose(r):
    r0 = centred(r, 2 * GAMMA2)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * GAMMA2)), np.where(top, r0 - 1, r0)

def use_hint(h, r):
    r1, r0 = decompose(r)
    return np.where(h, (r1 + np.where(r0 > 0, 1, -1)) % CLASSES, r1)

def pk_encode(rho, t): return rho + pack(10, (t - centred(t, 1 << 13)) >> 13)

def sig_encode(ct, z, h):
    y, n = bytearray(OMEGA + KAY), 0
    for i in range(KAY):
        for j in np.flatnonzero(h[256 * i:256 * i + 256]):
            y[n] = int(j); n += 1
        y[OMEGA + i] = n
    return ct[:HC] + pack(ZB, GAMMA1 - z) + bytes(y)

def rd14(w): return (2 * GM * w + Q) // (2 * Q) % GM

_COST = (np.maximum(0, np.abs(centred(np.arange(1024), 1024)) - A0) ** 2).astype(np.int32)

@functools.lru_cache(4)
def pick_tables(rho):
    """rd14(X^e A_0) for e < 512 and rd14(X^e A_1) for e < 16."""
    def shifts(col, n):
        a = intt(expand_a(rho)[:, col])                     # k x 256
        ring = np.concatenate([a, -a % Q], axis=1)          # coefficient k of X^e a is ring[(k - e) mod 512]
        at = (_K[None, :] - np.arange(n)[:, None]) % 512
        return rd14(ring[:, at]).transpose(1, 0, 2).reshape(n, LEN2).astype(np.uint16)
    return shifts(0, 512), shifts(1, 16)

def offset(k): return np.concatenate([monomial(k % 512), monomial(k // 512), np.zeros(LEN1 - 512, dtype=I64)])

def assemble(pk, ct, k, w1, z):
    rho, t1 = pk[:32], unpack(10, pk[32:])
    z = centred(z + offset(k), Q)
    r = (mul_a(rho, z) - mul_c(sample_in_ball(ct), t1 << 13)) % Q
    h = decompose(r)[0] != w1
    if (np.abs(z) >= GAMMA1 - BETA).any() or h.sum() > OMEGA or (use_hint(h, r) != w1).any(): return b''
    return sig_encode(ct, z, h)
