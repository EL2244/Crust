"""ML-DSA-65 (FIPS 204) as far as Graupel needs: NTT, ExpandA, ExpandS, KeyGen_internal,
Power2Round, Decompose, HighBits, UseHint, SampleInBall, encodings, Sign_internal (not called) and
a full Verify_internal."""
import hashlib
import numpy as np
from params import q

n = 256; d = 13; tau = 49; lam = 192; gamma1 = 2**19; gamma2 = (q - 1) // 32
K = 6; L = 5; eta = 4; beta = tau * eta; omega = 55
ZETA = 1753

def brv8(x):
    return int(format(x, '08b')[::-1], 2)

def make_zetas(root, mod):
    return np.array([pow(root, brv8(m), mod) for m in range(256)], dtype=np.int64)

ZETAS = make_zetas(ZETA, q)

def ntt_mod(w, mod, zetas):
    """FIPS 204 Algorithm 41 for any modulus < 2^31 with a primitive 512th root; batched on the last axis.
    Entry t is the value at root^(2 brv(t) + 1)."""
    w = np.array(w, dtype=np.int64) % mod
    shape = w.shape
    m = 0; Ln = 128
    while Ln >= 1:
        nb = 256 // (2 * Ln)
        z = zetas[m + 1:m + 1 + nb]
        m += nb
        W = w.reshape(shape[:-1] + (nb, 2, Ln))
        t = (z[:, None] * W[..., 1, :]) % mod
        a = W[..., 0, :]
        w = np.stack([(a + t) % mod, (a - t) % mod], axis=-2).reshape(shape)
        Ln //= 2
    return w

def intt_mod(w, mod, zetas):
    w = np.array(w, dtype=np.int64) % mod
    shape = w.shape
    m = 256; Ln = 1
    while Ln < 256:
        nb = 256 // (2 * Ln)
        z = (-zetas[m - nb:m][::-1]) % mod
        m -= nb
        W = w.reshape(shape[:-1] + (nb, 2, Ln))
        a = W[..., 0, :]; b = W[..., 1, :]
        w = np.stack([(a + b) % mod, (((a - b) % mod) * z[:, None]) % mod], axis=-2).reshape(shape)
        Ln *= 2
    return (w * pow(256, -1, mod)) % mod

def ntt(w): return ntt_mod(w, q, ZETAS)
def intt(w): return intt_mod(w, q, ZETAS)

def polymul(a, b):
    """Negacyclic product mod q of integer arrays (..., 256)."""
    return intt(ntt(a) * ntt(b) % q)

def H(data, nb): return hashlib.shake_256(data).digest(nb)

def bits_to_bytes(bits):
    out = bytearray((len(bits) + 7) // 8)
    for i, b in enumerate(bits):
        if b: out[i // 8] |= 1 << (i % 8)
    return bytes(out)

def simple_bit_pack(w, b):
    bl = b.bit_length(); acc = 0; sh = 0
    for v in w:
        acc |= int(v) << sh; sh += bl
    return acc.to_bytes((sh + 7) // 8, 'little')

def simple_bit_unpack(v, b):
    bl = b.bit_length(); acc = int.from_bytes(v, 'little')
    return np.array([(acc >> (bl * i)) & ((1 << bl) - 1) for i in range(256)], dtype=np.int64)

def bit_pack(w, a, b):
    return simple_bit_pack([b - int(x) for x in w], a + b)

def bit_unpack(v, a, b):
    return b - simple_bit_unpack(v, a + b)

def hint_bit_pack(h):
    y = bytearray(omega + K); idx = 0
    for i in range(K):
        for j in range(256):
            if h[i][j]:
                y[idx] = j; idx += 1
        y[omega + i] = idx
    return bytes(y)

def hint_bit_unpack(y):
    h = np.zeros((K, 256), dtype=np.int64); idx = 0
    for i in range(K):
        if y[omega + i] < idx or y[omega + i] > omega: return None
        first = idx
        while idx < y[omega + i]:
            if idx > first and y[idx - 1] >= y[idx]: return None
            h[i][y[idx]] = 1; idx += 1
    for i in range(idx, omega):
        if y[i] != 0: return None
    return h

def pk_encode(rho, t1):
    return rho + b''.join(simple_bit_pack(t1[i], 2**(23 - d) - 1) for i in range(K))

def pk_decode(pk):
    rho = pk[:32]
    t1 = np.array([simple_bit_unpack(pk[32 + 320 * i:32 + 320 * (i + 1)], 2**10 - 1) for i in range(K)])
    return rho, t1

def sig_encode(ct, z, h):
    return ct + b''.join(bit_pack(z[i] , gamma1 - 1, gamma1) for i in range(L)) + hint_bit_pack(h)

def sig_decode(sig):
    if len(sig) != lam // 4 + L * 640 + omega + K: return None
    ct = sig[:lam // 4]; off = lam // 4
    z = np.array([bit_unpack(sig[off + 640 * i: off + 640 * (i + 1)], gamma1 - 1, gamma1) for i in range(L)])
    h = hint_bit_unpack(sig[off + 640 * L:])
    return ct, z, h

def w1_encode(w1):
    return b''.join(simple_bit_pack(w1[i], (q - 1) // (2 * gamma2) - 1) for i in range(K))

def rej_ntt_poly(seed):
    x = hashlib.shake_128(seed).digest(3 * 336); out = []; p = 0      # Graupel section 11: at most 336 candidates
    while len(out) < 256 and p < len(x):
        b0, b1, b2 = x[p], x[p + 1], x[p + 2] & 127; p += 3
        z = (b2 << 16) | (b1 << 8) | b0
        if z < q: out.append(z)
    return np.array(out + [0] * (256 - len(out)), dtype=np.int64)

def expand_a(rho):
    return np.array([[rej_ntt_poly(rho + bytes([s, r])) for s in range(L)] for r in range(K)])

def rej_bounded_poly(seed):
    x = hashlib.shake_256(seed).digest(1024); out = []; p = 0
    while len(out) < 256:
        if p >= len(x): x = hashlib.shake_256(seed).digest(2 * len(x))
        z = x[p]; p += 1
        for b in (z & 15, z >> 4):
            if b < 9 and len(out) < 256: out.append(4 - b)
    return np.array(out, dtype=np.int64)

def expand_s(rhop):
    s1 = np.array([rej_bounded_poly(rhop + r.to_bytes(2, 'little')) for r in range(L)])
    s2 = np.array([rej_bounded_poly(rhop + (r + L).to_bytes(2, 'little')) for r in range(K)])
    return s1, s2

def mod_pm(r, a):
    r = np.asarray(r) % a
    return np.where(r > a // 2, r - a, r)

def power2round(t):
    tp = np.asarray(t) % q
    r0 = mod_pm(tp, 2**d)
    return (tp - r0) >> d, r0

def decompose(r):
    rp = np.asarray(r) % q
    r0 = mod_pm(rp, 2 * gamma2)
    edge = (rp - r0) == q - 1
    r1 = np.where(edge, 0, (rp - r0) // (2 * gamma2))
    r0 = np.where(edge, r0 - 1, r0)
    return r1, r0

def high_bits(r): return decompose(r)[0]

def use_hint(h, r):
    m = (q - 1) // (2 * gamma2)
    r1, r0 = decompose(r)
    return np.where(h == 1, np.where(r0 > 0, (r1 + 1) % m, (r1 - 1) % m), r1)

def sample_in_ball(rho):
    c = np.zeros(256, dtype=np.int64)
    x = hashlib.shake_256(rho).digest(256)                            # Graupel section 11: at most 256 bytes
    hbits = int.from_bytes(x[:8], 'little'); p = 8
    for i in range(256 - tau, 256):
        while True:
            if p == len(x): return c
            j = x[p]; p += 1
            if j <= i: break
        c[i] = c[j]
        c[j] = -1 if (hbits >> (i + tau - 256)) & 1 else 1
    return c

def matvec_ntt(Ahat, vhat):
    return np.array([sum(Ahat[r][s] * vhat[s] % q for s in range(vhat.shape[0])) % q for r in range(Ahat.shape[0])])

def keygen_internal(xi):
    x = H(xi + bytes([K, L]), 128)
    rho, rhop, Kk = x[:32], x[32:96], x[96:]
    Ahat = expand_a(rho)
    s1, s2 = expand_s(rhop)
    t = (intt(matvec_ntt(Ahat, ntt(s1))) + s2) % q
    t1, t0 = power2round(t)
    pk = pk_encode(rho, t1)
    tr = H(pk, 64)
    return dict(pk=pk, rho=rho, K=Kk, tr=tr, s1=s1, s2=s2, t0=t0, t1=t1, Ahat=Ahat, t=t)

def format_message(M, ctx=b''):
    return bytes([0, len(ctx)]) + ctx + M

def mu_of(pk, Mp):
    return H(H(pk, 64) + Mp, 64)

def verify_internal(pk, Mp, sig):
    rho, t1 = pk_decode(pk)
    dec = sig_decode(sig)
    if dec is None: return False
    ct, z, h = dec
    if h is None: return False
    Ahat = expand_a(rho)
    mu = mu_of(pk, Mp)
    c = sample_in_ball(ct)
    w = (intt(matvec_ntt(Ahat, ntt(z % q))) - intt(ntt(c)[None, :] * ntt(t1 * 2**d % q) % q)) % q
    w1 = use_hint(h, w)
    ct2 = H(mu + w1_encode(w1), lam // 4)
    return bool(np.max(np.abs(z)) < gamma1 - beta) and ct == ct2

def sign_internal_det(key, Mp, rnd=bytes(32)):
    """Plain FIPS 204 Algorithm 7 (hedged/deterministic per rnd). Nothing calls it."""
    Ahat = key['Ahat']; s1, s2, t0 = key['s1'], key['s2'], key['t0']
    mu = H(key['tr'] + Mp, 64)
    rhopp = H(key['K'] + rnd + mu, 64)
    kappa = 0
    s1h, s2h, t0h = ntt(s1), ntt(s2), ntt(t0 % q)
    while True:
        y = np.array([bit_unpack(H(rhopp + (kappa + r).to_bytes(2, 'little'), 640), gamma1 - 1, gamma1) for r in range(L)])
        kappa += L
        w = intt(matvec_ntt(Ahat, ntt(y % q)))
        w1 = high_bits(w)
        ct = H(mu + w1_encode(w1), lam // 4)
        c = sample_in_ball(ct); ch = ntt(c)
        cs1 = mod_pm(intt(ch * s1h % q), q); cs2 = mod_pm(intt(ch * s2h % q), q)
        z = y + cs1
        r0 = decompose(w - cs2)[1]
        if np.max(np.abs(z)) >= gamma1 - beta or np.max(np.abs(r0)) >= gamma2 - beta: continue
        ct0 = mod_pm(intt(ch * t0h % q), q)
        if np.max(np.abs(ct0)) >= gamma2: continue
        # MakeHint(-ct0, w - cs2 + ct0)
        r = (w - cs2 + ct0) % q
        h = (high_bits(r) != high_bits((r - ct0) % q)).astype(np.int64)
        if h.sum() > omega: continue
        return sig_encode(ct, mod_pm(z, q), h)
