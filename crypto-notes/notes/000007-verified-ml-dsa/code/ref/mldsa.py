"""ML-DSA-44, -65 and -87 (FIPS 204) with the entries, loop bounds and reveals of ../README.md: a second program for the tests.

The environment variable SET (44, 65 or 87) is read at import. Polynomials are int64 arrays whose last axis has 256 places.
All hashing goes through xof, which tests may replace.
"""
import hashlib
import os
import numpy as np

SET = int(os.environ['SET'])
Q, D = 8380417, 13
K, L, ETA, TAU, OMEGA, GAMMA1, GAMMA2, CT_LEN, BALL_BYTES = {
    44: (4, 4, 2, 39, 80, 1 << 17, (Q - 1) // 88, 32, 256),
    65: (6, 5, 4, 49, 55, 1 << 19, (Q - 1) // 32, 48, 256),
    87: (8, 7, 2, 60, 75, 1 << 19, (Q - 1) // 32, 64, 384)}[SET]
BETA = TAU * ETA
M = (Q - 1) // (2 * GAMMA2)  # the number of values of HighBits
Z_BITS, W_BITS, S_BITS = 1 + (GAMMA1 - 1).bit_length(), (M - 1).bit_length(), (2 * ETA).bit_length()
Z_LEN, S_LEN = 32 * Z_BITS * L, 32 * S_BITS * (L + K)
PK_LEN, SK_LEN, SIG_LEN = 32 + 320 * K, 128 + S_LEN + 32 * D * K, CT_LEN + Z_LEN + OMEGA + K
NTT_BYTES, BOUNDED_BYTES, MAX_ATTEMPTS = 1008, 512, 1024
HALF = 15 if ETA == 2 else 9  # Algorithm 15 keeps the half bytes below this number


def xof(dom, data, n):
    return {'shake256': hashlib.shake_256, 'shake128': hashlib.shake_128}[dom](data).digest(n)

def H(data, n): return bytes(xof('shake256', bytes(data), n))
def G(data, n): return bytes(xof('shake128', bytes(data), n))

# ---- arithmetic
def mod_pm(r, a):  # the representative r' with -ceil(a/2) < r' <= floor(a/2)
    r = r % a
    return np.where(r > a // 2, r - a, r)

def norm(w): return int(np.abs(mod_pm(w, Q)).max())  # infinity norm

ZETAS = np.array([pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)], dtype=np.int64)

def ntt(w):  # Algorithm 41, one layer at a time
    shape, w, n = w.shape, w % Q, 128
    while n >= 1:
        blocks = 128 // n
        w = w.reshape(-1, blocks, 2, n)
        t = ZETAS[blocks:2 * blocks, None] * w[:, :, 1] % Q
        w = np.stack([(w[:, :, 0] + t) % Q, (w[:, :, 0] - t) % Q], axis=2)
        n //= 2
    return w.reshape(shape)

def intt(w):  # Algorithm 42
    shape, w, n = w.shape, w % Q, 1
    while n < 256:
        blocks = 128 // n
        w = w.reshape(-1, blocks, 2, n)
        z = -ZETAS[blocks:2 * blocks][::-1, None]
        w = np.stack([(w[:, :, 0] + w[:, :, 1]) % Q, z * (w[:, :, 0] - w[:, :, 1]) % Q], axis=2)
        n *= 2
    return w.reshape(shape) * 8347681 % Q

def mat_vec(A, v): return (A * v[None] % Q).sum(axis=1) % Q  # Algorithm 48

def power2round(r):  # Algorithm 35
    r = r % Q
    r0 = mod_pm(r, 1 << D)
    return (r - r0) >> D, r0

def decompose(r):  # Algorithm 36; HighBits and LowBits (37, 38) are its two parts
    r = r % Q
    r0 = mod_pm(r, 2 * GAMMA2)
    edge = (r - r0) == Q - 1
    return np.where(edge, 0, (r - r0) // (2 * GAMMA2)), np.where(edge, r0 - 1, r0)

def make_hint(z, r):  # Algorithm 39
    return (decompose(r)[0] != decompose(r + z)[0]).astype(np.int64)

def use_hint(h, r):  # Algorithm 40
    r1, r0 = decompose(r)
    return np.where(h == 1, np.where(r0 > 0, r1 + 1, r1 - 1) % M, r1)

# ---- encodings
def pack(w, bits):  # Algorithm 16 on each polynomial; BitPack (17) is pack(b - w, bits)
    assert 0 <= w.min() and w.max() < 1 << bits
    b = (w.reshape(-1, 1) >> np.arange(bits)) & 1
    return np.packbits(b.astype(np.uint8).ravel(), bitorder='little').tobytes()

def unpack(v, bits):  # Algorithm 18 on each polynomial; BitUnpack (19) is b - unpack(v, bits)
    b = np.unpackbits(np.frombuffer(v, dtype=np.uint8), bitorder='little').astype(np.int64)
    return (b.reshape(-1, bits) << np.arange(bits)).sum(axis=1).reshape(-1, 256)

def hint_pack(h):  # Algorithm 20
    y, index = bytearray(OMEGA + K), 0
    for i in range(K):
        for j in np.flatnonzero(h[i]):
            y[index] = int(j)
            index += 1
        y[OMEGA + i] = index
    return bytes(y)

def hint_unpack(y):  # Algorithm 21; None if malformed
    h, index = np.zeros((K, 256), dtype=np.int64), 0
    for i in range(K):
        if y[OMEGA + i] < index or y[OMEGA + i] > OMEGA:
            return None
        first = index
        while index < y[OMEGA + i]:
            if index > first and y[index - 1] >= y[index]:
                return None
            h[i, y[index]] = 1
            index += 1
    return None if any(y[index:OMEGA]) else h

def sk_decode(sk):  # Algorithm 25
    s = ETA - unpack(sk[128:128 + S_LEN], S_BITS)
    t0 = (1 << (D - 1)) - unpack(sk[128 + S_LEN:], D)
    return sk[:32], sk[32:64], sk[64:128], s[:L], s[L:], t0

# ---- sampling; each function gives None if a stream runs out
def sample_in_ball(ct):  # Algorithm 29
    s = H(ct, BALL_BYTES)
    signs, pos, c = int.from_bytes(s[:8], 'little'), 8, [0] * 256
    for i in range(256 - TAU, 256):
        while pos < BALL_BYTES and s[pos] > i:
            pos += 1
        if pos == BALL_BYTES:
            return None
        j, pos = s[pos], pos + 1
        c[i] = c[j]
        c[j] = 1 - 2 * ((signs >> (i + TAU - 256)) & 1)
    return np.array(c, dtype=np.int64)

def expand_a(rho):  # Algorithms 32, 30, 14
    A = np.zeros((K, L, 256), dtype=np.int64)
    for r in range(K):
        for s in range(L):
            b = np.frombuffer(G(rho + bytes([s, r]), NTT_BYTES), dtype=np.uint8).astype(np.int64).reshape(-1, 3)
            z = b[:, 0] + (b[:, 1] << 8) + ((b[:, 2] & 127) << 16)
            z = z[z < Q]
            if len(z) < 256:
                return None
            A[r, s] = z[:256]
    return A

def rej_bounded(stream):  # Algorithms 31, 15 on the bytes of the stream
    a = [ETA - x % (2 * ETA + 1) for b in stream for x in (b % 16, b // 16) if x < HALF]
    return a[:256] if len(a) >= 256 else None

def expand_mask(rho, kappa):  # Algorithm 34
    return GAMMA1 - unpack(b''.join(H(rho + (kappa + r).to_bytes(2, 'little'), 32 * Z_BITS) for r in range(L)), Z_BITS)

# ---- key generation
def keygen_events(xi):  # Algorithms 6, 33, 22, 24
    seed = H(xi + bytes([K, L]), 128)
    rho, rho1, key = seed[:32], seed[32:96], seed[96:]
    streams = [H(rho1 + bytes([r, 0]), BOUNDED_BYTES) for r in range(L + K)]
    ev = [('reveal', list(rho))]
    ev += [('reveal', [int(b % 16 < HALF) + 2 * int(b // 16 < HALF) for b in s]) for s in streams]
    A, s = expand_a(rho), [rej_bounded(x) for x in streams]
    if A is None or None in s:
        return ev + [('reply', b'', b'')]
    s = np.array(s, dtype=np.int64)
    t1, t0 = power2round(intt(mat_vec(A, ntt(s[:L]))) + s[L:])
    pk = rho + pack(t1, 10)
    sk = rho + key + H(pk, 64) + pack(ETA - s, S_BITS) + pack((1 << (D - 1)) - t0, D)
    return ev + [('reveal', list(pk[32:])), ('reply', pk, sk)]

def keygen(xi):
    _, pk, sk = keygen_events(xi)[-1]
    return (pk, sk) if pk else None

# ---- signing
def attempts(sk, mu, rnd):
    """Algorithm 7 without line 6: one dict for each attempt, the empty list if ExpandA runs out.
    y and z are centred modulo q. In an attempt that is not full, c, z, r0, h and the ok bits are None."""
    rho, key, _, s1, s2, t0 = sk_decode(sk)
    secrets, A = ntt(np.concatenate([s1, s2, t0])), expand_a(rho)
    if A is None:
        return []
    rho2, out = H(key + rnd + mu, 64), []
    for kappa in range(0, L * MAX_ATTEMPTS, L):
        y = expand_mask(rho2, kappa)
        w = intt(mat_vec(A, ntt(y)))
        w1 = decompose(w)[0]
        ct = H(mu + pack(w1, W_BITS), CT_LEN)
        c = sample_in_ball(ct)
        p = dict(kappa=kappa, y=y, w1=w1, ct=ct, c=c, full=c is not None, accept=False,
                 z=None, r0=None, h=None, okZ=None, okR=None, okH=None)
        out.append(p)
        if c is None:
            break
        cs1, cs2, ct0 = np.split(intt(ntt(c) * secrets), [L, L + K])
        z, r0, h = mod_pm(y + cs1, Q), decompose(w - cs2)[1], make_hint(-ct0, w - cs2 + ct0)
        p.update(z=z, r0=r0, h=h, okZ=norm(z) < GAMMA1 - BETA, okR=norm(r0) < GAMMA2 - BETA,
                 okH=norm(ct0) < GAMMA2 and int(h.sum()) <= OMEGA)
        p['accept'] = p['okZ'] and p['okR'] and p['okH']
        if p['accept']:
            break
    return out

def sign_events(sk, mu, rnd, quick):
    ev, sig = [('reveal', list(sk[:32]))], b''
    for p in attempts(sk, mu, rnd):
        if quick:
            ev.append(('reveal', list(p['ct'])))
            for bit in ('okR', 'okZ', 'okH') if p['full'] else ():
                ev.append(('reveal', [int(p[bit])]))
                if not p[bit]:
                    break
        else:
            ev.append(('reveal', [1 if p['accept'] else 0 if p['full'] else 2]))
            if p['accept']:
                ev.append(('reveal', list(p['ct'])))
        if p['accept']:
            zb = pack(GAMMA1 - p['z'], Z_BITS)
            ev += [('reveal', list(zb)), ('reveal', p['h'].ravel().tolist())]
            sig = p['ct'] + zb + hint_pack(p['h'])  # Algorithm 26
    return ev + [('reply', sig, b'')]

def sign_mu(sk, mu, rnd): return sign_events(sk, mu, rnd, False)[-1][1] or None
def refused(Mprime): return SET == 87 and len(Mprime) == 0  # tr || M' would be as long as c~

def sign(sk, Mprime, rnd):  # Algorithm 7
    return None if refused(Mprime) else sign_mu(sk, H(sk[64:128] + Mprime, 64), rnd)

# ---- verification
def verify(pk, Mprime, sig):  # Algorithms 8, 23, 27
    if len(pk) != PK_LEN or len(sig) != SIG_LEN or refused(Mprime):
        return False
    rho, t1 = pk[:32], unpack(pk[32:], 10)
    ct, z, h = sig[:CT_LEN], GAMMA1 - unpack(sig[CT_LEN:CT_LEN + Z_LEN], Z_BITS), hint_unpack(sig[CT_LEN + Z_LEN:])
    if h is None:
        return False
    A, mu, c = expand_a(rho), H(H(pk, 64) + Mprime, 64), sample_in_ball(ct)
    if A is None or c is None:
        return False
    w = intt(mat_vec(A, ntt(z)) - ntt(c) * ntt(t1 << D))
    return norm(z) < GAMMA1 - BETA and ct == H(mu + pack(use_hint(h, w), W_BITS), CT_LEN)

# ---- entries
def call(entry, inp, msg, priv, coins):
    inp, msg, priv, coins = map(bytes, (inp, msg, priv, coins))
    empty = [('reply', b'', b'')]
    if entry == 'verify':
        shown = [('reveal', list(priv))] if len(inp) == PK_LEN and len(priv) == SIG_LEN and (msg or SET != 87) else []
        return shown + [('reply', bytes([verify(inp, msg, priv)]), b'')]
    if entry == 'keygen':
        return keygen_events(coins) if len(coins) == 32 else empty
    if entry not in ('sign', 'quick', 'sign_mu', 'quick_mu'):
        raise ValueError('unknown entry')
    if len(priv) != SK_LEN or len(coins) != 32 or (len(msg) != 64 if entry.endswith('_mu') else refused(msg)):
        return empty
    mu = msg if entry.endswith('_mu') else H(priv[64:128] + msg, 64)
    return sign_events(priv, mu, coins, entry.startswith('quick'))
