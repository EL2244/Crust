"""The standard functions that Rime calls: FIPS 202, SP 800-185, FIPS 203 (ML-KEM-1024) and FIPS 204 (ML-DSA).

Each function follows the algorithm that its comment names. A vector of polynomials is a flat numpy array of
256 coefficients per polynomial. Nothing here runs in constant time.
"""
import functools
import hashlib
from dataclasses import dataclass

import numpy as np
from Cryptodome.Hash import SHAKE128 as _S128, SHAKE256 as _S256, cSHAKE256 as _C256


def shake128(data):
    """A stream: read(n) gives the next n bytes."""
    return _S128.new(data)


def shake256(data):
    return _S256.new(data)


def kmacxof256(key, data, custom):
    """KMACXOF256 of SP 800-185, section 4.3.1, for a key of 32 bytes."""
    return _C256._new((b"\x01\x88\x02\x01\x00" + key).ljust(136, b"\0") + data + b"\x00\x01", custom, b"KMAC")


def pack(values, bits):
    """Each value modulo 2^bits in that many bits, low bit first."""
    a = (np.asarray(values, np.int64) % 2**bits).astype("<u8").reshape(-1, 1)
    return np.packbits(np.unpackbits(a.view(np.uint8), axis=1, bitorder="little")[:, :bits], bitorder="little").tobytes()


def unpack(data, bits):
    count = 8 * len(data) // bits
    flat = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little")[:count * bits].reshape(count, bits)
    return flat.astype(np.int64) @ (1 << np.arange(bits, dtype=np.int64))


# FIPS 204. ML-DSA-65 and ML-DSA-87 share q, d, gamma1 and gamma2.

q, d, GAMMA1, GAMMA2 = 8380417, 13, 2**19, (8380417 - 1) // 32


@dataclass(frozen=True)
class Level:
    k: int
    l: int
    eta: int
    tau: int
    beta: int
    omega: int
    ctilde: int  # bytes of the commitment hash


MLDSA = {65: Level(6, 5, 4, 49, 196, 55, 48), 87: Level(8, 7, 2, 60, 120, 75, 64)}

_ROOTS = [2 * int(format(i, "08b")[::-1], 2) + 1 for i in range(256)]
_NTT = np.array([[pow(1753, r * j, q) for r in _ROOTS] for j in range(256)], np.int64)
_NTT_INVERSE = np.array([[pow(1753, -r * j, q) * pow(256, -1, q) % q for j in range(256)] for r in _ROOTS], np.int64)


def ntt(x):
    """Algorithm 41 on each polynomial: value i is the polynomial at zeta^(2 BitRev8(i) + 1)."""
    return (x % q).reshape(-1, 256) @ _NTT % q


def ntt_inverse(x):
    """Algorithm 42, flattened again."""
    return ((x % q).reshape(-1, 256) @ _NTT_INVERSE % q).flatten()


def _rej_ntt_poly(seed):
    """Algorithm 30."""
    stream, out = shake128(seed), np.zeros(0, np.int64)
    while len(out) < 256:
        z = unpack(stream.read(3 * 280), 24) % 2**23
        out = np.concatenate([out, z[z < q]])
    return out[:256]


@functools.lru_cache(64)
def expand_a(level, rho):
    """Algorithm 32: the matrix in the NTT domain, of shape (k, l, 256)."""
    p = MLDSA[level]
    return np.array([[_rej_ntt_poly(rho + bytes([s, r])) for s in range(p.l)] for r in range(p.k)])


def times_a(a_hat, x):
    """A x mod q, for x in coefficients."""
    return ntt_inverse((a_hat * ntt(x) % q).sum(1))


def sample_in_ball(level, ctilde):
    """Algorithm 29."""
    stream, tau = shake256(ctilde), MLDSA[level].tau
    signs, c = int.from_bytes(stream.read(8), "little"), np.zeros(256, np.int64)
    for i in range(256 - tau, 256):
        j = stream.read(1)[0]
        while j > i:
            j = stream.read(1)[0]
        c[i] = c[j]
        c[j] = 1 - 2 * (signs >> i + tau - 256 & 1)
    return c


def coefficients(eta, half_bytes):
    """Algorithm 15 on each half-byte, with the refused ones left out."""
    return 2 - half_bytes[half_bytes < 15] % 5 if eta == 2 else 4 - half_bytes[half_bytes < 9]


def expand_s(level, rho_prime):
    """Algorithm 33 with Algorithm 31: s1 and s2 in one vector."""
    p, out = MLDSA[level], []
    for r in range(p.l + p.k):
        stream, found = shake256(rho_prime + r.to_bytes(2, "little")), np.zeros(0, np.int64)
        while len(found) < 256:
            found = np.concatenate([found, coefficients(p.eta, unpack(stream.read(136), 4))])
        out.append(found[:256])
    return np.concatenate(out)


def _centred(r, m):
    r = r % m
    return r - m * (r > m // 2)


def power2round(r):
    """Algorithm 35."""
    r0 = _centred(r % q, 2**d)
    return (r % q - r0) >> d, r0


def decompose(r):
    """Algorithm 36."""
    r = r % q
    r0 = _centred(r, 2 * GAMMA2)
    top = r - r0 == q - 1
    return np.where(top, 0, (r - r0) // (2 * GAMMA2)), r0 - top


def high_bits(r):
    return decompose(r)[0]


def use_hint(h, r):
    """Algorithm 40."""
    r1, r0 = decompose(r)
    return np.where(h != 0, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)


def w1_encode(w1):
    return pack(w1, 4)


def pk_encode(rho, t1):
    return rho + pack(t1, 10)


def sig_encode(level, ctilde, z, h):
    """Algorithm 26 with Algorithm 20."""
    p, total = MLDSA[level], 0
    hints = bytearray(p.omega + p.k)
    for i in range(p.k):
        for j in np.flatnonzero(h[256 * i:256 * i + 256]):
            hints[total], total = j, total + 1
        hints[p.omega + i] = total
    return ctilde + pack(GAMMA1 - z, 20) + bytes(hints)


def _hint_decode(p, data):
    """Algorithm 21; None if malformed."""
    h, index = np.zeros(256 * p.k, np.int64), 0
    for i in range(p.k):
        if not index <= data[p.omega + i] <= p.omega:
            return None
        first = index
        while index < data[p.omega + i]:
            if index > first and data[index - 1] >= data[index]:
                return None
            h[256 * i + data[index]] = 1
            index += 1
    return None if any(data[index:p.omega]) else h


def _times(c, x):
    """The product of one polynomial c with each polynomial of x, centred mod q."""
    return _centred(ntt_inverse(ntt(c) * ntt(x)), q)


def message_hash(pk, ctx, message):
    """mu of the pure mode (Algorithms 2, 3, 7 and 8)."""
    return shake256(shake256(pk).read(64) + bytes([0, len(ctx)]) + ctx + message).read(64)


@functools.lru_cache(4096)
def verify(level, pk, ctx, message, sig):
    """ML-DSA.Verify (Algorithms 3 and 8)."""
    p = MLDSA[level]
    if len(ctx) > 255 or len(pk) != 32 + 320 * p.k or len(sig) != p.ctilde + 640 * p.l + p.omega + p.k:
        return False
    ctilde, z = sig[:p.ctilde], GAMMA1 - unpack(sig[p.ctilde:p.ctilde + 640 * p.l], 20)
    h = _hint_decode(p, sig[p.ctilde + 640 * p.l:])
    if h is None or np.abs(z).max() >= GAMMA1 - p.beta:
        return False
    c, t1 = sample_in_ball(level, ctilde), unpack(pk[32:], 10)
    w1 = use_hint(h, times_a(expand_a(level, pk[:32]), z) - _times(c, t1 << d))
    return shake256(message_hash(pk, ctx, message) + w1_encode(w1)).read(p.ctilde) == ctilde


@functools.lru_cache(256)
def keygen(level, xi):
    """ML-DSA.KeyGen_internal (Algorithm 6): the public key, and the secret key in parts."""
    p = MLDSA[level]
    seeds = shake256(xi + bytes([p.k, p.l])).read(128)
    rho, s = seeds[:32], expand_s(level, seeds[32:96])
    s1, s2 = s[:256 * p.l], s[256 * p.l:]
    t1, t0 = power2round(times_a(expand_a(level, rho), s1) + s2)
    pk = pk_encode(rho, t1)
    return pk, (level, pk, seeds[96:], s1, s2, t0)


def sign(sk, ctx, message, rnd, passes=1000):
    """ML-DSA.Sign (Algorithms 2 and 7) on the 32 bytes rnd; None if no pass of the loop succeeds."""
    level, pk, key, s1, s2, t0 = sk
    p, mu = MLDSA[level], message_hash(pk, ctx, message)
    a_hat, seed = expand_a(level, pk[:32]), shake256(key + rnd + mu).read(64)
    for kappa in range(0, passes * p.l, p.l):
        y = np.concatenate([GAMMA1 - unpack(shake256(seed + (kappa + r).to_bytes(2, "little")).read(640), 20) for r in range(p.l)])
        w = times_a(a_hat, y)
        ctilde = shake256(mu + w1_encode(high_bits(w))).read(p.ctilde)
        c = sample_in_ball(level, ctilde)
        z, r, ct0 = y + _times(c, s1), w - _times(c, s2), _times(c, t0)
        if np.abs(z).max() >= GAMMA1 - p.beta or np.abs(decompose(r)[1]).max() >= GAMMA2 - p.beta:
            continue
        h = high_bits(r + ct0) != high_bits(r)
        if np.abs(ct0).max() < GAMMA2 and h.sum() <= p.omega:
            return sig_encode(level, ctilde, z, h)


def filled(pk):
    """The test for blank keys of specs/definitions.md, no part of FIPS 204: at most 96 coefficients of t1 are 0 or 1023."""
    return int(np.isin(unpack(pk[32:], 10), (0, 1023)).sum()) <= 96


def verify_listed(pk, ctx, message, sig):
    """ML-DSA-87 verification under a key that a list names. No signature counts under a blank key."""
    return filled(pk) and verify(87, pk, ctx, message, sig)


# FIPS 203, ML-KEM-1024.

_KQ, _K, _DU, _DV = 3329, 4, 11, 5
_BREV7 = [int(format(i, "07b")[::-1], 2) for i in range(128)]
_KGAMMA = np.array([pow(17, 2 * b + 1, _KQ) for b in _BREV7], np.int64)
# The NTT of Algorithm 9 maps even and odd coefficients alike: pair i is the polynomial mod X^2 - gamma_i.
_KNTT = np.array([[pow(int(g), j, _KQ) for g in _KGAMMA] for j in range(128)], np.int64)
_KNTT_INVERSE = np.array([[pow(int(g), -j, _KQ) * 3303 % _KQ for j in range(128)] for g in _KGAMMA], np.int64)


def _kem_ntt(f, matrix=_KNTT):
    return (matrix.T @ (f % _KQ).reshape(128, 2) % _KQ).flatten()


def _kem_multiply(f, g):
    """Algorithms 11 and 12."""
    out = np.empty(256, np.int64)
    out[0::2] = (f[0::2] * g[0::2] + f[1::2] * g[1::2] % _KQ * _KGAMMA) % _KQ
    out[1::2] = (f[0::2] * g[1::2] + f[1::2] * g[0::2]) % _KQ
    return out


def _compress(x, bits):
    return pack((x * 2**bits + _KQ // 2) // _KQ, bits)


def _decompress(data, bits):
    return (unpack(data, bits) * _KQ + 2**(bits - 1)) >> bits


def _sample_ntt(seed):
    """Algorithm 7."""
    stream, out = shake128(seed), np.zeros(0, np.int64)
    while len(out) < 256:
        z = unpack(stream.read(504), 12)
        out = np.concatenate([out, z[z < _KQ]])
    return out[:256]


def _noise(seed, index):
    """Algorithm 8 at eta = 2 on the PRF of section 4.1."""
    b = unpack(shake256(seed + bytes([index])).read(128), 1).reshape(256, 4)
    return b[:, 0] + b[:, 1] - b[:, 2] - b[:, 3]


def _matrix(rho):
    return [[_sample_ntt(rho + bytes([j, i])) for j in range(_K)] for i in range(_K)]


def _encrypt(ek, m, r):
    """Algorithm 14."""
    t, a = (unpack(ek[:1536], 12) % _KQ).reshape(_K, 256), _matrix(ek[1536:])
    y = [_kem_ntt(_noise(r, i)) for i in range(_K)]
    u = [_kem_ntt(sum(_kem_multiply(a[j][i], y[j]) for j in range(_K)), _KNTT_INVERSE) + _noise(r, _K + i) for i in range(_K)]
    v = _kem_ntt(sum(_kem_multiply(t[i], y[i]) for i in range(_K)), _KNTT_INVERSE) + _noise(r, 2 * _K) + _decompress(m, 1)
    return _compress(np.concatenate(u) % _KQ, _DU) + _compress(v % _KQ, _DV)


def kem_keygen(d_seed, z):
    """Algorithms 16 and 13: (ek, dk)."""
    seeds = hashlib.sha3_512(d_seed + bytes([_K])).digest()
    a, s = _matrix(seeds[:32]), [_kem_ntt(_noise(seeds[32:], i)) for i in range(_K)]
    t = [sum(_kem_multiply(a[i][j], s[j]) for j in range(_K)) + _kem_ntt(_noise(seeds[32:], _K + i)) for i in range(_K)]
    ek = pack(np.concatenate(t) % _KQ, 12) + seeds[:32]
    return ek, pack(np.concatenate(s), 12) + ek + hashlib.sha3_256(ek).digest() + z


def kem_encaps(ek, m):
    """Algorithm 17: (shared key, ciphertext)."""
    seeds = hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()
    return seeds[:32], _encrypt(ek, m, seeds[32:])


def kem_decaps(dk, ct):
    """Algorithms 18 and 15."""
    s, ek, h, z = (unpack(dk[:1536], 12) % _KQ).reshape(_K, 256), dk[1536:3104], dk[3104:3136], dk[3136:]
    u, v = _decompress(ct[:1408], _DU).reshape(_K, 256), _decompress(ct[1408:], _DV)
    w = v - _kem_ntt(sum(_kem_multiply(s[i], _kem_ntt(u[i])) for i in range(_K)), _KNTT_INVERSE)
    m = _compress(w % _KQ, 1)
    seeds = hashlib.sha3_512(m + h).digest()
    return seeds[:32] if _encrypt(ek, m, seeds[32:]) == ct else shake256(z + ct).read(32)


def kem_key_valid(ek):
    """The input check of section 7.2, and the test for blank keys: no aligned block of 32 coefficients is zero."""
    return len(ek) == 1568 and bool((unpack(ek[:1536], 12) < _KQ).all()) and all(any(ek[o:o + 48]) for o in range(0, 1536, 48))
