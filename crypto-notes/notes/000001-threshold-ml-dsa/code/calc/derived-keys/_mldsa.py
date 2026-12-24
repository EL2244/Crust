"""The parts of FIPS 204 (ML-DSA-65) that the scripts need, on numpy arrays."""
import hashlib
import numpy as np

Q, K, L, TAU, BETA, D, OMEGA = 8380417, 6, 5, 49, 196, 13, 55
G1, G2 = 1 << 19, (Q - 1) // 32
_brv = [int(f"{i:08b}"[::-1], 2) for i in range(256)]
_z = [pow(1753, _brv[i], Q) for i in range(256)]


def ntt(a):
    a = np.array(a, dtype=np.int64) % Q
    m, ln = 0, 128
    while ln >= 1:
        for s in range(0, 256, 2 * ln):
            m += 1
            t = _z[m] * a[..., s + ln:s + 2 * ln] % Q
            a[..., s + ln:s + 2 * ln] = (a[..., s:s + ln] - t) % Q
            a[..., s:s + ln] = (a[..., s:s + ln] + t) % Q
        ln //= 2
    return a


def intt(a):
    a = np.array(a, dtype=np.int64) % Q
    m, ln = 256, 1
    while ln < 256:
        for s in range(0, 256, 2 * ln):
            m -= 1
            t = a[..., s:s + ln].copy()
            a[..., s:s + ln] = (t + a[..., s + ln:s + 2 * ln]) % Q
            a[..., s + ln:s + 2 * ln] = (Q - _z[m]) * ((t - a[..., s + ln:s + 2 * ln]) % Q) % Q
        ln *= 2
    return a * 8347681 % Q


def expand_a(rho):
    A = np.zeros((K, L, 256), dtype=np.int64)
    for r in range(K):
        for s in range(L):
            b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(840 + 168), dtype=np.uint8).astype(np.int64)
            v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
            A[r, s] = v[v < Q][:256]
    return A


def mat(Ahat, vhat):
    """A times v, both in the NTT domain; v may carry leading axes."""
    return np.stack([(Ahat[r] * vhat % Q).sum(axis=-2) % Q for r in range(K)], axis=-2)


def sample_in_ball(ct):
    s = hashlib.shake_256(ct).digest(8 + 1024)
    signs, pos, c = int.from_bytes(s[:8], "little"), 8, [0] * 256
    for i in range(256 - TAU, 256):
        while s[pos] > i:
            pos += 1
        j = s[pos]
        pos += 1
        c[i], c[j] = c[j], 1 - 2 * (signs & 1)
        signs >>= 1
    return np.array(c, dtype=np.int64)


def centre(a, m=Q):
    a = a % m
    return np.where(a > m // 2, a - m, a)


def high_bits(r):
    r = r % Q
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    return np.where(r - r0 == Q - 1, 0, (r - r0) // (2 * G2))


def power2round(t):
    t0 = t % (1 << D)
    t0 = np.where(t0 > 1 << (D - 1), t0 - (1 << D), t0)
    return (t - t0) >> D, t0


def pack(a, bits):
    x = (a.reshape(-1, 1) >> np.arange(bits)) & 1
    return np.packbits(x.reshape(-1).astype(np.uint8), bitorder="little").tobytes()


def pk_encode(rho, t1):
    return rho + pack(t1, 10)


def message_rep(pk, msg):
    tr = hashlib.shake_256(pk).digest(64)
    return hashlib.shake_256(tr + b"\0\0" + msg).digest(64)


def challenge(mu, w1):
    return hashlib.shake_256(mu + pack(w1, 4)).digest(48)


def sig_encode(ct, z, h):
    y, n = bytearray(OMEGA + K), 0
    for i in range(K):
        for j in np.nonzero(h[i])[0]:
            y[n] = j
            n += 1
        y[OMEGA + i] = n
    return ct + pack(G1 - z, 20) + bytes(y)
