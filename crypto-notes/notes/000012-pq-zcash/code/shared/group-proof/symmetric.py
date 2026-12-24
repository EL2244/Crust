"""TurboSHAKE256 and AES-256 block encryption in plain Python, for the test-data generators."""
M = (1 << 64) - 1
RC = []
_r = 1
for _ in range(24):
    _c = 0
    for _j in range(7):
        _c |= (_r & 1) << (2 ** _j - 1)  # FIPS 202: constant terms of the powers of x modulo x^8 + x^6 + x^5 + x^4 + 1
        _r <<= 1
        if _r > 255:
            _r ^= 0b101110001
    RC.append(_c)
PI = []
_x, _y = 1, 0
for _t in range(24):
    _X, _Y = _y, (2 * _x + 3 * _y) % 5
    PI.append((_x + 5 * _y, _X + 5 * _Y, (_t + 1) * (_t + 2) // 2 % 64))
    _x, _y = _X, _Y


def keccak_p(a, rounds=12):
    for rc in RC[24 - rounds:]:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[x - 1] ^ (c[x - 4] << 1 & M | c[x - 4] >> 63) for x in range(5)]
        b = [a[0] ^ d[0]] * 25
        for s, t, r in PI:
            v = a[s] ^ d[s % 5]
            b[t] = v << r & M | v >> 64 - r
        a = [b[y + x] ^ ~b[y + (x + 1) % 5] & b[y + (x + 2) % 5] for y in (0, 5, 10, 15, 20) for x in range(5)]
        a[0] ^= rc
    return a


def turboshake256(data, n, domain=0x1F, rounds=12):
    m = bytearray(data + bytes([domain]))
    m += bytes(-len(m) % 136)
    m[-1] ^= 128
    a = [0] * 25
    for o in range(0, len(m), 136):
        for i in range(17):
            a[i] ^= int.from_bytes(m[o + 8 * i:o + 8 * i + 8], 'little')
        a = keccak_p(a, rounds)
    out = b''
    while True:
        out += b''.join(v.to_bytes(8, 'little') for v in a[:17])
        if len(out) >= n:
            return out[:n]
        a = keccak_p(a, rounds)


xt = lambda v: (v << 1 ^ (v >> 7) * 0x1B) & 255
POWERS = [1]  # of x + 1, which generates the nonzero elements of GF(2^8)
for _ in range(254):
    POWERS.append(POWERS[-1] ^ xt(POWERS[-1]))


def sbox(v):
    """FIPS 197, Section 5.1.1: invert in GF(2^8), then apply the affine map."""
    b = POWERS[-POWERS.index(v)] if v else 0
    bits = [sum(b >> (i + j) % 8 & 1 for j in (0, 4, 5, 6, 7)) % 2 for i in range(8)]
    return sum(bit << i for i, bit in enumerate(bits)) ^ 0x63


SB = [sbox(v) for v in range(256)]


def aes256_ecb(key, data):
    w = [list(key[4 * i:4 * i + 4]) for i in range(8)]
    rc = 1
    for i in range(8, 60):
        t = w[-1]
        if i % 8 == 0:
            t = [SB[v] for v in t[1:] + t[:1]]
            t[0] ^= rc
            rc = xt(rc)
        elif i % 8 == 4:
            t = [SB[v] for v in t]
        w.append([u ^ v for u, v in zip(w[i - 8], t)])
    k = sum(w, [])
    out = b''
    for o in range(0, len(data), 16):
        s = [u ^ v for u, v in zip(data[o:o + 16], k)]
        for r in range(1, 15):
            s = [SB[s[5 * i % 16]] for i in range(16)]
            if r < 14:
                s = [s[c + j] ^ s[c] ^ s[c + 1] ^ s[c + 2] ^ s[c + 3] ^ xt(s[c + j] ^ s[c + (j + 1) % 4])
                     for c in (0, 4, 8, 12) for j in range(4)]
            s = [u ^ v for u, v in zip(s, k[16 * r:])]
        out += bytes(s)
    return out


if __name__ == '__main__':
    import hashlib
    d = bytes(range(200))
    assert turboshake256(d, 200, rounds=24) == hashlib.shake_256(d).digest(200), 'SHAKE256 at 24 rounds'
    assert aes256_ecb(bytes(range(32)), bytes(range(0, 256, 17))).hex() == '8ea2b7ca516745bfeafc49904b496089', 'AES-256 vector'
    print('SHAKE256 at 24 rounds and the AES-256 vector of FIPS 197 agree')
