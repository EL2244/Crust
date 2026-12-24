#!/usr/bin/env python3
"""edges.py OUT: writes edge_*.txt, cases built for boundaries that the published vectors do not reach."""
import hashlib, sys

q = 3329
ZETA = [pow(17, int(f'{i:07b}'[::-1], 2), q) for i in range(128)]
H = lambda b: hashlib.sha3_256(b).digest()


def ntt(f):
    f, i, n = list(f), 1, 128
    while n > 1:
        for start in range(0, 256, 2 * n):
            for j in range(start, start + n):
                t = ZETA[i] * f[j + n]
                f[j], f[j + n] = (f[j] + t) % q, (f[j] - t) % q
            i += 1
        n //= 2
    return f


def inverse(f):
    f, i, n = list(f), 127, 2
    while n < 256:
        for start in range(0, 256, 2 * n):
            for j in range(start, start + n):
                f[j], f[j + n] = (f[j] + f[j + n]) % q, ZETA[i] * (f[j + n] - f[j]) % q
            i -= 1
        n *= 2
    return [3303 * x % q for x in f]


def pairs(f, g):
    return [(f[2 * i], f[2 * i + 1], g[2 * i], g[2 * i + 1], 17 * ZETA[i] ** 2) for i in range(128)]


times = lambda f, g: [x % q for a, b, c, d, r in pairs(f, g) for x in (a * c + b * d * r, a * d + b * c)]
over = lambda f, g: [x * pow(c * c - d * d * r, -1, q) % q for a, b, c, d, r in pairs(f, g) for x in (a * c - b * d * r, b * c - a * d)]
add = lambda *f: [sum(x) % q for x in zip(*f)]
encode = lambda d, f: sum(x << d * i for i, x in enumerate(f)).to_bytes(32 * d, 'little')
decode = lambda d, b: [int.from_bytes(b, 'little') >> d * i & (1 << d) - 1 for i in range(256)]
compress = lambda d, f: [((x << d + 1) + q) // (2 * q) % (1 << d) for x in f]
decompress = lambda d, f: [(2 * q * y + (1 << d)) >> d + 1 for y in f]


def entry(seed):
    n = int.from_bytes(hashlib.shake_128(seed).digest(840), 'little')
    return [x for x in (n >> 12 * i & 4095 for i in range(560)) if x < q][:256]


def noise(eta, seed, nonce):
    n = int.from_bytes(hashlib.shake_256(seed + bytes([nonce])).digest(64 * eta), 'little')
    ones = lambda i: bin(n >> eta * i & (1 << eta) - 1).count('1')
    return [(ones(2 * i) - ones(2 * i + 1)) % q for i in range(256)]


def encapsulate(k, eta, du, dv, ek, m):
    """The key, the ciphertext, and u and v as decryption reads them."""
    g = hashlib.sha3_512(m + H(ek)).digest()
    t, rho = [decode(12, ek[384 * i:384 * i + 384]) for i in range(k)], ek[-32:]
    y = [ntt(noise(eta, g[32:], i)) for i in range(k)]
    u = [compress(du, add(inverse(add(*(times(entry(rho + bytes([i, j])), y[j]) for j in range(k)))), noise(2, g[32:], k + i))) for i in range(k)]
    v = compress(dv, add(inverse(add(*map(times, t, y))), noise(2, g[32:], 2 * k), decompress(1, decode(1, m))))
    return g[:32], b''.join(encode(du, f) for f in u) + encode(dv, v), [ntt(decompress(du, f)) for f in u], decompress(dv, v)


kem = []
for name, k, eta, du, dv in ('512', 2, 3, 10, 4), ('768', 3, 2, 10, 4), ('1024', 4, 2, 11, 5):
    # Decapsulation checks only the hash, so t may be unreduced, and s may be such that v - s.u takes chosen values.
    raw = hashlib.shake_128(name.encode()).digest(768 * k + 96)
    ek, z, m = raw[:384 * k + 32], raw[-64:-32], raw[-32:]
    key, c, u, v = encapsulate(k, eta, du, dv, ek, m)
    w = [((832, 2497), (833, 2496))[bit][i % 2] for i, bit in enumerate(decode(1, m))]
    s = [decode(12, raw[384 * (k + i) + 32:384 * (k + i + 1) + 32]) for i in range(1, k)]
    first = over(add(ntt(add(v, [-x for x in w])), *([-x for x in times(f, g)] for f, g in zip(s, u[1:]))), u[0])
    dk = b''.join(encode(12, f) for f in [first] + s) + ek + H(ek) + z
    kem.append(f'kem-decaps {name} 1 {dk.hex()} {c.hex()} {key.hex()}')
    for at in 0, 31:
        wrong = bytearray(dk)
        wrong[768 * k + 32 + at] ^= 1
        kem.append(f'kem-check-dk {name} 0 {wrong.hex()}')
    kem.append(f'kem-check-ek {name} 0 ' + bytes(384 * k + 31).hex())
    for ok, last in (1, q - 1), (0, q), (0, 4095):
        kem.append(f'kem-check-ek {name} {ok} ' + (encode(12, [q - 1] * 256) * (k - 1) + encode(12, [q - 1] * 255 + [last]) + z).hex())

Q = 8380417
shake = lambda b, n: hashlib.shake_256(b).digest(n)
pack = lambda bits, f: sum(x << bits * i for i, x in enumerate(f)).to_bytes(32 * bits, 'little')


def column(rho, row):
    """Entry (row, 0) of the matrix of ML-DSA, after the inverse transform."""
    n = int.from_bytes(hashlib.shake_128(rho + bytes([0, row])).digest(840), 'little')
    f = [x for x in (n >> 24 * i & 0x7fffff for i in range(280)) if x < Q][:256]
    m, n = 256, 1
    while n < 256:
        for start in range(0, 256, 2 * n):
            m -= 1
            zeta = pow(1753, int(f'{m:08b}'[::-1], 2), Q)
            for j in range(start, start + n):
                f[j], f[j + n] = (f[j] + f[j + n]) % Q, zeta * (f[j + n] - f[j]) % Q
        n *= 2
    return [8347681 * x % Q for x in f]


dsa = []
for name, k, l, eta, lam, bits, parts, omega in ('44', 4, 4, 2, 32, 18, 44, 80), ('65', 6, 5, 4, 48, 20, 16, 55), ('87', 8, 7, 2, 64, 20, 16, 75):
    # With t1 = 0 every short z has a signature, for any hints. Here z = (t, 0, ..), and coefficient j of row i of Az has the low part 1.
    rho, alpha = shake(name.encode(), 32), (Q - 1) // parts
    pk, a = rho + bytes(320 * k), [column(rho, i) for i in range(k)]
    t, i, j = next((t, i, j) for t in range(1, 1 << 16) for i in range(k) for j in range(256) if t * a[i][j] % Q % alpha == 1)
    z = pack(bits, [(1 << bits - 1) - t] + [1 << bits - 1] * 255) + pack(bits, [1 << bits - 1] * 256) * (l - 1)

    def verify(ok, rows, counts, flip=None):
        w = [[t * x % Q for x in f] for f in a]
        w1 = [[(x + alpha // 2 - 1) // alpha % parts for x in f] for f in w]
        for r in rows:
            w1[r][j] = (w1[r][j] + (1 if 0 < w[r][j] % alpha <= alpha // 2 else -1)) % parts
        c = shake(shake(shake(pk, 64) + bytes(2), 64) + b''.join(pack((parts - 1).bit_length(), f) for f in w1), lam)
        sig = bytearray(c + z + bytes([j] + [0] * (omega - 1) + counts))
        if flip is not None:
            sig[flip] ^= 1
        dsa.append(f'dsa-verify {name} {ok} {pk.hex()} pure - - {sig.hex()}')

    counts = [int(r >= i) for r in range(k)]
    verify(1, [i], counts)
    for flip in 0, lam - 1, 1 - omega - k, -1 - k:  # the ends of the hash and of the padding
        verify(0, [i], counts, flip)
    verify(0, [0, 2], [1, 0] + [1] * (k - 2))  # a count that decreases, so that two rows share an index
    # Private keys with one coefficient of s equal to -eta - 1: the first and the last.
    for n in 0, 256 * (k + l) - 1:
        s = [2 * eta + 1 if i == n else eta for i in range(256 * (k + l))]
        sk = shake(rho, 128) + b''.join(pack((2 * eta).bit_length(), s[i:i + 256]) for i in range(0, len(s), 256)) + pack(13, [4096] * 256) * k
        dsa.append(f'dsa-sign {name} 0 sk {sk.hex()} - pure - - {bytes(32).hex()} -')

sha3 = [f'shake {bits} 616263 ' + hashlib.new(f'shake_{bits}', b'abc').hexdigest(3 * (200 - bits // 4) + 1) for bits in (128, 256)]
for name, lines in ('edge_kem', kem), ('edge_dsa', dsa), ('edge_sha3', sha3):
    open(f'{sys.argv[1]}/{name}.txt', 'w').write('\n'.join(lines) + '\n')
