"""Rounded ML-KEM-768 keys, for proofs/lower-bounds/timelock.md: fewer public bytes a view than the count for whole keys.

The public data hold rho and, for each coefficient of t, its bin among B. Senders fill the bins by a hash of these data
and run the standard's Encaps on the filled key. The release is the seed d, from which a reader forms a decapsulation
key around the filled key and runs the standard's Decaps.

Run: python3 timelock-rounded.py
"""
from hashlib import sha3_256, sha3_512, shake_128, shake_256
from math import ceil, comb, floor, log2

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mlkem

Q, K, DU, DV = 3329, 3, 10, 4

# FIPS 203, with the transform as a matrix.
ODD = [2 * int(f"{i:07b}"[::-1], 2) + 1 for i in range(128)]
FORWARD = np.array([[pow(17, a * j, Q) for j in range(128)] for a in ODD])
BACKWARD = np.array([[pow(17, -a * j, Q) * pow(128, -1, Q) % Q for a in ODD] for j in range(128)])
GAMMA = np.array([pow(17, a, Q) for a in ODD])


def transform(matrix, f):
    return (f.reshape(-1, 128, 2).swapaxes(1, 2) @ matrix.T % Q).swapaxes(1, 2).reshape(f.shape)


def dot(a, b):
    """The sum of the products of two vectors of transformed polynomials."""
    a0, a1, b0, b1 = a[:, 0::2], a[:, 1::2], b[:, 0::2], b[:, 1::2]
    out = np.empty(256, dtype=np.int64)
    out[0::2], out[1::2] = (a0 * b0 + a1 * b1 % Q * GAMMA).sum(0) % Q, (a0 * b1 + a1 * b0).sum(0) % Q
    return out


def bits(data):
    return np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little").astype(np.int64)


def encode(f, d):
    return np.packbits((f.reshape(-1, 1) >> np.arange(d) & 1).astype(np.uint8), bitorder="little").tobytes()


def decode(data, d):
    return (bits(data).reshape(-1, d) << np.arange(d)).sum(1).reshape(-1, 256)


def compress(x, d):
    return ((x << d) + Q // 2) // Q % (1 << d)


def decompress(y, d):
    return (y * Q + (1 << d >> 1)) >> d


def matrix(rho):
    def entry(i, j):
        values = decode(shake_128(rho + bytes([j, i])).digest(1152), 12).ravel()
        return values[values < Q][:256]
    return np.array([[entry(i, j) for j in range(K)] for i in range(K)])


def noise(seed, n):
    b = bits(shake_256(seed + bytes([n])).digest(128)).reshape(256, 2, 2).sum(2)
    return (b[:, 0] - b[:, 1]) % Q


def keygen(d):
    g = sha3_512(d + bytes([K])).digest()
    rho, a = g[:32], matrix(g[:32])
    s, e = (transform(FORWARD, np.array([noise(g[32:], n + i) for i in range(K)])) for n in (0, K))
    return encode(np.array([(dot(a[i], s) + e[i]) % Q for i in range(K)]), 12) + rho, encode(s, 12)


def encrypt(ek, m, coins):
    t, a = decode(ek[:-32], 12), matrix(ek[-32:])
    y = transform(FORWARD, np.array([noise(coins, i) for i in range(K)]))
    u = [transform(BACKWARD, dot(a[:, i], y)) + noise(coins, K + i) for i in range(K)]
    v = transform(BACKWARD, dot(t, y)) + noise(coins, 2 * K) + decompress(bits(m), 1)
    return encode(compress(np.array(u) % Q, DU), DU) + encode(compress(v % Q, DV), DV)


def encaps(ek, m):
    assert (decode(ek[:-32], 12) < Q).all()
    g = sha3_512(m + sha3_256(ek).digest()).digest()
    return g[:32], encrypt(ek, m, g[32:])


def decaps(dk, c):
    s, ek, h, z = dk[:384 * K], dk[384 * K:-64], dk[-64:-32], dk[-32:]
    assert sha3_256(ek).digest() == h
    u, v = decompress(decode(c[:32 * DU * K], DU), DU), decompress(decode(c[32 * DU * K:], DV)[0], DV)
    m = encode(compress((v - transform(BACKWARD, dot(decode(s, 12), transform(FORWARD, u)))) % Q, 1), 1)
    g = sha3_512(m + h).digest()
    return g[:32] if encrypt(ek, m, g[32:]) == c else shake_256(z + c).digest(32)


# Rounded keys.
def published(ek, B):
    """The bins as one number in base B, and rho."""
    n = 0
    for b in (transform(BACKWARD, decode(ek[:-32], 12)) * B // Q).ravel():
        n = n * B + int(b)
    return n.to_bytes(size(B) - 32, "little") + ek[-32:]


def size(B):
    return ((B ** 768 - 1).bit_length() + 7) // 8 + 32


def filled(data, B):
    """The key that senders derive. A uniform t gives a uniform filled t."""
    n, b = int.from_bytes(data[:-32], "little"), []
    for _ in range(768):
        n, r = divmod(n, B)
        b.append(r)
    b = np.array(b[::-1])
    low, high = -(-b * Q // B), -(-(b + 1) * Q // B)
    draw = np.frombuffer(shake_256(b"fill" + data).digest(8 * 768), dtype="<u8")
    t = low + (draw % (high - low).astype(np.uint64)).astype(np.int64)
    return encode(transform(FORWARD, t.reshape(K, 256)), 12) + data[-32:]


def opened(d, ek):
    return keygen(d)[1] + ek + sha3_256(ek).digest() + bytes(32)


# Failure of decapsulation by the method of the Kyber specification: independent terms, a union over 256 bits.
def law(values):
    out = {}
    for x, p in values:
        out[x] = out.get(x, 0) + p
    return out


def join(a, b, op):
    return law((op(x, y), p * r) for x, p in a.items() for y, r in b.items())


def fill_law(B):
    bins = {}
    for x in range(Q):
        bins.setdefault(x * B // Q, []).append(x)
    return law((y - x, 1 / Q / len(b)) for b in bins.values() for x in b for y in b)


def tail(parts, a, n=1 << 15):
    """Pr[sum >= a], by exponential tilting and one Fourier transform."""
    parts = [(np.array(list(l)), np.array(list(l.values())), c) for l, c in parts]
    lo, hi = 0.0, 1.0
    for _ in range(60):
        s = (lo + hi) / 2
        mean = sum(c * (x * p * np.exp(s * x)).sum() / (p * np.exp(s * x)).sum() for x, p, c in parts)
        lo, hi = (s, hi) if mean < a else (lo, s)
    phi, scale = 1, 0
    for x, p, c in parts:
        w = np.zeros(n)
        np.add.at(w, x % n, p * np.exp(s * x))
        phi, scale = phi * (np.fft.rfft(w) / w.sum()) ** c, scale + c * np.log(w.sum())
    k = np.arange(a, a + n // 4)
    return np.exp(scale - s * a) * (np.fft.irfft(phi, n)[k % n] * np.exp(-s * (k - a))).sum()


def failure(B):
    add, mul = (lambda x, y: x + y), (lambda x, y: x * y)
    eta = {i - 2: comb(4, i) / 16 for i in range(5)}
    cut = lambda d: law(((x - decompress(compress(x, d), d) + Q // 2) % Q - Q // 2, 1 / Q) for x in range(Q))
    parts = [(join(join(eta, fill_law(B), add), eta, mul), 768), (join(eta, join(eta, cut(DU), add), mul), 768),
             (join(eta, cut(DV), add), 1)]
    flip = [({-x: p for x, p in l.items()}, c) for l, c in parts]
    return min(0.0, log2(256 * (tail(parts, 832) + tail(flip, 832))))


def seeds(label, n):
    return [shake_256(label + i.to_bytes(4, "little")).digest(32) for i in range(n)]


def fails(B, n):
    count = 0
    for d, m in zip(seeds(b"key", n), seeds(b"message", n)):
        ek = filled(published(keygen(d)[0], B), B)
        key, c = encaps(ek, m)
        count += decaps(opened(d, ek), c) != key
    return count


# The code above agrees with a library on whole keys, and the library's Encaps takes filled keys.
for d in seeds(b"library", 20):
    sk = mlkem.MLKEM768PrivateKey.from_seed_bytes(d + bytes(32))
    ek = keygen(d)[0]
    key, c = encaps(ek, d[::-1])
    assert sk.public_key().public_bytes_raw() == ek and sk.decapsulate(c) == key
    assert sk.decapsulate(c[:-1] + bytes([c[-1] ^ 1])) == decaps(opened(d, ek), c[:-1] + bytes([c[-1] ^ 1])) != key
    for B in (1024, 512):
        ek = filled(published(keygen(d)[0], B), B)
        key, c = mlkem.MLKEM768PublicKey.from_public_bytes(ek).encapsulate()
        assert decaps(opened(d, ek), c) == key != sk.decapsulate(c)
print("20 keys: same keys and secrets as the library; its ciphertexts to filled keys open from the seed")
assert abs(failure(Q) + 164.8) < 0.05  # FIPS 203, Table 1
print(f"control, whole keys: failure 2^{failure(Q):.1f}")
print("bins, bytes a view, log2 of failure, failures in 300 runs, bits of such secret keys, count of the written proof")
for B in (2048, 1024, 512, 256, 128):
    wide = 2 + max(fill_law(B))  # the error of a filled key
    kappa = ceil(768 * log2(5) + 768 * log2(2 * wide + 1) + 256)
    print(f"{B}, {size(B)}, {failure(B):.1f}, {fails(B, 300)}, {kappa}, {floor(0.99 * (9242 - kappa - 129) / 8)}")
    assert floor(0.99 * (9242 - kappa - 129) / 8) < size(B) < 1096
least = min(B for B in range(128, 257) if failure(B) <= log2(0.01))
print(f"fewest bins with failure at most 1%: {least}, {size(least)} bytes")
assert failure(256) < log2(0.01) < failure(128) and 654 < size(least)
