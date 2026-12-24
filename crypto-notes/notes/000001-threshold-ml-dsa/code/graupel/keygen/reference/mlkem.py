"""The encapsulation key of ML-KEM-1024 from the seed d (FIPS 203, Algorithms 5, 7 to 9, 11 to 13 and 16)."""
import hashlib

Q, K, ETA = 3329, 4, 2
REV = [int(format(i, "07b")[::-1], 2) for i in range(128)]


def ntt(f):
    """Algorithm 9."""
    f, i, n = list(f), 1, 128
    while n >= 2:
        for start in range(0, 256, 2 * n):
            z, i = pow(17, REV[i], Q), i + 1
            for j in range(start, start + n):
                t = z * f[j + n] % Q
                f[j], f[j + n] = (f[j] + t) % Q, (f[j] - t) % Q
        n //= 2
    return f


def multiply(f, g):
    """Algorithms 11 and 12."""
    h = []
    for i in range(128):
        a0, a1, b0, b1 = f[2 * i], f[2 * i + 1], g[2 * i], g[2 * i + 1]
        h += [(a0 * b0 + a1 * b1 * pow(17, 2 * REV[i] + 1, Q)) % Q, (a0 * b1 + a1 * b0) % Q]
    return h


def sample_ntt(seed):
    """Algorithm 7. The 1,680 bytes give 1,120 candidates, and the assertion fails if they do not suffice."""
    x, out = hashlib.shake_128(seed).digest(1680), []
    for p in range(0, len(x), 3):
        out += [v for v in (x[p] + 256 * (x[p + 1] % 16), x[p + 1] // 16 + 16 * x[p + 2]) if v < Q]
    assert len(out) >= 256
    return out[:256]


def sample_cbd(sigma, n):
    """Algorithm 8 on PRF(sigma, n)."""
    bits = int.from_bytes(hashlib.shake_256(sigma + bytes([n])).digest(64 * ETA), "little")
    ones = lambda at: bin(bits >> at & (1 << ETA) - 1).count("1")
    return [(ones(2 * ETA * i) - ones(2 * ETA * i + ETA)) % Q for i in range(256)]


def encapsulation_key(d):
    """Algorithms 13 and 16: 1,568 bytes."""
    g = hashlib.sha3_512(d + bytes([K])).digest()
    rho, sigma = g[:32], g[32:]
    s = [ntt(sample_cbd(sigma, i)) for i in range(K)]
    out = b""
    for i in range(K):
        t = ntt(sample_cbd(sigma, K + i))
        for j in range(K):
            t = [(a + b) % Q for a, b in zip(t, multiply(sample_ntt(rho + bytes([j, i])), s[j]))]
        out += sum(v << 12 * n for n, v in enumerate(t)).to_bytes(384, "little")
    return out + rho
