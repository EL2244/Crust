"""ML-KEM-768 and ML-KEM-1024 (FIPS 203) in plain Python: a slow reference for tests, not constant time."""
import hashlib

LEVEL = 87
SET = {65: 768, 87: 1024, 44: 768}[LEVEL]
Q, N, ETA = 3329, 256, 2  # eta1 = eta2 = 2 for both parameter sets
K, DU, DV = {768: (3, 10, 4), 1024: (4, 11, 5)}[SET]
EK, CT = 384 * K + 32, 32 * (DU * K + DV)

def H(b): return hashlib.sha3_256(b).digest()
def J(b): return hashlib.shake_256(b).digest(32)
def G(b): g = hashlib.sha3_512(b).digest(); return g[:32], g[32:]
def PRF(s, n): return hashlib.shake_256(s + bytes([n])).digest(64 * ETA)
def bitrev7(i): return int(format(i, "07b")[::-1], 2)

ZETA = [pow(17, bitrev7(i), Q) for i in range(128)]
GAMMA = [pow(17, 2 * bitrev7(i) + 1, Q) for i in range(128)]

def compress(d, f): return [((x << (d + 1)) + Q) // (2 * Q) % (1 << d) for x in f]  # equation 4.7
def decompress(d, f): return [(Q * y * 2 + (1 << d)) >> (d + 1) for y in f]  # equation 4.8
def add(f, g): return [(a + b) % Q for a, b in zip(f, g)]
def sub(f, g): return [(a - b) % Q for a, b in zip(f, g)]

def alg5_byte_encode(d, f):
    return sum(x << (d * i) for i, x in enumerate(f)).to_bytes(32 * d, "little")

def alg6_byte_decode(d, b):
    v, m = int.from_bytes(b, "little"), (Q if d == 12 else 1 << d)
    return [((v >> (d * i)) & ((1 << d) - 1)) % m for i in range(N)]

def alg7_sample_ntt(seed):
    """Reads at most 840 bytes; places left unfilled stay 0."""
    b, a, j = hashlib.shake_128(seed).digest(840), [0] * N, 0
    for i in range(0, 840, 3):
        for x in (b[i] + 256 * (b[i + 1] % 16), b[i + 1] // 16 + 16 * b[i + 2]):
            if x < Q and j < N:
                a[j], j = x, j + 1
    return a

def alg8_sample_cbd(b):
    v = int.from_bytes(b, "little")
    ones = lambda k: bin((v >> k) & ((1 << ETA) - 1)).count("1")
    return [(ones(2 * ETA * i) - ones(2 * ETA * i + ETA)) % Q for i in range(N)]

def alg9_ntt(f):
    f, i, ln = list(f), 1, 128
    while ln >= 2:
        for start in range(0, N, 2 * ln):
            z, i = ZETA[i], i + 1
            for j in range(start, start + ln):
                t = z * f[j + ln] % Q
                f[j], f[j + ln] = (f[j] + t) % Q, (f[j] - t) % Q
        ln //= 2
    return f

def alg10_ntt_inv(f):
    f, i, ln = list(f), 127, 2
    while ln <= 128:
        for start in range(0, N, 2 * ln):
            z, i = ZETA[i], i - 1
            for j in range(start, start + ln):
                t = f[j]
                f[j], f[j + ln] = (t + f[j + ln]) % Q, z * (f[j + ln] - t) % Q
        ln *= 2
    return [x * 3303 % Q for x in f]

def alg11_multiply_ntts(f, g):
    h = []
    for i in range(128):  # the body is Algorithm 12, BaseCaseMultiply
        a0, a1, b0, b1 = f[2 * i], f[2 * i + 1], g[2 * i], g[2 * i + 1]
        h += [(a0 * b0 + a1 * b1 * GAMMA[i]) % Q, (a0 * b1 + a1 * b0) % Q]
    return h

def dot(u, v):
    acc = [0] * N
    for f, g in zip(u, v):
        acc = add(acc, alg11_multiply_ntts(f, g))
    return acc

def matrix(rho): return [[alg7_sample_ntt(rho + bytes([j, i])) for j in range(K)] for i in range(K)]
def noise(seed, first, count): return [alg8_sample_cbd(PRF(seed, first + i)) for i in range(count)]
def split(b, size): return [b[i:i + size] for i in range(0, len(b), size)]
def decode_vec(b): return [alg6_byte_decode(12, p) for p in split(b, 384)]
def encode_vec(v): return b"".join(alg5_byte_encode(12, f) for f in v)

def alg13_pke_keygen(d):
    rho, sigma = G(d + bytes([K]))
    a, s, e = matrix(rho), [alg9_ntt(f) for f in noise(sigma, 0, K)], noise(sigma, K, K)
    t = [add(dot(a[i], s), alg9_ntt(e[i])) for i in range(K)]
    return encode_vec(t) + rho, encode_vec(s)

def alg14_pke_encrypt(ek, m, r):
    t, a = decode_vec(ek[:384 * K]), matrix(ek[384 * K:])
    y, e1, e2 = [alg9_ntt(f) for f in noise(r, 0, K)], noise(r, K, K), noise(r, 2 * K, 1)[0]
    u = [add(alg10_ntt_inv(dot([a[j][i] for j in range(K)], y)), e1[i]) for i in range(K)]
    v = add(add(alg10_ntt_inv(dot(t, y)), e2), decompress(1, alg6_byte_decode(1, m)))
    return b"".join(alg5_byte_encode(DU, compress(DU, f)) for f in u) + alg5_byte_encode(DV, compress(DV, v))

def alg15_pke_decrypt(dk, c):
    u = [decompress(DU, alg6_byte_decode(DU, p)) for p in split(c[:32 * DU * K], 32 * DU)]
    v = decompress(DV, alg6_byte_decode(DV, c[32 * DU * K:]))
    w = sub(v, alg10_ntt_inv(dot(decode_vec(dk), [alg9_ntt(f) for f in u])))
    return alg5_byte_encode(1, compress(1, w))

def keygen(d, z):  # Algorithm 16
    ek, dk = alg13_pke_keygen(d)
    return ek, dk + ek + H(ek) + z

def encaps(ek, m):  # Algorithm 17; the caller runs check_ek first
    key, r = G(m + H(ek))
    return key, alg14_pke_encrypt(ek, m, r)

def decaps(dk, c):  # Algorithm 18; the input checks of section 7.3 are left to the caller
    dk_pke, ek, h, z = dk[:384 * K], dk[384 * K:768 * K + 32], dk[768 * K + 32:768 * K + 64], dk[768 * K + 64:]
    m = alg15_pke_decrypt(dk_pke, c)
    key, r = G(m + h)
    return key if alg14_pke_encrypt(ek, m, r) == c else J(z + c)

def check_ek(ek):  # section 7.2: the length check, then the modulus check
    return len(ek) == 384 * K + 32 and encode_vec(decode_vec(ek[:384 * K])) == ek[:384 * K]
