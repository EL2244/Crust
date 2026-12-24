"""ML-KEM-1024 of FIPS 203, for the second programs. Products are convolutions, and the transform is a matrix on even and on odd places."""
import hashlib
import numpy as np

Q, DU, DV = 3329, 11, 5
ROOTS = [pow(17, 2 * int(f"{i:07b}"[::-1], 2) + 1, Q) for i in range(128)]
NTT, INV = (np.array([[pow(g, s * k, Q) for k in range(128)] for g in ROOTS]) for s in (1, -1))
def shake(x, n): return hashlib.shake_256(x).digest(n)
def pack(v, bits): return np.packbits((np.asarray(v).reshape(-1, 1) >> np.arange(bits) & 1).astype(np.uint8), bitorder="little").tobytes()
def unpack(x, bits):
    b = np.unpackbits(np.frombuffer(x, np.uint8), bitorder="little").reshape(-1, bits)
    return (b.astype(np.int64) @ (1 << np.arange(bits))).reshape(-1, 256)
def mul(a, b): full = np.append(np.convolve(a, b), 0); return full[:256] - full[256:]  # in Z[X]/(X^256 + 1)
def ntt(f, m=NTT): return (m @ f.reshape(-1, 128, 2) % Q).reshape(-1, 256)
def intt(f): return ntt(f, INV.T) * 3303 % Q
def dot(a, v): return sum(mul(x, y) for x, y in zip(a, v)) % Q
def noise(seed, first, n):  # SamplePolyCBD with eta = 2 on the outputs of PRF
    return unpack(b"".join(shake(seed + bytes([k]), 128) for k in range(first, first + n)), 1).reshape(n, 256, 4) @ [1, 1, -1, -1]
def matrix(rho):  # SampleNTT on 768 candidates; fewer than 256 pass with a chance far under 2^-256
    entry = lambda i, j: (v := unpack(hashlib.shake_128(rho + bytes([j, i])).digest(1152), 12))[v < Q][:256]
    return np.array([intt(np.array([entry(i, j) for j in range(4)])) for i in range(4)])
def halves(x): g = hashlib.sha3_512(x).digest(); return g[:32], g[32:]
def compress(x, d): return pack(((x % Q << d) + Q // 2) // Q % (1 << d), d)
def decompress(y, d): return unpack(y, d) * Q + (1 << d - 1) >> d
def encrypt(ek, m, r):
    t, A, (y, e1), e2 = intt(unpack(ek[:1536], 12)), matrix(ek[1536:]), noise(r, 0, 8).reshape(2, 4, 256), noise(r, 8, 1)
    return compress(np.array([dot(A[:, i], y) for i in range(4)]) + e1, DU) + compress(dot(t, y) + e2 + decompress(m, 1), DV)
def valid_key(ek):  # the checks of section 7.2, and the test for blank keys: no aligned block of 32 coefficients is zero
    return len(ek) == 1568 and unpack(ek[:1536], 12).max() < Q and all(any(ek[o:o + 48]) for o in range(0, 1536, 48))
def KeyGen_internal(d, z):
    s, e = noise((seeds := halves(d + bytes([4])))[1], 0, 8).reshape(2, 4, 256)
    ek = pack(ntt(np.array([dot(row, s) for row in matrix(seeds[0])]) + e), 12) + seeds[0]
    return ek, pack(ntt(s), 12) + ek + hashlib.sha3_256(ek).digest() + z
def Encaps_internal(ek, m): key, r = halves(m + hashlib.sha3_256(ek).digest()); return key, encrypt(ek, m, r)
def Decaps(dk, c):
    s, ek, h, z = intt(unpack(dk[:1536], 12)), dk[1536:3104], dk[3104:3136], dk[3136:]
    key, r = halves((m := compress(decompress(c[128 * DU:], DV) - dot(s, decompress(c[:128 * DU], DU)), 1)) + h)
    return key if encrypt(ek, m, r) == c else shake(z + c, 32)
