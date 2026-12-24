# fips197.py: AES-256 of FIPS 197 on symbolic bytes.
# A byte is any value with add(a, b), times(a, c) for a constant c of GF(2^8), and const(c). The caller supplies the S-box.
def gmul(a, b):
    r = 0
    while b:
        r ^= a * (b & 1)
        a <<= 1
        a ^= 0x11b * (a >> 8)
        b >>= 1
    return r

def ginv(a):
    r = 1
    for _ in range(254):
        r = gmul(r, a)
    return r

def linear_layer(y):   # the S-box's linear map on the inverse (Section 5.1.1), without the constant 0x63
    return sum((((y >> u) ^ (y >> (u + 4) % 8) ^ (y >> (u + 5) % 8) ^ (y >> (u + 6) % 8) ^ (y >> (u + 7) % 8)) & 1) << u for u in range(8))

def sbox(x):
    return linear_layer(ginv(x)) ^ 0x63

def expand_key(A, key):   # Section 5.2, Nk = 8: 240 bytes
    w, rcon = list(key), 1
    for i in range(8, 60):
        t = w[-4:]
        if i % 8 == 0:
            t = [A.sbox(b) for b in t[1:] + t[:1]]
            t[0] = A.add(t[0], A.const(rcon))
            rcon = gmul(rcon, 2)
        elif i % 8 == 4:
            t = [A.sbox(b) for b in t]
        w += [A.add(t[j], w[4 * (i - 8) + j]) for j in range(4)]
    return w

def encrypt(A, w, block, skip=None):   # Section 5.1; byte 4c + r is row r of column c. skip: an output byte that is not wanted
    s = [A.add(A.const(b), k) for b, k in zip(block, w)]
    for rnd in range(1, 15):
        source = lambda i: (i + 4 * (i % 4)) % 16   # ShiftRows
        s = [None if rnd == 14 and i == skip else A.sbox(s[source(i)]) for i in range(16)]
        if rnd < 14:
            mix = lambda i: A.add(A.add(A.times(s[i], 2), A.times(s[i & 12 | (i + 1) % 4], 3)), A.add(s[i & 12 | (i + 2) % 4], s[i & 12 | (i + 3) % 4]))
            s = [mix(i) for i in range(16)]
        s = [A.const(0) if b is None else A.add(b, k) for b, k in zip(s, w[16 * rnd:])]
    return s

def counter_block(j):   # the design's j-th plaintext block
    return [j & 1, 0, 0, 0, j >> 1 & 1, 0, 0, 0, j >> 2] + [0] * 7

class Numbers:
    add = staticmethod(lambda a, b: a ^ b)
    times = staticmethod(gmul)
    const = staticmethod(lambda c: c)
    table = [sbox(x) for x in range(256)]
    sbox = staticmethod(lambda x: Numbers.table[x])

def self_test():   # Appendix C.3 of FIPS 197
    out = encrypt(Numbers, expand_key(Numbers, range(32)), bytes.fromhex('00112233445566778899aabbccddeeff'))
    return bytes(out).hex() == '8ea2b7ca516745bfeafc49904b496089'
