# Plain Groestl-256 and the first word of P(0).
def gm(a, b):
    r = 0
    for i in range(8):
        if b >> i & 1:
            r ^= a
        a = (a << 1) ^ (0x11B if a & 128 else 0)
    return r


inv = [0] + [next(b for b in range(1, 256) if gm(a, b) == 1) for a in range(1, 256)]
S = [
    x ^ ((x << 1 | x >> 7) & 255) ^ ((x << 2 | x >> 6) & 255) ^ ((x << 3 | x >> 5) & 255) ^ ((x << 4 | x >> 4) & 255) ^ 0x63
    for x in inv
]
C = [2, 2, 3, 4, 5, 3, 5, 7]


def perm(s, q):
    s = list(s)
    for r in range(10):
        for c in range(8):
            if q:
                for i in range(8):
                    s[8 * c + i] ^= 255
                s[8 * c + 7] ^= c * 16 ^ r
            else:
                s[8 * c] ^= c * 16 ^ r
        sh = [1, 3, 5, 7, 0, 2, 4, 6] if q else range(8)
        t = [S[s[8 * ((c + sh[i]) % 8) + i]] for c in range(8) for i in range(8)]
        s = [0] * 64
        for c in range(8):
            for i in range(8):
                for k in range(8):
                    s[8 * c + i] ^= gm(C[k], t[8 * c + (i + k) % 8])
    return s


x = lambda *a: [__import__('functools').reduce(lambda u, v: u ^ v, z) for z in zip(*a)]
h = [0] * 62 + [1, 0]
m = [128] + [0] * 62 + [1]
h = x(perm(x(h, m), 0), perm(m, 1), h)
print("groestl256('')", bytes(x(perm(h, 0), h)[32:]).hex(), "P(0)", bytes(perm([0] * 64, 0)[:8][::-1]).hex())
