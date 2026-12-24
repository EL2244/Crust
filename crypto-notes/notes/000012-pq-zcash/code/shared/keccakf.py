"""Keccak-f[1600], FIPS 202 sections 3.2 to 3.4. Lane (x, y) is a[x + 5*y]."""
MASK = (1 << 64) - 1


def rot(v, n):
    n %= 64
    return (v << n | v >> (64 - n)) & MASK


def rc(t):  # Algorithm 5, with R[i] as bit i
    r = 1
    for _ in range(t % 255):
        r <<= 1
        if r >> 8:
            r ^= 0x171
    return r & 1


def offsets():  # Algorithm 2
    off, x, y = [0] * 25, 1, 0
    for t in range(24):
        off[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return off


RHO = offsets()
RC = [sum(rc(j + 7 * i) << (2**j - 1) for j in range(7)) for i in range(24)]  # Algorithm 6
XY = [(x, y) for y in range(5) for x in range(5)]


def keccak_rounds(a, first, n):
    """The state after rounds first, ..., first + n - 1."""
    for i in range(first, first + n):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        a = [rot(a[x + 5 * y] ^ d[x], RHO[x + 5 * y]) for x, y in XY]  # theta, rho
        a = [a[(x + 3 * y) % 5 + 5 * x] for x, y in XY]  # pi
        a = [a[x + 5 * y] ^ ~a[(x + 1) % 5 + 5 * y] & a[(x + 2) % 5 + 5 * y] for x, y in XY]  # chi
        a[0] ^= RC[i]  # iota
    return a


def keccak_f1600(a):
    return keccak_rounds(a, 0, 24)
