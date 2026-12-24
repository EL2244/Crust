#!/usr/bin/env python3
"""A second implementation, for test vectors: the choice of offset and challenge, two streams of cSHAKE256, and the
tables of the Gaussians.

    python3 make.py > pick.txt        (needs numpy)
    python3 make.py streams
    python3 make.py tables

It shares no code with the crate."""
import decimal
import hashlib
import sys

import numpy as np

Q, P, N, K, L = 8380417, 240 * 8380417 * 2**13 + 1, 256, 6, 5
LABEL = b"moulin-core/test/pick/"


def expand_entry(rho, row, column):
    """One entry of A, by coefficient: RejNTTPoly, then the inverse NTT by its definition."""
    stream, values, at = hashlib.shake_128(rho + bytes([column, row])).digest(3 * 400), [], 0
    while len(values) < N:
        x = int.from_bytes(stream[at : at + 3], "little") & 0x7FFFFF
        at += 3
        if x < Q:
            values.append(x)
    # Value i of FIPS 204's NTT is the polynomial at 1753^(2 BitRev8(i) + 1).
    roots = [pow(1753, 2 * int(format(i, "08b")[::-1], 2) + 1, Q) for i in range(N)]
    inverse = [pow(r, -1, Q) for r in roots]
    out, powers = [], [1] * N
    for _ in range(N):
        out.append(sum(v * p for v, p in zip(values, powers)) * pow(N, -1, Q) % Q)
        powers = [p * r % Q for p, r in zip(powers, inverse)]
    return out


def phase(w):
    return (2**15 * w + Q) // (2 * Q) % 2**14


def turned(a, e):
    """The phases of a, turned as by X^e in Z[X]/(X^256 + 1)."""
    both = np.concatenate([a, -a])
    return np.roll(both, e)[:N]


def ball(ctilde):
    stream = hashlib.shake_256(ctilde).digest(1000)
    signs, c, at = int.from_bytes(stream[:8], "little"), [0] * N, 8
    for i in range(N - 49, N):
        while stream[at] > i:
            at += 1
        j, at = stream[at], at + 1
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i - N + 49) & 1)
    return c


def pick(rho, w, mu, margin):
    columns = [[np.array([phase(x) for x in expand_entry(rho, i, j)]) for i in range(K)] for j in range(2)]
    first = np.array([np.concatenate([turned(a, e) for a in columns[0]]) for e in range(512)])
    second = np.array([np.concatenate([turned(a, e) for a in columns[1]]) for e in range(16)])
    scores = []
    for b in second:
        p = (w + b + first) % 2**14
        far = np.abs((p + 512) % 1024 - 512)
        scores += list((np.maximum(0, far - (512 - margin)) ** 2).sum(axis=1))
    order = sorted(range(8192), key=lambda k: (scores[k], k))[:16]
    line = " ".join("%d:%d" % (k, scores[k]) for k in order)
    for rank, k in enumerate(order):
        w1 = ((w + first[k % 512] + second[k // 512] + 512) % 2**14) // 1024
        encoded = bytes(int(w1[2 * i] + 16 * w1[2 * i + 1]) for i in range(K * N // 2))
        ctilde = hashlib.shake_256(mu + encoded).digest(48)
        c = np.array(ball(ctilde))
        cc = [int(np.dot(c, turned(c, -i))) for i in range(N)]
        total = sum(x * x for x in cc[1:128])
        if total <= 1250:
            digest = hashlib.shake_256(encoded).hexdigest(16)
            return "%s pick %d %d sum %d w1 %s ctilde %s" % (line, rank, k, total, digest, ctilde.hex())
    return line + " pick none"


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


def keccak(a):
    """Keccak-f[1600] of FIPS 202, with lane (x, y) at a[x + 5 * y]."""
    for i in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        a = [rot(a[x + 5 * y] ^ d[x], RHO[x + 5 * y]) for x, y in XY]  # theta, rho
        a = [a[(x + 3 * y) % 5 + 5 * x] for x, y in XY]  # pi
        a = [a[x + 5 * y] ^ ~a[(x + 1) % 5 + 5 * y] & a[(x + 2) % 5 + 5 * y] for x, y in XY]  # chi
        a[0] ^= RC[i]  # iota
    return a


def encoded(x):
    bits = 8 * len(x)
    width = max(1, (bits.bit_length() + 7) // 8)
    return bytes([width]) + bits.to_bytes(width, "big") + x


def g(label, parts):
    """The first block of cSHAKE256 with the label as customization, on parts that are each encoded with their length."""
    head = bytes([1, 136]) + encoded(b"") + encoded(label)
    data = head + bytes(-len(head) % 136) + b"".join(map(encoded, parts)) + b"\x04"
    data = bytearray(data + bytes(-len(data) % 136))
    data[-1] |= 0x80
    state = [0] * 25
    for at in range(0, len(data), 136):
        words = [int.from_bytes(data[at + 8 * i : at + 8 * i + 8], "little") for i in range(17)]
        state = keccak([s ^ w for s, w in zip(state, words + [0] * 8)])
    return b"".join(s.to_bytes(8, "little") for s in state[:17])


def first_below(stream, width, bits, modulus):
    words = (int.from_bytes(stream[i : i + width], "little") % 2**bits for i in range(0, 120, width))
    return next(x for x in words if x < modulus)


def table(twice_variance, top):
    """Entry k is m_k + ... + m_top, for m_k = floor(2^128 r_k/Z). At 150 digits each floor is exact."""
    decimal.getcontext().prec = 150
    r = [(-decimal.Decimal(k * k) / twice_variance).exp() for k in range(1, top + 1)]
    exact = [2**128 * x / (1 + 2 * sum(r)) for x in r]
    assert all(abs(x - x.to_integral_value()) > decimal.Decimal(10) ** -30 for x in exact)
    return [sum(int(x) for x in exact[k:]) for k in range(top)]


def main():
    if sys.argv[1:2] == ["tables"]:
        for deviation, top in (("4.2", 48), ("13.2", 155)):
            c = table(2 * decimal.Decimal(deviation) ** 2, top)
            digest = hashlib.sha3_256(b"".join(x.to_bytes(16, "little") for x in c)).hexdigest()
            print(deviation, digest, *c)
        return
    if sys.argv[1:2] == ["streams"]:
        seed, draw = (sys.argv[2:] or ["moulin-core/seed", "moulin-core/draw"])
        for count in (0, 258):
            print(g(seed.encode(), [b"\1" * 64, b"\2" * 64, count.to_bytes(8, "little")])[:4].hex())
        stream = g(draw.encode(), [bytes(64), b"x", bytes(2)])
        print(first_below(stream, 6, 44, P), first_below(stream, 3, 23, Q))
        return
    label = sys.argv[1].encode() if sys.argv[1:] else LABEL
    for i in range(48):
        tagged = lambda name, count: hashlib.shake_256(label + name + bytes([i])).digest(count)
        w = np.frombuffer(tagged(b"w", 2 * K * N), dtype="<u2").astype(np.int64) % 2**14
        margin = 122 if i < 40 else (64, 100, 200, 300)[i % 4]
        print("vector %d margin %d top %s" % (i, margin, pick(tagged(b"rho", 32), w, tagged(b"mu", 64), margin)))


if __name__ == "__main__":
    main()
