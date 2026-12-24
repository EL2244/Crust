#!/usr/bin/env python3
"""A second implementation, for test vectors: lines, public signs, factors, the Paley product and whole blocks.

    python3 make.py > lines.txt        (needs numpy)

It shares no code with the crate. Long values stand by the first 32 bytes of SHAKE256 on 64-bit words, low byte first."""
import hashlib

import numpy as np

P = 240 * 8380417 * 2**13 + 1
# prime, levels, directions, mixed direction, its counts by kind, own weights, attempts, runs (weight, length) by kind
PROFILES = {
    18: (193, 97, 18, 11, (12773, 23385, 1009), (40, 22), 238, (
        ((8, 80), (12, 2), (11, 8), (12, 1), (7, 2)),
        ((8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)),
        ((8, 60), (7, 2), (4, 3), (10, 26), (4, 2)))),
    35: (139, 93, 35, 21, (1604, 0, 17322), (40, 21), 240, (
        ((7, 6), (8, 68), (9, 12), (11, 3)),
        ((11, 1), (10, 8), (8, 76), (7, 4)),
        ((11, 1), (10, 8), (8, 76), (7, 4)))),
}
LINES = {
    18: ((0, 0), (5, 1000), (10, 37248), (11, 12772), (11, 12773), (11, 36157), (11, 36158), (11, 37166), (11, 37167),
         (11, 37248), (12, 0), (17, 37248)),
    35: ((0, 0), (5, 1000), (20, 19320), (21, 1603), (21, 1604), (21, 18925), (21, 18926), (21, 19320), (22, 0),
         (34, 19320)),
}
SEED = bytes(range(32))
SESSION = b"\x11" * 64
# The coin of a batch is the 64-byte pieces of its dealers, in the order of their numbers: here three of them.
# The same bytes stand for three dither seeds in the vector of a piece.
PIECES = bytes([0x31] * 64 + [0x32] * 64 + [0x33] * 64)


def digest(values):
    return hashlib.shake_256(np.asarray(values, dtype="<i8").tobytes()).hexdigest(32)


def keccak_tables():
    """The turns, the order of lanes and the round constants of FIPS 202."""
    turns, source, x, y = np.zeros(25, dtype=np.uint64), np.zeros(25, dtype=int), 1, 0
    for t in range(24):
        turns[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    for x in range(5):
        for y in range(5):
            source[x + 5 * y] = (x + 3 * y) % 5 + 5 * x
    constants, register = [], 1
    for _ in range(24):
        word = 0
        for j in range(7):
            word |= (register & 1) << (2**j - 1)
            register = (register << 1 ^ (register >> 7) * 0x71) & 255
        constants.append(np.uint64(word))
    return turns[:, None], source, constants


TURNS, SOURCE, CONSTANTS = keccak_tables()
ONE, BACK = np.uint64(1), (np.uint64(64) - TURNS) % np.uint64(64)


def permute(a):
    """Keccak-f[1600] on many states at once: a[lane, state]."""
    for constant in CONSTANTS:
        rows = a.reshape(5, 5, -1)
        c = np.bitwise_xor.reduce(rows, axis=0)
        right = c[[1, 2, 3, 4, 0]]
        a = (rows ^ c[[4, 0, 1, 2, 3]] ^ (right << ONE | right >> np.uint64(63))).reshape(25, -1)
        b = (a << TURNS | a >> BACK)[SOURCE].reshape(5, 5, -1)
        a = (b ^ ~b[:, [1, 2, 3, 4, 0]] & b[:, [2, 3, 4, 0, 1]]).reshape(25, -1)
        a[0] ^= constant
    return a


def sponge(inputs, suffix, count):
    """count bytes of the sponge of rate 136 on each input. All inputs must fill the same number of blocks."""
    blocks = len(inputs[0]) // 136 + 1
    padded = np.zeros((len(inputs), 136 * blocks), dtype=np.uint8)
    for i, x in enumerate(inputs):
        assert len(x) // 136 + 1 == blocks
        padded[i, : len(x)] = np.frombuffer(x, dtype=np.uint8)
        padded[i, len(x)] ^= suffix
        padded[i, -1] ^= 0x80
    words, state, out = padded.view("<u8"), np.zeros((25, len(inputs)), dtype=np.uint64), []
    for j in range(blocks):
        state[:17] ^= words[:, 17 * j : 17 * j + 17].T
        state = permute(state)
    for _ in range(-(-count // 136)):
        out.append(state[:17].T.copy())
        state = permute(state)
    return np.concatenate(out, axis=1).astype("<u8").view(np.uint8)[:, :count]


def encoded(x):
    bits = 8 * len(x)
    width = max(1, (bits.bit_length() + 7) // 8)
    return bytes([width]) + bits.to_bytes(width, "big") + x


def cshake(label, lists, count):
    head = (b"\x01\x88" + encoded(b"") + encoded(label)).ljust(136, b"\x00")
    return sponge([head + b"".join(map(encoded, parts)) for parts in lists], 0x04, count)


class Space:
    def __init__(self, name):
        self.q, self.levels, self.directions, self.mixed, self.counts, self.own, self.attempts, runs = PROFILES[name]
        self.weights = np.array([[1] * 4 + [w for w, n in kind for _ in range(n)] for kind in runs])
        plane = self.q**2
        kinds = np.zeros((self.directions, plane), dtype=int)
        kinds[self.mixed] = np.searchsorted(np.cumsum(self.counts), np.arange(plane), side="right")
        kinds[self.mixed + 1 :] = 2
        self.kinds, self.kept = kinds, kinds < 3
        self.places = np.cumsum(self.kept.ravel()).reshape(kinds.shape) - 1
        self.h, self.points = int(self.kept.sum()), self.levels * plane
        self.count = self.points + 2 * self.h + 2816 * self.attempts
        # Euler's criterion, by repeated squaring.
        prime = self.h - 1
        base, power, e = np.arange(prime, dtype=np.int64), np.ones(prime, dtype=np.int64), (prime - 1) // 2
        while e:
            power, base, e = power * base % prime if e & 1 else power, base * base % prime, e >> 1
        self.chi = np.where(power == prime - 1, -1, power)

    def public(self, session, coin):
        """The bytes of each direction."""
        size = self.levels * self.q * -(-self.q // 8)
        lists = [[session, coin, a.to_bytes(2, "little")] for a in range(self.directions)]
        return cshake(b"moulin-lines/signs", lists, size)

    def unpack(self, public):
        """From bytes to a function that gives the signs [k, b, c] of a direction."""
        shape = (self.levels, self.q, -1)
        bits = lambda a: np.unpackbits(public[a].reshape(shape), axis=2, bitorder="little")[:, :, : self.q]
        return lambda a: 1 - 2 * bits(a).astype(np.int64)

    def factors(self, secret, public):
        """Four times the short factor, and the long factor."""
        q, short, long = self.q, [], []
        grid = secret[: self.points].reshape(self.levels, q, q)
        k, b, c = np.ogrid[: self.levels, :q, :q]
        for a in range(self.directions):
            terms = (public(a) * grid[k, (b + a * k) % q, (c + a * a * k) % q]).reshape(self.levels, -1)
            terms = terms[:, self.kept[a]] * self.weights[self.kinds[a][self.kept[a]]].T
            short.append(terms[:4].sum(axis=0))
            long.append(terms[4:].sum(axis=0))
        first, second = secret[self.points : self.points + self.h], secret[self.points + self.h :][: self.h]
        return np.concatenate(short) + self.own[0] * first, np.concatenate(long) + self.own[1] * second

    def row(self, i):
        if i == 0:
            return np.ones(self.h, dtype=np.int64)
        row = np.concatenate(([-1], self.chi[(np.arange(1, self.h) - i) % (self.h - 1)]))
        row[i] = 1
        return row

    def column(self, j):
        column = -self.row(j)
        column[j] = 1
        return column

    def mix(self, x):
        """U x for small integers, by a transform in floating point whose error is tested."""
        prime, size = self.h - 1, 1 << 21
        twice = np.concatenate((self.chi, self.chi)).astype(float)
        # Entry prime + i of the convolution is the sum over j of chi(i - j) x_j, and chi(-1) = -1.
        wide = np.fft.irfft(np.fft.rfft(twice, size) * np.fft.rfft(x[1:].astype(float), size), size)
        sums = -wide[prime : 2 * prime]
        assert np.abs(sums - np.rint(sums)).max() < 0.01
        out = np.concatenate(([x.sum()], x[1:] - x[0] + np.rint(sums).astype(np.int64)))
        for i in (1, 2, 54321, self.h - 1):
            assert out[i] == self.row(i) @ x
        return out

    def nonces(self, secret, public):
        short, long = self.factors(secret, public)
        assert not (short * long % 4).any()
        outer = secret[self.points + 2 * self.h :]
        return short, long, outer * self.mix(short * long // 4)[: len(outer)]


def ruled(s):
    """Signs that follow rules, so that no hash is needed."""
    point, line, place = np.arange(s.points), np.arange(s.h), np.arange(2816 * s.attempts)
    parts = (point % 3 == 0, line % 2 == 1, line % 5 == 0, place % 7 == 3)
    k, b, c = np.ogrid[: s.levels, : s.q, : s.q]
    public = lambda a: np.where((a + k + 2 * b + 3 * c) % 7 < 3, -1, 1)
    return np.where(np.concatenate(parts), -1, 1), public


def main():
    assert sponge([b"abc" * 50], 0x1F, 300)[0].tobytes() == hashlib.shake_256(b"abc" * 50).digest(300)
    print("# Made by make.py, a second implementation. The first number of a name is the count of directions.")
    print("piece =", cshake(b"moulin-lines/piece", [[SESSION, PIECES]], 64)[0].tobytes().hex())
    print("binding hash =", cshake(b"moulin-lines/bind", [[SESSION, b"\x03\x00", PIECES[:64]]], 192)[0].tobytes().hex())
    for name in PROFILES:
        s = Space(name)
        out = lambda what, value: print(f"{name} {what} = {value}")
        out("sizes", f"points {s.points} lines {s.h} signs {s.count}")
        out("kinds", " ".join(str(int((s.kinds == t).sum())) for t in range(4)))
        out("variance", s.h * (s.own[0] ** 2 + 4) * (s.own[1] ** 2 + int((s.weights[0, 4:] ** 2).sum())) // 16)
        short, long, x = s.nonces(*ruled(s))
        for a, i in LINES[name]:
            if s.kept[a, i]:
                l = s.places[a, i]
                factor = int(short[l]) * pow(4, -1, P) % P
                out(f"line {a} {i}", f"kind {s.kinds[a, i]} place {l} factors {short[l]} {factor} {long[l]}")
            else:
                out(f"line {a} {i}", "dropped")
        last = s.h - 1
        for i, j in ((0, 0), (0, 5), (5, 0), (1, 2), (2, 1), (1, 3), (7, last), (last, 7), (2816 * s.attempts - 1, 12345), (32768, 32769)):
            out(f"entry {i} {j}", s.row(i)[j])
        v = np.arange(s.h, dtype=np.int64) ** 2 + 1
        for i in sorted({0, 1, 2, 32768, 32769, 65537, 2816 * s.attempts - 1, last - 1, last}):
            out(f"product {i}", f"{int(s.row(i) @ v) % P} {int(s.column(i) @ v) % P}")
        out("ruled short", digest(short))
        out("ruled long", digest(long))
        out("ruled nonces", digest(x))
        out("public signs", hashlib.shake_256(s.public(SESSION, PIECES).tobytes()).hexdigest(32))
        bits = np.unpackbits(cshake(b"moulin-lines/test/secret", [[SEED]], -(-s.count // 8))[0], bitorder="little")
        short, long, x = s.nonces(1 - 2 * bits[: s.count].astype(np.int64), s.unpack(s.public(b"", SEED)))
        out("drawn short", digest(short))
        out("drawn long", digest(long))
        out("drawn nonces", digest(x))
        out("drawn start", " ".join(map(str, x[:4])))


main()
