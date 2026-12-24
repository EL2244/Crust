"""Canonical encodings: mixed-radix packing, and a range ANS code for proofs."""
from bisect import bisect_right
from itertools import accumulate
from math import ceil, log2, prod

import numpy as np
from flint import arb, ctx

from core import ints
from kernel import ball, nearest
from sets import Q

CELLS, MARGIN, LOW = 16, 24, 1 << 24


def packed_length(radices):
    return ((prod(radices) - 1).bit_length() + 7) // 8


def pack(digits, radices):
    x = 0
    for c, r in zip(digits, radices, strict=True):
        x = x * r + int(c)
    return x.to_bytes(packed_length(radices), 'little')


def unpack(data, radices):
    """The digits, or None if the string is not canonical, and the rest of the string."""
    n = packed_length(radices)
    x, out = int.from_bytes(data[:n], 'little'), []
    for r in radices[::-1]:
        x, c = divmod(x, r)
        out.append(c)
    return (None if x or len(data) < n else out[::-1]), data[n:]


class Table:
    """Frequencies out of 2^16 for the symbols -reach, ..., reach, from weights given as balls."""

    def __init__(self, weight, reach):
        w = [weight(j) for j in range(-reach, reach + 1)]
        total = sum(w)
        self.freq = [max(1, nearest(x * 65536 / total)) for x in w]
        self.freq[self.freq.index(max(self.freq))] += 65536 - sum(self.freq)
        self.reach, self.start = reach, [0, *accumulate(self.freq)]
        self.bits = -sum(float(x / total) * log2(f / 65536) for x, f in zip(w, self.freq))


class Coder:
    """The low byte of each entry of z_1 is sent as it is. A hint is coded given which of 16 cells holds the
    fractional part of m h-bar."""

    def __init__(self, p):
        self.p = p
        with ctx.workprec(128):
            cdf = lambda x, s: (x / s / arb(2).sqrt()).erf()
            cell = lambda lo, hi, s: cdf(ball(hi), s) - cdf(ball(lo), s)
            sz = ball(p.sz2).sqrt()
            self.z0 = Table(lambda j: (-j * j / ball(2 * p.s02)).exp(), 24)
            self.z1 = Table(lambda j: cell(256 * j - .5, 256 * j + 255.5, sz), int(6 * float(sz) / 256))
            self.hint = {}
            for name, t in p.types.items():
                s = t.m * ball(t.sy2 / Q ** 2 + p.d * p.s02 / (12 * t.D ** 2)).sqrt()
                mids = [(c + .5) / CELLS - .5 for c in range(CELLS)]
                self.hint[name] = [Table(lambda j: cell(j - .5 + f, j + .5 + f, s), min(6, t.m // 2)) for f in mids]

    def length(self, types):
        """The fixed length of a proof: the mean length for an ideal response, and a margin."""
        p = self.p
        bits = p.d * (self.z0.bits + p.n * self.z1.bits + sum(np.mean([t.bits for t in self.hint[y]]) for y in types))
        return p.n * p.d + ceil(bits / 8) + MARGIN

    def hint_tables(self, st, z0, z1):
        D = self.p.columns(st.types)[0]
        rem = self.p.estimate(st, z0, z1)[2]  # the rounding error of m h-bar, times q D
        cells = np.clip(CELLS * (2 * rem + Q * D) // (2 * Q * D), 0, CELLS - 1).tolist()
        return [self.hint[y][c] for y, row in zip(st.types, cells) for c in row]

    def put(self, st, proof):
        """The shortest form of the code, or None if a symbol is outside its table."""
        z0, z1, hint = proof
        tables = [self.z0] * z0.size + [self.z1] * z1.size + self.hint_tables(st, z0, z1)
        symbols = np.concatenate([z0, z1.ravel() >> 8, hint.ravel()]).tolist()
        x, out = LOW, bytearray()
        for t, y in zip(tables[::-1], symbols[::-1]):
            if abs(y) > t.reach:
                return None
            f = t.freq[y + t.reach]
            while x >= f << 16:
                out.append(x & 255)
                x >>= 8
            x = (x // f << 16) + x % f + t.start[y + t.reach]
        return (z1.ravel() & 255).astype(np.uint8).tobytes() + x.to_bytes(4, 'big') + bytes(out[::-1])

    def get(self, st, data):
        """The proof, or None unless data is a code followed by zeros."""
        d, nd = self.p.d, self.p.n * self.p.d
        x, at = int.from_bytes(data[nd:nd + 4], 'big'), nd + 4

        def read(tables):
            nonlocal x, at
            out = []
            for t in tables:
                slot = x & 65535
                j = bisect_right(t.start, slot) - 1
                out.append(j - t.reach)
                x = t.freq[j] * (x >> 16) + slot - t.start[j]
                while x < LOW:
                    x = x << 8 | data[at]
                    at += 1
            return ints(out)

        if len(data) < at or x < LOW:
            return None
        try:
            z0 = read([self.z0] * d)
            z1 = ((read([self.z1] * nd) << 8) + np.frombuffer(data[:nd], np.uint8)).reshape(-1, d)
            hint = read(self.hint_tables(st, z0, z1)).reshape(-1, d)
        except IndexError:
            return None
        return (z0, z1, hint) if x == LOW and not any(data[at:]) else None
