"""The judge world: GF(2^16), the recorded oracle E, the squeeze table Q, and circuits with gates."""
import hashlib
from functools import lru_cache

import numpy as np

EXP, LOG = np.zeros(3 << 16, np.uint16), np.zeros(1 << 16, np.int64)
x = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    LOG[x] = i
    x = x << 1 ^ (0x1100B if x >> 15 else 0)
LOG[0] = 131070                      # any sum with log 0 lands on the zeros of EXP
EXP = np.concatenate([EXP, np.zeros(1 << 17, np.uint16)])
_exp, _log = EXP.tolist(), LOG.tolist()


def mul(a, b):
    return _exp[_log[a] + _log[b]]


def inv(a):
    return _exp[65535 - _log[a]] if a else 0


def vmul(a, b):
    return EXP[LOG[a] + LOG[b]]


def matmul(a, b):
    out, la, lb = np.zeros((a.shape[0], b.shape[1]), np.uint16), LOG[a], LOG[b]
    for j in range(a.shape[1]):
        out ^= EXP[la[:, j, None] + lb[j]]
    return out


@lru_cache(None)
def vanishing(size, x):
    """The monic polynomial with roots 0, ..., size - 1 at x. It is additive in x."""
    y = 1
    for j in range(size):
        y = mul(y, x ^ j)
    return y


def lagrange(start, size, points):
    """Row j: the Lagrange polynomial of node start + j, among start, ..., start + size - 1, at the points."""
    slope = 1
    for j in range(1, size):
        slope = mul(slope, j)
    points = np.array(points)
    z = np.array([mul(vanishing(size, int(p) ^ start), inv(slope)) for p in points])
    return EXP[LOG[z] + 65535 - LOG[points ^ (start + np.arange(size))[:, None]]]


def words(data, n):
    return list(np.frombuffer(data, "<u2")[:n].tolist())


def pack(ws):
    return np.array(ws, "<u2").tobytes()


class World:
    """Keyed functions stand for the ideal E, O1 and O2. Every call of E goes on the record."""

    def __init__(self, seed):
        self.key = lambda name: hashlib.blake2b(seed + name, digest_size=32).digest()
        self.record, self.kE = {}, self.key(b"E")

    def E(self, tag, inp):
        point = (tag, tuple(inp))
        if point not in self.record:
            self.record[point] = words(hashlib.blake2b(repr(tag).encode() + pack(inp), key=self.kE, digest_size=16).digest(), 8)
        return self.record[point]

    def O1(self, data):
        return words(hashlib.blake2b(data, key=self.key(b"O1"), digest_size=16).digest(), 8)

    def _O2(self, mu):
        return words(hashlib.blake2b(repr(mu).encode(), key=self.key(b"O2"), digest_size=16).digest(), 8)

    def ver(self, mu, tag):
        return self._O2(mu) == list(tag)


def squeeze(seed, n):
    """The public table Q: squeeze calls are left out of the record."""
    return np.frombuffer(hashlib.shake_128(pack(seed)).digest(2 * n), "<u2")


def real(inp):
    """E*, the code in the hash circuits. The world is sound for any code, so a linear map will do."""
    return [inp[8 + i] ^ inp[16 + i] for i in range(8)]


class Circuit:
    """Builds constraints a * b = c and evaluates them. A form is a dict from variables to coefficients.
    val holds W + Delta, which the constraints read. answer(tag, input) gives a gate's output."""

    def __init__(self, answer):
        self.answer, self.val, self.rows, self.gates = answer, [1], [], []
        self.public, self.children, self.marks = [], [], {}
        self.nil = self.new(0)
        self.zero(self.nil)

    def new(self, v):
        self.val.append(v)
        return {len(self.val) - 1: 1}

    def news(self, vs):
        return [self.new(int(v)) for v in vs]

    def ev(self, f):
        y = 0
        for v, c in f.items():
            y ^= mul(c, self.val[v])
        return y

    def evs(self, fs):
        return [self.ev(f) for f in fs]

    def need(self, a, b, c):
        self.rows.append((a, b, c))

    def zero(self, f):
        self.need(f, ONE, {})

    def equal(self, fs, gs):
        for f, g in zip(fs, gs, strict=True):
            self.zero(add(f, g))

    def mul(self, a, b):
        c = self.new(mul(self.ev(a), self.ev(b)))
        self.need(a, b, c)
        return c

    def dot(self, fs, gs):
        return add(*(self.mul(f, g) for f, g in zip(fs, gs, strict=True)))

    def inv(self, a):
        c = self.new(inv(self.ev(a)))
        self.need(a, c, ONE)
        return c

    def publish(self, fs):
        for f in fs:
            g = self.new(self.ev(f))
            self.zero(add(f, g))
            self.public += g

    def bit(self, v):
        c = self.new(v)
        self.need(c, c, c)
        return c

    def bits(self, f):
        bs = [self.bit(self.ev(f) >> i & 1) for i in range(16)]
        self.zero(add(f, *(scale(b, 1 << i) for i, b in enumerate(bs))))
        return bs

    def swap(self, b, p, q):
        d = [self.mul(b, add(u, v)) for u, v in zip(p, q)]
        return [add(u, e) for u, e in zip(p, d)], [add(v, e) for v, e in zip(q, d)]

    def call(self, tag, inp):
        """A gate. Its inputs are committed words that carry no offset, so an earlier output is copied."""
        ins = []
        for f in inp:
            f = f or self.nil
            v = next(iter(f))
            if len(f) != 1 or f[v] != 1 or v == 0 or v in self.marks:
                g = self.new(self.ev(f))
                self.zero(add(f, g))
                v = next(iter(g))
            ins.append(v)
        out = self.news(self.answer(tag, [self.val[v] for v in ins]))
        outs = [next(iter(f)) for f in out]
        self.marks.update(dict.fromkeys(outs))
        self.gates.append((tag, ins, outs))
        return out

    def chain(self, tag, state, data):
        data = list(data) + [{}] * (-len(data) % 16)
        for i in range(0, len(data), 16):
            state = self.call(tag + (i // 16,), state + data[i:i + 16])
        return state

    def false_rows(self):
        return sum(mul(self.ev(a), self.ev(b)) != self.ev(c) for a, b, c in self.rows)


ONE = {0: 1}


def add(*fs):
    out = {}
    for f in fs:
        for v, c in f.items():
            c ^= out.pop(v, 0)
            if c:
                out[v] = c
    return out


def scale(f, k):
    return {v: mul(c, k) for v, c in f.items()} if k else {}


def const(ws):
    return [{0: w} if w else {} for w in ws]
