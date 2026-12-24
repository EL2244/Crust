"""The set-up of the engine on seeds (Algorithm 6 of specs/seed-engine.md) on ideal ML-KEM, hashes and streams, and what lasting seeds open in its record.

A key has a set U of holders that lack it. Seeds have sets of f, and the key of a cover has all holders outside its crew.
"""
from functools import reduce

import numpy as np

from _mldsa65 import shake256

H = lambda *parts: shake256(repr(parts).encode(), 32)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
add = lambda vectors: reduce(np.bitwise_xor, vectors)
draw = lambda key, label, n, m: np.random.default_rng(list(H(key, label))).integers(0, m, n)
bits = lambda key, label, n: draw(key, label, n, 2).astype(np.uint8)
pair = lambda keys, a, b: keys[min(a, b), max(a, b)]
MUL = np.zeros((16, 16), np.uint8)  # GF(16) modulo z^4 + z + 1, where holder j has the point j + 1
for a, b in np.ndindex(16, 16):
    r = add([(a << i) * (b >> i & 1) for i in range(4)])
    for i in (6, 5, 4):
        r ^= (0b10011 << i - 4) * (r >> i & 1)
    MUL[a, b] = r
over = lambda a, b: int(np.flatnonzero(MUL[b] == a)[0])
product = lambda values: reduce(lambda a, b: int(MUL[a, b]), values, 1)
phi = lambda U, j: product(1 ^ over(j + 1, u + 1) for u in U)
weight = lambda panel, j: product(over(l + 1, (l + 1) ^ (j + 1)) for l in panel if l != j)


def makers(n, U):
    held = [j for j in range(n) if j not in U]
    return held[sum(U) % len(held)], held[(sum(U) + 1) % len(held)], held


def set_up(n, sets, rng):
    """The lasting seeds, the keys of all holders, and the messages."""
    d = [rng.bytes(64) for _ in range(n)]
    e = {(a, b): rng.bytes(32) for a in range(n) for b in range(n) if a != b}
    sent = {(a, b): xor(e[a, b], H("kem", d[b], a)) for a, b in e}
    pairs, seeds = {(a, b): H("pair", e[a, b], e[b, a]) for a, b in e if a < b}, {}
    for U in sets:
        maker, after, held = makers(n, U)
        seeds[U] = H("key", pair(pairs, maker, after), U)
        sent |= {(U, v): xor(seeds[U], H("send", pair(pairs, maker, v), U)) for v in held if v not in (maker, after)}
    return d, pairs, seeds, sent


def rebuild(n, sets, read, sent):
    """The keys that the lasting seeds in 'read' open in the messages of the set-up."""
    e = {(a, b): xor(sent[a, b], H("kem", read[b], a)) for a in read for b in read if a != b}
    pairs, seeds = {(a, b): H("pair", e[a, b], e[b, a]) for a, b in e if a < b}, {}
    for U in sets:
        maker, after, held = makers(n, U)
        for v in set(held) & set(read) - {maker} if maker in read else ():
            seeds[U] = H("key", pair(pairs, maker, v), U) if v == after else xor(sent[U, v], H("send", pair(pairs, maker, v), U))
    return pairs, seeds
