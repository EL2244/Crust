"""Hash unit, field, trees."""

from blake3 import blake3


class Ctr:
    n = 0


def H(key, dom, tw, msg, out=32):
    "one BLAKE3 compression through the keyed+XOF interface: 32 B key, 58-bit tweak, 64 B block"
    assert len(key) == 32 and len(msg) <= 64 and 0 <= tw < 1 << 52 and dom < 64 and out <= 64
    Ctr.n += 1
    return blake3(msg.ljust(64, b"\0"), key=key).digest(length=out, seek=64 * (dom << 52 | tw))


def RO(*parts, out=32):
    "oracle evaluated natively by consensus only, never inside a relation"
    h = blake3(derive_key_context="pq native oracle")
    for p in parts:
        p = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(p).to_bytes(8, "little") + p)
    return h.digest(length=out)


PK, CM, MK, CK, DUM, ERA, LBL, PAD, TILE, BLK, EPO, GLO, DIR, COV, STR, LEAF = range(16)
FB = 192


def gmul(a, b):
    "GF(2^192), modulus x^192+x^7+x^2+x+1"
    r = 0
    while b:
        l = b & -b
        r ^= a * l
        b ^= l
    for _ in range(2):
        hi = r >> FB
        r = (r & ((1 << FB) - 1)) ^ hi ^ hi << 1 ^ hi << 2 ^ hi << 7
    return r


I = lambda b: int.from_bytes(b, "big")
Bt = lambda x, n: x.to_bytes(n, "big")
fits = lambda x, bits: isinstance(x, int) and 0 <= x < 1 << bits
words = lambda xs, k: len(xs) == k and all(type(x) is bytes and len(x) == 32 for x in xs)
import os
from functools import lru_cache

AR = 3  # ternary trees of 256-bit digests
ZERO = bytes(32)


def depth(n):
    d = 0
    while AR**d < n:
        d += 1
    return d


def hn(dom, l, blk):
    "leaf (l = 0) or node hash, one compression of 96 bytes"
    blk = blk.ljust(96, b"\0")
    return H(blk[:32], dom, l, blk[32:])


@lru_cache(None)
def pad(dom, l):
    "absent child: a padding subtree (tile leaves all-ones, else zero)"
    c = Ctr.n
    x = hn(dom, l, pad(dom, l - 1) * 3) if l else hn(dom, 0, b"\xff" * 92 if dom == TILE else b"")
    Ctr.n = c
    return x


class Lv(list):
    pass


def up(dom, nodes, d, lvl0=0):
    L = Lv([list(nodes)])
    L.dom = dom
    for l in range(lvl0 + 1, d + 1):
        c = L[-1]
        L.append(
            [
                hn(dom, l, b"".join((c[AR * j : AR * j + AR] + [pad(dom, l - 1)] * AR)[:AR]))
                for j in range(-(-len(c) // AR))
            ]
        )
    return L


def path(L, i):
    out = []
    for l, c in enumerate(L[:-1]):
        b = i - i % AR
        g = (c[b : b + AR] + [pad(L.dom, l)] * AR)[:AR]
        out.append([g[j] for j in range(AR) if j != i % AR])
        i //= AR
    return out


def climb(dom, node, i, sib, d, dmax):
    "in-circuit path: always dmax compressions; levels above d pass through"
    if d > dmax or len(sib) != d or not 0 <= i < AR**d or not words([node], 1):
        return None
    if not all(words(s, AR - 1) for s in sib):
        return None
    for l in range(1, dmax + 1):
        if l <= d:
            s = list(sib[l - 1])
            s.insert(i % AR, node)
            i //= AR
            node = hn(dom, l, b"".join(s))
        else:
            Ctr.n += 1
    return node


def chain(iv, dom, data):
    for j in range(0, len(data), 64):
        iv = H(iv, dom, j // 64, data[j : j + 64])
    return iv
