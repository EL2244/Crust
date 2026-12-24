"""Tiles, range serving, certificates."""

from prim import *
from bisect import bisect_left, bisect_right
from collections import namedtuple
import os

# bits of a tile key, and gaps per tile leaf (a leaf has g_+1 keys and shares one with the next)
KB, g_ = 184, 3
MAX = (1 << KB) - 1


class Rec(namedtuple("Rec", "P v a b d bits root n")):
    def fits(s):
        "every field within its width, so that enc is injective"
        fields = zip((s.v, s.a, s.b, s.d, s.bits, s.n), (26, 21, 21, 6, 6, 48))
        return words([s.root], 1) and all(fits(x, k) for x, k in fields)

    def meta(s):
        return Bt(((((s.v << 21 | s.a) << 21 | s.b) << 6 | s.d) << 6 | s.bits) << 48 | s.n, 16)

    def enc(s):
        return s.root + s.meta()


NULL = Rec(bytes(32), 0, 2**21 - 1, 0, 0, 0, ZERO, 0)  # start 2^21-1: can never be used


def tkey(label, bits, ident):
    "first KB bits of label || id (zero-filled if shorter)"
    return (label << 256 | I(ident.ljust(32, b"\0"))) >> (bits + 256 - KB)


def salt(v, a, b, closing):
    return RO("tile", v, a, b, closing)


def leafblk(arr, j):
    return b"".join(Bt(x, KB // 8) for x in arr[g_ * j : g_ * j + g_ + 1])


class Tile:
    def __init__(s, v, a, b, bits, closing, items, tamper=None):
        "items: (label_v, id) of every entry filed in [a,b)"
        P = salt(v, a, b, closing)
        s.items = sorted(items, key=lambda x: tkey(x[0], bits, x[1]))
        ks = [tkey(l, bits, i) for l, i in s.items]
        if tamper:
            ks = tamper(ks)
        s.n = len(ks)
        s.nl = s.n // g_ + 1
        s.arr = [0] + ks + [MAX] * (g_ * s.nl - s.n)
        r = Rec(P, v, a, b, depth(s.nl), bits, ZERO, s.n)
        s.L = up(TILE, [hn(TILE, 0, leafblk(s.arr, j)) for j in range(s.nl)], r.d)
        s.rec = r._replace(root=s.L[-1][0])

    def serve(s, prefix, pb):
        "everything the server learns is (tile, prefix, pb)"
        lo, hi = prefix << (KB - pb), ((prefix + 1) << (KB - pb)) - 1
        j0 = max(0, min(s.nl - 1, (bisect_left(s.arr, lo) - 1) // g_))
        j1 = max(j0, min(s.nl - 1, (bisect_right(s.arr, hi) - 1) // g_))
        return j0, s.arr[g_ * j0 : g_ * j1 + g_ + 1], path(s.L, j0), path(s.L, j1)


def client_open(rec, prefix, pb, resp, k):
    "verify the whole range (independently of k), then cut the witness for k; None if k is present"
    j0, arr, pl, pr = resp
    m = (len(arr) - 1) // g_
    lo, hi = prefix << (KB - pb), ((prefix + 1) << (KB - pb)) - 1
    assert len(arr) == g_ * m + 1 and m > 0 and (arr[0] < lo or arr[0] == 0 == j0) and (arr[-1] > hi or arr[-1] == MAX)
    assert 0 <= j0 <= AR**rec.d - m, "leaves outside the tree"
    cur = {j0 + j: hn(TILE, 0, leafblk(arr, j)) for j in range(m)}
    a, b, Ls = j0, j0 + m - 1, []
    for l in range(rec.d):
        for e, p in ((a, pl[l]), (b, pr[l])):
            for j, x in zip([j for j in range(e - e % AR, e - e % AR + AR) if j != e], p):
                cur.setdefault(j, x)
        Ls.append(cur)
        a //= AR
        b //= AR
        cur = {j: hn(TILE, l + 1, b"".join(cur[AR * j + i] for i in range(AR))) for j in range(a, b + 1)}
    assert cur[0] == rec.root, "bad range"
    if k in arr:
        return None
    g = bisect_left(arr, k) - 1
    j = j0 + g // g_
    sib = []
    i = j
    for c in Ls:
        sib.append([c[x] for x in range(i - i % AR, i - i % AR + AR) if x != i])
        i //= AR
    return j, arr[g - g % g_ : g - g % g_ + g_ + 1], g % g_, sib


def check_absent(rec, k, wit, dmax):
    j, ks, g, sib = wit
    if len(ks) != g_ + 1 or not all(fits(x, KB) for x in ks):
        return False
    n = hn(TILE, 0, leafblk(ks, 0))
    return g in range(g_) and ks[g] < k < ks[g + 1] and climb(TILE, n, j, sib, rec.d, dmax) == rec.root


# ---- certificate: one relation multiplies over the entries, one over the sorted keys; validators compute the challenge
# and compare the products ----
def rel_in(pub, wit, fmt):
    "pub=(x, chunk digest, slot, bits, gamma, count, product); wit=raw entry bytes of one stream chunk"
    x, dig, slot, bits, g, cnt, prod = pub
    el = fmt.elen(x)
    if len(wit) != cnt * el or chain(Bt(x, 16) + Bt(cnt, 16), STR, wit) != dig:
        return False
    p = 1
    for j in range(cnt):
        ident, lab = fmt.parse(wit[j * el : (j + 1) * el])
        p = gmul(p, g ^ tkey(lab[slot], bits, ident))
    return p == prod


def rel_out(pub, arr):
    "pub=(tile salt, n, first leaf, leaves, height, subroot, first key, last key, gamma, product)"
    _, n, j0, m, s, sub, k0, k1, g, prod = pub
    if len(arr) != g_ * m + 1 or (arr[0], arr[-1]) != (k0, k1) or any(x > y for x, y in zip(arr, arr[1:])):
        return False
    p = 1
    for i in range(1, len(arr)):
        if g_ * j0 + i <= n:
            p = gmul(p, g ^ arr[i])
        elif arr[i] != MAX:
            return False
    return p == prod and up(TILE, [hn(TILE, 0, leafblk(arr, j)) for j in range(m)], s)[-1][0] == sub


class Ideal:
    "ideal proof system: a token is issued only for a true (public, witness) pair"

    k = os.urandom(32)

    @staticmethod
    def prove(name, ok, pub):
        return RO(Ideal.k, name, pub) if ok else None

    @staticmethod
    def verify(name, pub, pi):
        return pi is not None and pi == RO(Ideal.k, name, pub)


def gamma(rec, digs):
    return I(RO("gamma", rec.P, digs, out=24))


def shards(nl, d, s):
    s = min(s, d)
    return s, [(j, min(AR**s, nl - j)) for j in range(0, nl, AR**s)]


def make_cert(t, slot, chunks, fmt, s):
    "chunks: [(x, digest, raw)]"
    r = t.rec
    s, sh = shards(t.nl, r.d, s)
    digs = [t.L[s][j // AR**s] for j, m in sh]
    g = gamma(r, digs)
    outs, ins = [], []
    c0 = Ctr.n
    for (j, m), dg in zip(sh, digs):
        arr = t.arr[g_ * j : g_ * (j + m) + 1]
        p = 1
        for i in range(1, len(arr)):
            if g_ * j + i <= t.n:
                p = gmul(p, g ^ arr[i])
        pub = (r.P, t.n, j, m, s, dg, arr[0], arr[-1], g, p)
        outs.append((pub, Ideal.prove("out", rel_out(pub, arr), pub)))
    c1 = Ctr.n
    for x, dg, raw in chunks:
        el = fmt.elen(x)
        cnt = len(raw) // el
        p = 1
        for j in range(cnt):
            i, l = fmt.parse(raw[j * el : (j + 1) * el])
            p = gmul(p, g ^ tkey(l[slot], r.bits, i))
        pub = (x, dg, slot, r.bits, g, cnt, p)
        ins.append((pub, Ideal.prove("in", rel_in(pub, raw, fmt), pub)))
    return dict(rec=r, outs=outs, ins=ins, cost=(Ctr.n - c1, c1 - c0))


def check_cert(c, slot, bits, closing, streams, s):
    "native; streams: x -> (RO of the chunk (digest,count) list, entries), kept by validators for ever"
    r = c["rec"]
    n = sum(streams[x][1] for x in range(r.a, r.b))
    nl = n // g_ + 1
    if not r.fits() or r.P != salt(r.v, r.a, r.b, closing) or r.bits != bits or r.d != depth(nl) or r.n != n:
        return False
    s, sh = shards(nl, r.d, s)
    O = [p for p, _ in c["outs"]]
    if [(p[0], p[1], p[2], p[3], p[4]) for p in O] != [(r.P, n, j, m, s) for j, m in sh]:
        return False
    g = gamma(r, [p[5] for p in O])
    last = 0
    po = pi = 1
    for p, tok in c["outs"]:
        if p[6] != last or p[8] != g or not Ideal.verify("out", p, tok):
            return False
        last = p[7]
        po = gmul(po, p[9])
    for x in range(r.a, r.b):
        if RO([(p[1], p[5]) for p, _ in c["ins"] if p[0] == x]) != streams[x][0]:
            return False
    for p, tok in c["ins"]:
        if not r.a <= p[0] < r.b or p[2:5] != (slot, bits, g) or not Ideal.verify("in", p, tok):
            return False
        pi = gmul(pi, p[6])
    return po == pi and up(TILE, [p[5] for p in O], r.d, s)[-1][0] == r.root
