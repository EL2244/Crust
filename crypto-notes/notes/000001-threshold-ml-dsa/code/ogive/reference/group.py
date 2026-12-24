"""What follows from a key or a pool and needs no state: sections 2, 3, 5 and 6 of specs/ogive.md, and the digests of
sections 8 to 11 that parties and the coordinator both form. A failed check raises Abort."""
import pathlib
import sys
from functools import cache, lru_cache
from math import isqrt

import numpy as np

for other in ("code/rime/reference", "specs/reference/rime-capped"):
    sys.path.append(str(pathlib.Path(__file__).resolve().parents[3] / other))
import fips
from capped import Exp, mul
from core import PIECE, Record, dot, framed, image, ladder, le, num, pack, q, require, sample, sample_from, split, steer, uniform, unpack

POOL, GATE, SEAL, LINK, P, FORMS = 17, 18, 19, 20, 2**20 - 3, [b"three", b"pairs", b"slots"]
STOCK, NARROW, WIDE = (0, 0), (13994, 571), (14689, 557)
# Table 1: N, pieces, V / 10^5, hid, L, g, bits, a, bnd, level. Table 2: pieces, V / 10^5, hid, L, lnMZ / 10^6, nom / 10^3, tilt, -off, nb.
ROWS = {1: (3, STOCK, 1296, 20000, 0, 3, 6, 2, 781, 1303), 2: (4, STOCK, 1296, 20000, 0, 3, 6, 2, 832, 1381),
        3: (5, STOCK, 1296, 20000, 0, 3, 6, 2, 877, 1450), 4: (3, NARROW, 1230, 19500, 0, 4, 7, 2, 566, 919),
        5: (4, NARROW, 1296, 20000, 0, 3, 6, 2, 585, 1005), 6: (5, NARROW, 1296, 20000, 0, 3, 6, 2, 616, 1052),
        7: (3, STOCK, 1333, 20000, 32, 3, 6, 2, 769, 1284), 8: (4, STOCK, 1333, 20000, 32, 3, 6, 2, 820, 1362),
        9: (5, STOCK, 1333, 20000, 32, 3, 6, 2, 864, 1430), 10: (3, NARROW, 1268, 19500, 32, 4, 7, 2, 558, 907),
        11: (4, NARROW, 1268, 19500, 32, 3, 6, 2, 592, 1015), 12: (5, NARROW, 1268, 19500, 32, 3, 6, 2, 623, 1062),
        13: (STOCK, 2228, 21372, 0, 6652, 18950, 32, 32711544669, 5), 14: (WIDE, 2100, 20765, 0, 4565, 8840, 36, 40888982674, 6),
        15: (STOCK, 2228, 21109, 22, 6652, 18950, 32, 32711544669, 5), 16: (WIDE, 2100, 20494, 24, 4565, 8840, 36, 40888982674, 6)}
ROUND = {133300000: 10431884462742158593, 126800000: 10695208508771563893, 222800000: 11728001769879543431, 210000000: 11079237579241571114}
RL, RS = 245461841629398282873184673143046618760, 177063290163490348481642059157802705261
KAP = {3: 15399092747990707263439768495925312656, 4: 7532793738471517003159606440586690994}
DIGITS = {22: (13, 242), 24: (5, 240)}  # L: the digits in a group, and the bound on the bytes of a pad


class Row:
    """A row, with the names under which Rime's functions read it."""
    n1, n2, moves, dsa, suite, shape, mixes = 1280, 1536, 3, fips.MLDSA[65], Record(level=65), None, False

    def __init__(r, number):
        r.three = number <= 12
        if r.three:
            r.N, r.vp, V, r.hid, r.L, r.g, r.bits, r.a, r.bnd, r.level = ROWS[number]
            r.G, r.lo = 2**r.bits, r.a << r.g
        else:
            r.vp, V, r.hid, r.L, lnMZ, nom, r.tilt, off, r.nb = ROWS[number]
            r.lnMZ, r.nom, r.off = lnMZ * 10**6, nom * 10**3, -off
        r.V, r.filter, r.m = V * 10**5, 1250 if r.three else 2048, 16 * r.L or 1024
        r.half, r.pad = {0: (960, 960), 32: (864, 864), 22: (813, 1484), 24: (826, 1484)}[r.L]


row = cache(Row)
def w2(x): return le(x, 2)
def code(parties): return w2(sum(1 << i - 1 for i in parties))
def members(s): return [i for i in range(1, 17) if s >> i - 1 & 1]
def words(b): return [num(x) for x in split(b, 8)]
def mask(b): return np.array([num(x) % P for x in split(b, 10)])
def field(b, at, n): return num(b) >> at & 2**n - 1
def wt(a, b): return dot(a[:1280], b[:1280]) + 32 * dot(a[1280:], b[1280:])


def bits(fields):
    """A string of bits, from pairs of a value and its width."""
    out = at = 0
    for x, n in fields:
        out, at = out | x % 2**n << at, at + n
    return le(out, (at + 7) // 8)


def values(b, count, width):
    """The decoder of a string of count values."""
    require(len(b) == (count * width + 7) // 8 and num(b) >> count * width == 0, "length or padding")
    return [field(b, width * k, width) for k in range(count)]


def unpack20(b):
    v = unpack(b, 20)
    require(len(b) == 1600 and (v < P).all(), "a response out of range")
    return v


# Halves as bytes.

def widths(L): return [(n, (L**n - 1).bit_length()) for n in map(len, split(range(768), DIGITS[L][0]))]


def enc(r, v):
    v = v % r.m
    if r.L not in DIGITS:
        return pack(v, r.half // 96)
    groups = split((v % r.L).tolist(), DIGITS[r.L][0])
    return pack(v // r.L, 4) + bits((sum(x * r.L**e for e, x in enumerate(part)), w) for part, (_, w) in zip(groups, widths(r.L)))


def dec(r, b):
    if r.L not in DIGITS:
        return unpack(b, r.half // 96)
    x, out = num(b[384:]), []
    for n, w in widths(r.L):
        part, x = x % 2**w, x >> w
        require(part < r.L**n, "a group of digits out of range")
        out += [part // r.L**e % r.L for e in range(n)]
    require(x == 0, "a set bit after the last group")
    return r.L * unpack(b[:384], 4) + out


def pad(r, b):
    if r.L not in DIGITS:
        return dec(r, b)
    x = unpack(b[384:], 8)
    x = x[x < DIGITS[r.L][1]]
    require(len(x) >= 768, "the pad runs out")
    return r.L * unpack(b[:384], 4) + x[:768] % r.L


# Draws. Each gives None where the text says that it fails.

def lanes(b, count, variance):
    """First and Four: Rime's Sample on strings that take one bit of each word."""
    planes = np.unpackbits(np.frombuffer(b + bytes(-len(b) % 64), np.uint8), bitorder="little").reshape(-1, 64).T
    return sample_from(Record(n1=count, n2=0), np.packbits(planes, bitorder="little").tobytes(), (variance, 1), (1, 1))


@cache
def grid(r):
    D, kap = 523776 // r.L, 2**155 // (2 * r.V)
    scale = lambda X: X * kap >> 28
    return Record(N=16 * r.L, D=D, h=min(h for h in range(1, 64) if (h * D)**2 >= 144 * r.V), scale=scale, gam=Exp(scale(D**2) >> 4, 5, 7)[1],
                  lam=Exp(scale(2 * D), 0, 7)[1], c0=mul(ROUND[r.V] << 63, Exp(scale(D**2) >> 6, 4, 7)[1]))


def sums(g, A):
    """Lines 1 to 5 of Round: k0 and the running sums of the weights."""
    def signed(X, r, s, n): return Exp(g.scale(abs(X)) >> r, s, n)[::-1 if X < 0 else 1]

    def side(w, a, cx):
        w, a = (mul(w, Tm), mul(a, g.lam)) if cx == 0 else (w, mul(a, Tm)) if cx == 1 else (w, a)
        for i in range(g.h):
            out.append(out[-1] + (w >> 15))
            w, a = mul(w, a), mul(a, g1 if cx == i + 2 else g2 if cx == i + 1 else g.gam)

    k0 = min(A // g.D, g.N - 1)
    s, out = A - k0 * g.D, [0]
    t = 2 * s - g.D
    (p, m), w = signed(g.D * t, 5, 4, 5), mul(g.c0, Exp(g.scale(t * t) >> 6, 4, 4)[1])
    cu, cd = min(g.N - 1 - k0, g.h), min(k0 + 1, g.h)
    Tp, Tm = signed(2 * (g.D - s + cu * g.D if cu < g.h else s + cd * g.D) + 1, 0, 0, 3)
    g1, g2 = mul(g.gam, Tm), mul(mul(g.gam, g.lam), Tp)
    side(mul(w, m), mul(mul(g.gam, m), m), cd)
    side(mul(w, p), mul(mul(g.gam, p), p), cu)
    return k0, out[1:]


def rounded(g, A, coin):
    k0, W = sums(g, A)
    x = sum(y <= num(coin) for y in W)
    return None if x == 2 * g.h else k0 - x if x < g.h else k0 + 1 + x - g.h


class Group:
    """The public values of a key."""
    did = b""  # a dealt key has no description

    def __init__(g, form, number, T, N, team, rho, gid, sid):
        g.form, g.three, g.P, g.T, g.N, g.team, g.rho, g.gid, g.sid = FORMS[form], form == 0, row(number), T, N, team, rho, gid, sid
        g.blocks = [1 << u for u in range(N)] if g.three else sorted([team, 2**N - 1 - team])

    def H(g, tag, parts, size=64): return framed(b"ogive/" + g.form + b"/" + tag, parts, size)
    def held(g, i): return [U for U in g.blocks if not U >> i - 1 & 1]
    def partners(g, p): return [x for x in range(3) if x != p] if g.three else [p ^ 1]
    def places(g, S): return members(S) if g.three else members(S & g.team) + members(S & ~g.team)
    def add(g, x): return np.concatenate([x[0] + x[2], x[1] + x[2 if g.three else 3]])
    def triple(g, pieces, S, m): return 3 * pieces[1 << m - 1] + sum(pieces[U] for U in g.blocks if not U & S)

    def serves(g, S):
        """The test of a set in (P1)."""
        return S < 2**g.N and (len(members(S)) == 3 if g.three else len(members(S & g.team)) == len(members(S & ~g.team)) == 2)

    def publish(g, t): g.t, g.pk = t % q, fips.pk_encode(g.rho, fips.power2round(t % q)[0])

    def piece(g, seed, U):
        key, label = g.H(b"piece/key", [seed, g.sid, w2(U)], 32), g.H(b"piece", [g.sid, w2(U), b"\0"])
        return sample(g.P, key, PIECE, label, (g.P.vp[0], 256), (g.P.vp[1], 256)) if g.P.vp[0] else uniform(g.P, key, label)

    @lru_cache(1024)  # both holders of a group form the same value
    def nonce(g, head, toss, j):
        """The nonce and its value w. head lists the first three parts of the streams of the group."""
        r, stream = g.P, lambda tag, parts, size: g.H(tag, [*head, toss, w2(j), *parts], size)
        if not r.L:
            y = sample_from(r, stream(b"nonce", [], 320 * 136), (32 * r.V, 1), (r.V, 1))
            return y is not None and (y, image(r, g.rho, y))
        for n in range(1024):
            y, k = lanes(stream(b"first", [w2(n)], 8 * (1137 + 20 * sum(ladder(32 * r.V, 1)))), 1280, 32 * r.V), []
            if y is None:
                continue
            u = fips.times_a(fips.expand_a(65, g.rho), y)
            for s in range(6):
                coins = split(stream(b"round", [w2(n), le(s, 1)], 3584), 14)
                k += [rounded(grid(r), A, coin) for A, coin in zip(u[256 * s:256 * s + 256].tolist(), coins)]
                if None in k:
                    break
            else:
                k = np.array(k)
                return np.r_[y, k * grid(r).D + k // grid(r).N - u], k % grid(r).N

    def noise(g, b, dither):
        x = lanes(b, 256, 2**31)
        return x is not None and [sum(int(x[4 * a + e]) << 14 * e for e in range(4)) for a in (0, 1)] + [num(dither)]

    def constants(g):
        """C0, K1, M0 and K2."""
        r = g.P
        return (RL >> 2) // (6 * 10**8) * (2 * 10**5 * r.level + 3 * r.bnd**2) >> 60, (RL >> 14) // (96 * r.V), 288 * r.V * r.bnd**2, RS // (225 * 10**6 * r.V)

    def total(g, P, S, g2, k):
        C0, K1, M0, K2 = g.constants()
        T, z, p = isqrt((M0 - 10**8 * S) * K2 - 2**118), mul(k << 63, KAP[g.P.g]), RL // 20
        for m in range(19, 0, -1):
            p = RL // m - mul(p, z)
        return C0 + (P * K1 >> 48) - (T * g2 >> 59) + (mul(p, z) >> 62)

    def count(g, y, W, g1, g2, k): return g.total(wt(y, W), wt(W, W), g2, k) - g1 >> 65 - g.P.g  # on W = c X

    def bracket(g, x): return x % g.P.m if g.P.L else (x % q + (x % q >> 10)) >> 13

    def pick(g, mu, w, coin, d1, k):
        y = np.array(fips.coefficients(4, unpack(g.H(b"shift", [coin, d1, w2(k)], 1536), 4))[:1280])
        x = len(y) == 1280 and steer(g, mu, (w + image(g.P, g.rho, np.r_[y, np.zeros(1536, np.int64)])) % q)
        return x and Record(**vars(x), shift=y, k=k)

    # Two pairs.
    def begin(g, d, G, values): return g.H(b"begin", [d, code(G), values])
    def show(g, ch, keys): return g.H(b"show", [ch, keys], 32)
    def chain(g, ch, flag, keys): return g.H(b"chain", [ch, bytes([flag]), keys if flag else bytes(64)])
    def body(g, ch, j, taken): return g.H(b"body", [ch, w2(j), taken], 33)
    def slot(g, ch, show, j, taken): return g.H(b"slot", [ch, show, w2(j), taken], 1600)


class Pool:
    """The public values of a pool, with its two counters. K is the number J' of kits."""

    def __init__(o, g, S, J, K, pid, toss):
        o.g, o.S, o.J, o.K, o.pid, o.toss, o.name, o.places, o.next, o.counter = g, S, J, K, pid, toss, pid[:16], g.places(S), 0, 0

    def commitment(o, a, K, l, sd):
        x = o.g.H(b"commit", [o.g.gid, o.pid, w2(a), w2(K), w2(l), sd], 64 + o.g.P.pad * K)
        return x[:64], [pad(o.g.P, y) for y in split(x[64:], o.g.P.pad)]

    def content(o, a, K, cms, total): return o.g.H(b"content", [o.g.gid, o.pid, w2(o.S), w2(a), w2(K), cms, total])

    def opened(o, a, K, cms, total, sds):
        """Steps 11 and 12 of section 8: the sums w_j."""
        g, both = o.g, [o.commitment(a, K, l, sd) for l, sd in zip(o.places, split(sds, 48))]
        require(len(sds) == 48 * len(o.places) and b"".join(x[0] for x in both) == cms, "B2")
        halves = [dec(g.P, x) for x in split(total, g.P.half)]
        x = [(np.r_[halves[2 * j], halves[2 * j + 1]] - g.add([b[1][j] for b in both])) % g.P.m for j in range(K)]
        return [y * (523776 // g.P.L) if g.P.L else ((2 * y + 2) * q >> 11) % q for y in x]

    def digest(o, approvers, w, mu, listed):
        return o.g.H(b"list", [o.g.gid, o.pid, w2(o.S), w2(approvers), w2(w), mu] + [y for x in listed for y in (w2(x.j), x.ct)])
