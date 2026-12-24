"""Sizes, small fields, tables and the ideal batch for two_rounds_inputs.py (proofs/moulin-two-rounds.md)."""
import functools
import math
import os

from _two_nonces_parties import (CELL, DITHER, GS, KEY, P, Q, SET, VAR, H, Net, Offsets, Party, Refused, ball, centre, controls, copy, deal, decompose, flow, gauss, gen,
                                 hashlib, noise, np, pack, pick, rd, rising, short, step, times, values)

PS = tuple(map(int, os.environ.get("TWO_ROUNDS_PRIMES", "31 37 41 43 47 53 61").split()))      # the primes of M
LN, R, R0 = 8, 768, 204                                                       # the lanes of a label, and the link
M, G, UNIT = math.prod(PS), PS[-1], 6 * VAR
NF = [math.ceil(135 / math.log2(p)) for p in PS]
ROOT = 7                                                                      # Z^5 = 7 gives the field of five values
assert pow(ROOT, (P - 1) // 5, P) != 1
obj = lambda x: np.asarray(x).astype(object)
mulp = lambda a, b: (obj(a) * obj(b) % P).astype(np.int64)
crt = lambda v: sum(obj(x) * ((M // p) * pow(M // p, -1, p)) for x, p in zip(v, PS)) % M
mid = lambda x, m: (x + m // 2) % m - m // 2


def lift(zp, zm):
    """The integers in (-PM/2, PM/2] with these residues."""
    return mid(obj(zp) + P * ((obj(zm) - obj(zp)) * pow(P, -1, M) % M), P * M)


@functools.cache
def basis(at, xs, m):
    """Row i holds the weights of the points xs for the value at at[i]."""
    out = [[math.prod((a - y) * pow(x - y, -1, m) for y in xs if y != x) % m for x in xs] for a in at]
    return np.array(out, object if m > 2**31 else np.int64).reshape(len(at), len(xs))


def at(where, pts, m):
    """Values of the polynomials through the points pts, a dict from places to vectors."""
    xs = tuple(pts)
    y = np.array([pts[x] for x in xs], object if m > 2**31 else np.int64)
    return (np.tensordot(basis(tuple(where), xs, m), y, 1) % m).astype(np.int64)


def fits(pts, degree, m):
    xs = list(pts)
    return len(xs) <= degree + 1 or np.array_equal(at(xs[degree + 1:], {x: pts[x] for x in xs[:degree + 1]}, m), np.array([pts[x] for x in xs[degree + 1:]]) % m)


def fmul(a, b):
    """Products in the field of five values, along the last axis."""
    a, b = obj(a), obj(b)
    return (np.stack([sum(a[..., i] * b[..., (k - i) % 5] * (ROOT if i > k else 1) for i in range(5)) for k in range(5)], -1) % P).astype(np.int64)


def bounds(n, f):
    V = math.isqrt(46788 * (11 * n // 20 if n >= 1000 else n) * P * P // 1000) + 32 * M
    return dict(n=n, V=V, W=61 * (f + 1) * V // 10, cap=11 * n // 20 if n >= 1000 else n)


def emax(links, f):
    b = [2 * (f + 1) * (x["W"] - x["V"]) for x in links]
    return -(-(448 * b[0] if len(b) == 1 else 50 * b[0] + 398 * b[1]) // M) - (-(P + 896 * (f + 1) * (P + M)) // M)


@functools.cache
def admitted(e):
    def one(d, c):
        lo, hi = d * P // G - e, -(-(d + 1) * P // G) + e
        dn = (lo - min((c + 1) * CELL, P) + 1) % P
        return SET["window"][0] <= dn and dn + hi - lo + min((c + 1) * CELL, P) - 1 - c * CELL < SET["window"][1]
    return np.array([[one(d, c) for c in range(120)] for d in range(G)], np.int64)


@functools.lru_cache(64)
def chi(seed, n, cap):
    rows = np.unpackbits(np.frombuffer(hashlib.shake_256(seed).digest(R * ((n + 7) // 8)), np.uint8).reshape(R, -1), 1)[:, :n].astype(np.int64)
    for t in np.flatnonzero(rows.sum(1) > cap):
        rows[t] = next(x for r in range(99) for x in [gen(seed, t, r).integers(0, 2, n)] if x.sum() <= cap)
    return rows


def keyed(ident, i, d, label): return hashlib.shake_256(repr((ident, i, d)).encode() + label.tobytes()).digest(32)
def lanes(ident, i, d, key): return (np.frombuffer(hashlib.shake_256(repr(("row", ident, i, d)).encode() + key).digest(4 * LN * 7), np.uint32).reshape(7, LN) % np.array(PS)[:, None]).astype(np.int64)
def cover(ident, d, g, key): return short(2, P, "cover", ident, d, g, key)
def reject(ident, seed): return short(4, 2**62, "reject", ident, seed)
def shut(x, *a): return x ^ short(len(x), 2**62, "lock", *a)


PV, INV = np.array(PS)[:, None], [np.array([pow(p, -1, r) if r != p else 0 for r in PS])[:, None] for p in PS]
CUT = sum((p - 1) * (6 - i) * LN for i, p in enumerate(PS[:6]))


def table(ident, zero, delta):
    """The rows of the six lower levels and the keys of the top digit (step P6). zero and delta have one line of lanes for each prime."""
    lam, rows = zero.copy(), []
    for i, p in enumerate(PS[:6]):
        x = [lanes(ident, i, d, keyed(ident, i, d, (lam[i] + d * delta[i]) % p)) for d in range(p)]
        rows += [((d * delta + x[d] - x[0]) % PV)[i + 1:].ravel() for d in range(1, p)]
        lam = np.where(np.arange(7)[:, None] > i, (lam + x[0]) * INV[i] % PV, lam)
    return np.concatenate(rows), [keyed(ident, 6, d, (lam[6] + d * delta[6]) % G) for d in range(G)]


def walk(ident, rows, v, label):
    label, start = label.copy(), 0
    for i, p in enumerate(PS[:6]):
        d, k = v % p, (6 - i) * LN
        x = -lanes(ident, i, d, keyed(ident, i, d, label[i]))
        if d:
            x[i + 1:] += rows[start + (d - 1) * k:start + d * k].reshape(-1, LN)
        label, start, v = np.where(np.arange(7)[:, None] > i, (label - x) * INV[i] % PV, label), start + (p - 1) * k, v // p
    return keyed(ident, 6, v, label[6])


def places(kind, K):
    """For each attempt the places of its 384 values among the switched ones, and the sizes of the links."""
    if kind != "helped":
        return np.arange(384 * K).reshape(K, 384), (384 * K,)
    return np.array([np.r_[257 * a:257 * a + 257, 257 * K:257 * K + 127] for a in range(K)]), (257 * K, 127)


class Engine:
    """The ideal part: the batch of majority Moulin with its check, its outputs at the holders, the entry of the key and the opening of w."""

    def __init__(e, net, kind, holders, f, K, void, coin):
        g = e.g = np.random.default_rng(net.rng.integers(2**62))
        word = lambda b: int(g.integers(2**b))
        e.x, e.coin = gauss(g, VAR**0.5, (K, 2816)), coin
        y = np.rint(e.x / (2 * GS) + g.normal(0, 1, (K, 2816)) * DITHER * ((2 * f + 1) / (f + 1)) ** 0.5).astype(np.int64)
        e.hat = g.integers(0, Q, (K, 2816))
        e.pub = (y - e.hat) % Q
        e.w = KEY.image(y % Q)
        if coin:
            e.E, first, e.bits, e.void = coin.draw(g, K)
            s = coin.s
        else:
            e.E, r, s, e.void = [noise(word) for _ in range(K)], [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(K)], 1, ()
            first, e.bits = np.array(e.E) + r, np.array([np.arange(120) == x >> 37 for x in r], np.int64)
        e.void = tuple(sorted({*e.void, *void}))
        u = np.array([sum(t @ p for t, p in zip(KEY.turn, (GS * x).reshape(11, 256))) for x in e.x])
        V = np.concatenate([(first - 14700 * s * int(KEY.gamma[0]))[:, None], -12 * s * u, np.tile(-600 * s * KEY.gamma[1:], (K, 1))], 1) % P
        idx, sizes = places(kind, K)
        e.V = np.zeros(sum(sizes), np.int64)
        e.V[idx] = V
        e.all = dict(hat=(e.hat[:, :1280], Q), bits=(e.bits, P), V=(e.V, P), mask=(g.integers(0, P, len(e.V)), P), ymask=(g.integers(0, P, (len(sizes), R)), P),
                     kappa=(g.integers(0, P, (K, 15)), P), coins=(g.integers(0, P, (2, 5)), P), gamma=(g.integers(0, P, 2), P))
        pts = {k: deal(g, x, f, holders, m) for k, (x, m) in e.all.items()}
        e.part, e.shift = {j: {k: x[j] for k, x in pts.items()} for j in holders}, {}

    def theta(e, a, c):
        """6 sigma^2 theta, as an integer."""
        cs = times(c, KEY.s)
        return -12 * int((GS * e.x[a].astype(object) * cs).sum() + (GS * GS * cs * cs).sum())

    def passes(e, a, c):
        """The true test could accept this attempt."""
        return e.coin.passes(e.theta(a, c), e.E[a]) if e.coin else SET["window"][0] <= (e.theta(a, c) + e.E[a]) % P < SET["window"][1]


def view(net, B, dg1, attempts, mu, coin):
    """The chain and the second digest. All parties and the coordinator form them alike."""
    chain = []
    for a in attempts:
        seed = H("shift", coin[0], a, B["rid"])
        key = H(seed, mu)
        if key not in net.offers:
            b = np.frombuffer(flow(2000, seed), np.uint8)
            plus = (b[b < 252][:1280] % 9).astype(np.int64) - 4
            chosen = pick(mu, rd((B["w"][a % B["K"]] + KEY.A.times(plus)) % Q), KEY.offsets)
            net.offers[key] = dict(plus=plus, pick=None if net.thin and chosen[2][1] % 3 == 0 else chosen)
        chain += [dict(net.offers[key], a=a)] if net.offers[key]["pick"] else []
    return H("dg2", dg1, coin, [x["pick"][2] for x in chain]), chain


def weights(x): return np.r_[1, x["pick"][3], x["pick"][4][1:]]
