"""Rings, rows and constants: a small table of the shape of smooth Graupel's, and the ideal engine."""
import functools
import math

import numpy as np

from _inputs_kit import H, Net, flow

PM, q = 16476570255361, 8380417
PR = (67104769, 67090433, 67087873, 67086337, 67084289)      # Q is the first two; then one more level, the special prime of the large keys and that of ok
Q, KR, CLAIMS, BLINDS = PR[0] * PR[1], 32, 2, 40
SIZE = {"sk": 256, "sk2": 256, "sp": 64, "sp2": 64, "ok": 16, "k": 16, "s": 32, "a": 4}
AT = dict(zip(SIZE, np.cumsum([0] + list(SIZE.values()))))
NX = sum(SIZE.values())
SIG, MASK, WIDTH, M2, WEIGHT, KEYCAP, BLIND, R5 = 25.92**0.5, 2.0**30, {256: 72, 64: 46, 16: 32}, 2.0**24, 3, 4500, 2.0**24, 2**32
SIZES = (5, 17, 128)
def part(x, name): return x[AT[name]:AT[name] + SIZE[name]]
def bound2(values, T): return 3 * T * KR * (values * SIG**2 / 2 + WIDTH[values] ** 2)      # on the squared norm of a projection
def error2(values, T): return 4 * bound2(values, T) / KR                                 # on the squared norm of a whole error
def centred(x, m): return (x + m // 2) % m - m // 2
def uniform(m, n, *label): return (np.frombuffer(flow(8 * n, *label), np.uint64) % np.uint64(m)).astype(np.int64)
def gauss(w, n, *label): return np.rint(np.random.default_rng(list(flow(16, *label))).normal(0, w, n)).astype(np.int64)
def crt(x): return centred((x[0].astype(object) * PR[1] * pow(PR[1], -1, PR[0]) + x[1].astype(object) * PR[0] * pow(PR[0], -1, PR[1])) % Q, Q)
def width(p): return math.ceil(math.log(p, 3))


def below(p, n, *label):
    """Values below p by rejection, as the base reads a stream."""
    x = np.frombuffer(flow(4 * (n + 32), *label), np.uint32).astype(np.int64) & (2 ** p.bit_length() - 1)
    return x[x < p][:n]


@functools.cache
def shape(n): return (lambda d: (d % n, np.where(d >= 0, 1, -1)))(np.arange(n)[:, None] - np.arange(n))
def turns(c): return c[..., shape(c.shape[-1])[0]] * shape(c.shape[-1])[1]      # the matrix of the product by c modulo Y^n + 1
def spread(n, at, idx, sign=1): return (lambda i, s: (i.__setitem__(at, idx), s.__setitem__(at, sign), (i, s))[2])(np.zeros(n, int), np.zeros(n, int))
def parts(n, d): return np.arange(n).reshape(d, n // d).T.ravel(), np.ones(n, int)


def digits(w, count):
    out = []
    for _ in range(count):
        out.append((w + 1) % 3 - 1)
        w = (w - out[-1]) // 3
    return np.array(out)


def solve(A, b, p):
    """One solution of A x = b modulo p, and a basis of the kernel."""
    M, piv, r = np.c_[A % p, b % p].astype(np.int64), [], 0
    for c in range(A.shape[1]):
        hit = np.nonzero(M[r:, c])[0] if r < len(M) else []
        if len(hit):
            M[[r, r + hit[0]]] = M[[r + hit[0], r]]
            M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
            t = M[:, c].copy()
            t[r] = 0
            M = (M - t[:, None] * M[r]) % p
            piv.append(c)
            r += 1
    x, kernel = np.zeros(A.shape[1], np.int64), []
    x[piv] = M[:r, -1]
    for c in sorted(set(range(A.shape[1])) - set(piv))[:4]:
        k = np.zeros(A.shape[1], np.int64)
        k[c], k[piv] = 1, -M[:r, c] % p
        kernel.append(k)
    return x, kernel


@functools.cache
def rows(q0):
    """Name, key, primes, source, places and signs of the source, and the factor at each prime."""
    star, five, e8 = (lambda i: ((8 - i) % 8, np.where(i > 0, -1, 1)))(np.arange(8)), np.arange(256) * 5, np.arange(8)
    every = lambda x, ps: {p: x % p for p in ps}
    P3, top, low, small, full = PR[3], PR[:4], PR[:3], (PR[0], PR[1], PR[3]), (PR[0], PR[1], PR[4])
    out = [("square %d" % g, "sk", top, "sk2", parts(256, 256), {p: P3 % p * (p in d) for p in top}) for g, d in enumerate((PR[:2], PR[2:3]))]
    out += [("rotate", "sk", top, "sk", spread(256, five % 256, np.arange(256), 1 - 2 * (five // 256 % 2)), every(P3, top))]
    out += [("seed %d" % j, "sk", low, "k", spread(256, 32 * e8, 8 * j + e8), every(2**40, low)) for j in range(2)]
    at = (32 * e8 - np.arange(4)[:, None]).ravel()      # the conjugate of s[j] lies at Y^-j
    out += [("conjugate", "sk", low, "s", spread(256, at % 256, (star[0] + 8 * np.arange(4)[:, None]).ravel(), np.tile(star[1], 4) * np.where(at < 0, -1, 1)), every(2**30, low))]
    out += [("to small", "sp", small, "sk", parts(256, 64), every(P3, small)), ("small square", "sp", small, "sp2", parts(64, 64), every(P3, small))]
    out += [("autocorrelation", "sp", PR[:2], "a", spread(64, 8 * e8, [0, 1, 2, 3, 0, 3, 2, 1], [1, 1, 1, 1, 0, -1, -1, -1]), every(2**28, PR[:2]))]
    out += [("to ok", "ok", full, "sk", parts(256, 16), every(PR[4], full)), ("small to ok", "ok", full, "sp", parts(64, 16), every(PR[4], full))]
    out += [("mask %d" % j, "ok", full, "k", spread(16, 2 * e8, 8 * j + e8), every((Q * PR[4] + q0 // 2) // q0, full)) for j in range(2)]
    out += [("s1 %d" % j, "ok", PR[:2], "s", spread(16, 2 * e8, 8 * j + e8), every((Q + q // 2) // q, PR[:2])) for j in range(2)]
    return out + [("zero %d" % z, "ok", PR[:2], "ok", spread(16, [0], [0], 0), every(0, PR[:2])) for z in range(6)]


NR, ZERO, INX = 21, tuple(range(15, 21)), (3, 4, 8, 11, 12, 13, 14)      # INX: the rows whose payload is a polynomial in X
VALUES = [len(r[4][0]) for r in rows(1048573)]
ROOT = next(z for g in range(2, 99) for z in [pow(g, (PR[0] - 1) // 32, PR[0])] if pow(z, 16, PR[0]) == PR[0] - 1)
POINTS = {p: (lambda z: np.array([[pow(z, (2 * t + 1) * i, p) for i in range(16)] for t in range(16)]))(next(z for g in range(2, 99) for z in [pow(g, (p - 1) // 32, p)] if pow(z, 16, p) == p - 1)) for p in PR[:2]}


def constants(size, build):
    """All that a build fixes for the row of this size."""
    return dict(row=next((n for n in SIZES if size <= n), None), q0=build.get("q0", 1048573), primes=PR, zero=build.get("zero", ZERO), widths=WIDTH, blind=build.get("blind", BLIND), **{k: True for k in ("flip",) if build.get(k)})


def flipped(M): return {k: turns(v[:, 0][::-1].copy()) % k[1] if k[0] in ZERO else v for k, v in M.items()}      # a build that reads the values of a half in another order
def head(size, build): return (size, H("constants", constants(size, build)))


@functools.lru_cache(3)
def halves(seed, q0, own, prime, planted, short, whole):
    """For each row and prime, the matrix of the product of its halves with the key."""
    out = {}
    for r, (name, key, ps, _, (idx, _), _) in enumerate(rows(q0)):
        for p in ps:
            c = below(p, len(idx), "half", seed, name if own else key, p if prime else 0).reshape(-1, SIZE[key])
            if short:      # a row with more values than its key: one half for all parts, or one in the subring of the key
                c[1:] = c[0] * (short == "same")
            if not whole and r in INX:      # a half with the values of the payload, at the powers of X
                c = c * (np.arange(SIZE[key]) % (SIZE[key] // 8) == 0)
            if planted and r in ZERO and p == PR[0]:      # an oracle under which the rows of zero share a root
                c = (turns(c) @ np.r_[-ROOT, 1, np.zeros(14, int)]) % p
            out[r, p] = turns(c).reshape(len(idx), SIZE[key]) % p
    return out


def phi(M, q0, r, p, x):
    _, key, _, src, (idx, sign), mult = rows(q0)[r]
    return (mult[p] * (sign * part(x, src)[idx] % p) - M[r, p] @ (part(x, key) % p)) % p


def phi_back(M, q0, r, p, g):
    """The weights on the secrets of the inner product of g with phi."""
    _, key, _, src, (idx, sign), mult = rows(q0)[r]
    out = np.zeros(NX, np.int64)
    np.add.at(out, AT[src] + idx, sign * (mult[p] * g % p))
    part(out, key)[:] -= g @ M[r, p] % p
    return out % p


@functools.lru_cache(4)
def matrix(rho): return np.c_[np.block([[turns(below(q, 8, "A", rho, i, j)) % q for j in range(2)] for i in range(2)]), np.eye(16, dtype=np.int64)]


@functools.lru_cache(4)
def projection(sid, coin): return (lambda b: b[0] * (1 - 2 * b[1]))(np.unpackbits(np.frombuffer(flow(KR * NR * KR // 4, "projection", sid, coin), np.uint8)).reshape(2, KR, NR * KR).astype(np.int64))


def claims(special): return [("rows", p) for p in (PR if special else PR[:3]) for _ in range(CLAIMS)] + [("t", q)] * CLAIMS + [("shares", p) for p in PR[:2] for _ in range(CLAIMS)]
def lagrange(S, i, x, p): return math.prod((x - j) * pow(i - j, -1, p) for j in S if j != i) % p
def through(pts, x, p): return sum(y * lagrange(list(pts), i, x, p) % p for i, y in pts.items()) % p


class World(Net):
    """The engine with its MACs and the keys of pairs are ideal. truth is read only by the last test of a play."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.root, n.runs, n.truth, n.fault, n.done = n.rng.bytes(32), {}, {}, set(), False

    def uses(n, rule):
        """A rule that all parties keep or drop together."""
        n.met.add(rule)
        return rule not in n.drop

    def link(n, ctx, a, b): return flow(32, "link", n.root, ctx, min(a, b), max(a, b))
    def halves(n, seed, q0): return halves(seed, q0, n.uses("own half"), n.uses("prime in half"), "root" in n.fault, None if n.uses("half for each part") else "sub" if "subring" in n.fault else "same", n.uses("whole half"))

    def engine(n, sid, N, bare, i):
        """Rounds 1 to 22: shares of the secrets, both bits, bare masks and four coins, each with a MAC."""
        if (sid, N, bare) not in n.runs:
            g = n.rng
            sk, sp, ok, s = g.integers(-1, 2, 256), g.integers(-1, 2, 64), g.integers(-1, 2, 16), g.integers(-4, 5, 32)
            k = (2 * g.integers(0, 2, 16) - 1) * g.integers(0, 2, (3, 16)).prod(0)
            a = sum(w * (turns(x).T @ x)[:4] for w, x in zip((1, 1, 36, 36), s.reshape(4, 8)))
            x = np.r_[sk, turns(sk) @ sk, sp, turns(sp) @ sp, ok, k, s, a]
            value = np.r_[x, int(a[0] <= KEYCAP), int(abs(k).sum() <= WEIGHT), g.integers(0, PM, bare + 12)] % PM
            keys = g.integers(1, PM, 13)
            mac = (value.astype(object) * np.r_[np.full(len(value) - 12, keys[0]), keys[1:]] % PM).astype(np.int64)
            split = lambda v: (lambda r: list(r) + [(v - r.sum(0)) % PM])(g.integers(0, PM, (N - 1, len(v))))
            n.runs[sid, N, bare] = dict(value=split(value), mac=split(mac), key=split(keys), whole=keys)
            n.truth[sid] = x
        return {f: n.runs[sid, N, bare][f][i - 1].copy() for f in ("value", "mac", "key")}

    def untied(n, sid, name, shift):
        """What a cheater adds to its MAC shares of a secret that the program leaves untied, so that they fit a shifted value."""
        run, out = next(v for k, v in n.runs.items() if k[0] == sid), np.zeros(NX, np.int64)
        if not n.uses("secrets tied" if name == "k" else "products tied"):
            part(out, name)[:] = (shift.astype(object) * int(run["whole"][0]) % PM).astype(np.int64)
        return out

    def errors(n, x, tab, q0=1048573):
        """The whole error of each row under the secrets x, or None where the primes disagree."""
        M, out = n.halves(tab["seed"], q0), []
        for r, row in enumerate(rows(q0)):
            e = [centred(tab["ct0"][r][t] - phi(M, q0, r, p, x), p) for t, p in enumerate(row[2])]
            out.append(e[0] if all((y == e[0]).all() for y in e) else None)
        return out
