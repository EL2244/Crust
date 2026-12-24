"""Parts of pingo_forms_inputs.py: dealt keys off a ramp, streams, the relation, its summary and its points (proofs/pingo.md)."""
import hashlib
from functools import lru_cache
from itertools import combinations, permutations
from math import ceil, comb, expm1, isqrt

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from scipy.stats import chi

from _few import SETS
from _inputs_kit import Net, Party, Refused, step
from _pingo import CUT, ENTRIES, NORM, STEP, TAILS, WINDOW, bits, margin, rime
from _shared_fixed import HIGH, START, M, four, rest, three
from _shared_keys import BLOCKS, CELL, covering
from _shared_lack import ENDS
from _shared_proof import P, ring, spin

ml, st, PS = rime("_mldsa"), rime("_steer"), SETS[65]
st.FILTER[65] = 1001
Q, N1, N2, UNIT, WIDE = ml.Q, 1280, 1536, 2**14 / STEP, (ml.Q - 1) >> 10
CUTBITS = 24  # the width of a cut input
BOUND, TW = [t - 1 for t in START[:16]], np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
obj = lambda x: np.array([int(v) for v in x], object)
num = lambda b: int.from_bytes(b, "little")
NAMES = "T N f active first second B level chain".split()
ROWS = {"stock": (5, 5, 2, 3, 107500, 21750, 1060, 173, 14), "four sets": (5, 5, 2, 3, 100000, 21250, 822, 134, 13), "Fano plane": (5, 7, 2, 3, 110000, 21500, 932, 152, 13),
        "affine plane": (5, 9, 2, 3, 110000, 21750, 1127, 184, 14), "covering 10": (7, 10, 3, 7, 107500, 22250, 850, 212, 15), "covering 13": (9, 13, 4, 9, 112500, 23250, 1015, 286, 17)}


def enc(x):
    if isinstance(x, np.ndarray) and x.dtype == object:
        x = x.tolist()
    if isinstance(x, (bytes, str, np.ndarray)):
        b = x if isinstance(x, bytes) else x.encode() if isinstance(x, str) else np.ascontiguousarray(x).tobytes()
        return len(b).to_bytes(8, "little") + b
    if isinstance(x, dict):
        return enc(sorted(x.items()))
    return b"(" + b"".join(map(enc, x)) + b")" if isinstance(x, (list, tuple)) else enc(repr(x))


def H(*x, size=64): return hashlib.shake_256(enc(x)).digest(size)
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b, strict=True))
def coins(*x): return np.random.default_rng(num(H(*x, size=32)))
def mask_of(g): return sum(1 << j - 1 for j in set(g))
def unpack(s, n): return np.unpackbits(np.frombuffer(s, np.uint8), bitorder="little").reshape(-1, n).astype(np.int64) @ (1 << np.arange(n))
def image(A, x): return (ml.mat_vec(A, x[:N1] % Q, ml.ZETAS) + x[N1:]) % Q
def sized(xs, size): return all(isinstance(x, bytes) and len(x) == size for x in xs)
def below(xs, n, top): return len(xs) == n and all(type(x) is int and 0 <= x < top for x in xs)
def fields(s): return [num(s[j:j + 32]) % 2**255 % P for j in range(0, len(s), 32)]
def hashed(pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)


def vec(s):
    w = np.frombuffer(s, np.uint8).reshape(-1, 2, 5).astype(np.int64) @ (1 << 8 * np.arange(5))
    return (w[:, 0] + w[:, 1] % Q * (2**40 % Q)) % Q


def through(points, m=P):
    """The coefficients of the polynomial through these points, modulo m."""
    out = [0] * len(points)
    for x, y in points:
        c = [y]
        for u, _ in points:
            if u != x:
                inv = pow(x - u, -1, m)
                c = [(a - u * b) * inv % m for a, b in zip([0] + c, c + [0])]
        out = [(a + b) % m for a, b in zip(out, c)]
    return out


@lru_cache(None)
def weight(U, j, m): return 1 if j == 0 else int(np.prod([(u - j) * pow(u, -1, m) for u in U], dtype=object)) % m


@lru_cache(None)
def kept(n, a):
    out = {}
    for p, row in enumerate(covering(n, a)):
        for m in row:
            out.setdefault(int(m), np.zeros(N1 + N2, bool))[p] = True
    return out


@lru_cache(None)
def stock(*name):
    half = unpack(H("piece", *name, size=3200), 4)
    return 4 - half[half < 9][:N1 + N2]


def shape(x, var, bound):
    """The key check in floats, on rests of shape (..., 11, 256)."""
    x, omega = fft(x), max(1200**2 / var[-1, 0], 32 * 1183**2 / var[0, 0])
    gamma = (abs(x)**2 / var).sum(axis=-2)
    need = UNIT * np.sqrt(np.maximum(gamma / (1 - omega), 2.0**-20))
    k = np.rint(ifft(need)[..., :128])
    at = lambda: fft(np.concatenate([k, 0 * k[..., :1], -k[..., :0:-1]], axis=-1)).real
    k[..., 0] += np.ceil((need - at()).max(axis=-1)) + 1
    load = lambda y: 49 * y.mean(axis=-1) + 44.76 * y.std(axis=-1)
    return dict(x=x, gamma=gamma, kappa=k, hat=at() / UNIT, ok=bool((load(at()**2) <= bound**2).all()))


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.engines, n.coin, n.chosen = {}, {}, False  # chosen: the adversary picks the bytes of steps 3, 5 and 7
        n.real, n.how = False, ()  # real: the engine of section 2 runs on messages, in place of the ideal one; how: the choices named in _pingo_forms_engine.py

    def made(n, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        n.met.add(rule)
        return rule not in n.drop


class Holder(Party):
    """What a party forms from a description, a record and its seeds."""

    build = 0  # two builds differ only where a rule is dropped

    def base(s, ok, what):
        """A test that the base prints. It is never dropped."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def read(s, d, record, i=0, seeds=b""):
        s.d, s.n, s.f, s.a, s.kind, s.form, s.i, s.memo = d, d["N"], d["f"], d["active"], d["kind"], d["form"], i, {}
        s.all, s.bound = range(1, s.n + 1), int(d["B"] * UNIT / 10**4)
        s.var = np.repeat([d["first"]**2 // s.a, d["second"]**2 // s.a - CELL], [5, 6])[:, None].astype(float)
        s.masks = np.array([mask_of(u) for u in combinations(s.all, s.a - 1)], np.int64)
        s.own = s.masks >> i - 1 & 1 == 0 if i else s.masks >= 0
        s.lack, s.seeds = s.masks[s.own], np.frombuffer(seeds, np.uint8).reshape(-1, 32)
        s.sid, s.rho, s.t = record
        s.kid, s.A = H("id", d, record), ml.expand_a(PS, s.rho)
        s.t1, s.t0 = ml.power2round(s.t)
        s.pk = ml.pk_encode(s.rho, s.t1)

    def root(s, group):
        m = mask_of(group)
        if m not in s.memo:
            s.memo[m] = H("root", s.sid, m, s.seeds[s.lack & m == 0])
        return s.memo[m]

    def sigma(s, g): return H("sigma", s.kid, mask_of(g), s.root(g), size=32), mask_of(g)
    def family(s): return s.kind in ("four sets", "Fano plane", "affine plane")
    def actives(s): return [x for x in combinations(s.all, s.a) if all(set(x) & set(u) for u in s.holders())]

    def holders(s):
        if "all" not in s.memo:
            s.memo["all"] = [tuple(j for j in s.all if not m >> j - 1 & 1) for m in ([mask_of(int(p) + 1 for p in b) for b in BLOCKS[s.n][0].split()] if s.family() else s.masks)]
        return s.memo["all"]

    def piece(s, u):
        x, lack = stock(s.sid, u, s.root(u)), mask_of(s.all) - mask_of(u)
        return x * kept(s.n, s.a).get(lack, 0) if s.kind.startswith("cover") else x

    def split(s, A, i=None):
        """The share modulo q and the rest."""
        mine = [(s.piece(u), len(set(A) & set(u))) for u in s.holders() if (i or s.i) in u]
        return sum(x * pow(k, -1, Q) for x, k in mine) % Q, sum(x / k for x, k in mine).reshape(11, 256)


@lru_cache(None)
def deal(kind, form=(), S=None, skip=0):
    """An ideal key generation. Gives the description, the record and the seeds of each party. The first key that passes the check of section 1 is taken, after skip others."""
    d = dict(zip(NAMES, ROWS[kind]), kind=kind, form=form)
    for run in range(10**4):
        g, all_ = coins("deal", kind, False, run), Holder(None, "dealer")
        seeds, sid, rho = g.bytes(32 * comb(d["N"], d["active"] - 1)), g.bytes(64), g.bytes(32)
        all_.read(d, (sid, rho, np.zeros(N2, np.int64)), 0, seeds)
        got = shape(np.array([all_.split(A, i)[1] for A in ([S] if S else all_.actives()) for i in A]), all_.var, all_.bound)
        if got["ok"]:
            skip -= 1
        if skip < 0:
            t = image(all_.A, sum(all_.piece(u) for u in all_.holders()))
            return d, (sid, rho, t), {i: all_.seeds[all_.masks >> i - 1 & 1 == 0].tobytes() for i in all_.all}


class Layout:
    """The entries of a proof, with their sizes and centres."""

    def __init__(y):
        e = dict(ENTRIES)
        y.sizes, y.place, at = tuple(m for m, n in e.values() for _ in range(n)), {}, 0
        for name, (_, n) in e.items():
            y.place[name], at = slice(at, at + n), at + n
        y.centre = np.zeros(at, object)
        for name, v in dict(rank=M // 2, radius=2**16, pad=2**19, carry=1).items():
            y.centre[y.place[name]] = v
        y.count, y.mod, y.unit, y.scale = 37, 2**13, STEP, 2**63


@lru_cache(4096)
def stream(how, pid, seed, label, x, size):
    """A stream under a seed. how is None for H, or the rules of Table B that are kept."""
    if how is None:
        return H(label, *seed, x, size=size)
    label_, group, whole, counter = how
    key = H(label * label_, seed[0], seed[1] * group, x if whole else pid, size=32)
    start = 0 if whole else num(H("cut", x, size=CUTBITS // 8)) << 64
    out = Cipher(algorithms.AES(key), modes.CTR(start.to_bytes(16, "big"))).encryptor().update(bytes(size if counter else min(size, 4096)))
    return (out * (size // len(out) + 1))[:size]


@lru_cache(4096)
def pieces(sizes, more, *name):
    """Integer masks, one from each 32 bytes, and then field masks."""
    s, out = stream(*name, 32 * (len(sizes) + more)), []
    for j, m in enumerate(sizes):
        x, w = num(s[32 * j:32 * j + 32]), 2**(m + 43)
        out.append(w * ((x % 2**32).bit_count() - 17) + (x >> 32) % w + (x >> 144) % w + 1)
    return np.array(out + fields(s[32 * len(sizes):]), object)


class View:
    """The seeds that one signer holds in a pool. Points are places, and owners of values are parties."""

    def __init__(v, net, form, pid, S, f, turns, sizes, seeds, pairs):
        v.net, v.pid, v.S, v.f, v.turns, v.sizes, v.seed, v.pair, v.place = net, pid, S, f, turns, sizes, seeds, pairs, {p: r + 1 for r, p in enumerate(S)}
        v.how = tuple(net.made(x) for x in ("label in the key", "group in the key", "whole input", "counter")) if "cipher" in form else None
        v.y, at = Layout(), range(1, len(S) + 1)
        v.L = {j: int(np.prod([u * pow(u - j, -1, P) for u in at if u != j], dtype=object)) % P for j in at}
        v.range, v.kappa_range = [2**(bits(m, len(S), f, 43) - 1) for m in v.y.sizes], 2**(bits(14, len(S), f, 43) - 1)

    def value(v, j, make, owner=None):
        total = sum(weight(U, j, P) * make(x) for U, x in v.seed.items() if j not in U and v.place.get(owner) not in U)
        return total % P if j else total

    def st(v, seed, label, x, size): return stream(v.how, v.pid, seed, label, x, size)
    def early(v, j, i, b): return v.value(j, lambda x: pieces(v.y.sizes[:258], 0, v.how, v.pid, x, "early", (v.pid, b, i)), i)
    def late(v, j, i, ct, k): return v.value(j, lambda x: pieces(v.y.sizes[258:], 19, v.how, v.pid, x, "late", (ct, k, i)), i)
    def kappa(v, j, i, at): return v.value(j, lambda x: pieces((14,) * 128, 0, v.how, v.pid, x, "kappa", (v.pid, at, i)), i)
    def field(v, j, label, x, r, owner=None): return v.value(j, lambda y: fields(v.st(y, label, x, 32 * (v.f + 2)))[r], owner) % P
    def pad(v, j, vw, r): return sum((1 if j < v.place[l] else -1) * fields(v.st(y, "pad", vw, 32 * (v.f + 2)))[r] for l, y in v.pair.items())

    def sums(v, j, i, b, k):
        """The 13 sums of bits behind the mask of a score."""
        A, wide = v.turns[b], 2
        slot = A.index(i)
        word = lambda y: num(v.st(y, "bit", (v.pid, b), wide * len(A) * v.sizes[b])[wide * (k * len(A) + slot):][:wide])
        return v.value(j, lambda y: obj([word(y) >> l & 1 for l in range(13)]), i)

    def rho(v, i, b, k):
        x = v.sums(0, i, b, k)
        return sum(int(t) % 2 << l for l, t in enumerate(x))


def vectors(y, x, kappa, sums, x0, pub, w, one):
    """All equations as one claim <X, Y> = Z. With one = 0 it gives the part that is linear in x, kappa, sums and x0."""
    g = lambda *names: np.concatenate([x[y.place[name]] for name in names])
    b = dict(zip("norm rank radius pad1 pad2 product gap bound".split(), w))
    a, (rad, pad, f, gap, z, u, wrap, carry), c, B2 = g("direction"), g("radius", "pad", "product", "gap", "gap_rest", "rank", "wrap", "carry"), pub["c"], pub["B"]**2
    kc = ring(kappa, c)
    form = spin(kc, np.concatenate([c[:1], -c[:0:-1]]))[:128] * np.array([1] + [2] * 127)
    e, beta = np.concatenate([[one - g("shell").sum()], g("shell")]), sums - 2 * g("parity")
    r, n = u + one * pub["shift"] - M * wrap, one * pub["o"] + sum(beta[l] << l for l in range(13)) - y.mod * carry
    squares = g("norm_squares", "rank_root", "rank_squares", "radius_squares", "pad_squares", "gap", "gap_root", "gap_second")
    sign = np.repeat(obj([b["norm"], -b["rank"], -b["radius"], b["pad1"], -b["pad2"], b["bound"]]), [3, 4, 3, 3, 3, 3])
    X = np.concatenate([a, kappa, [pad], squares, e, beta, [r, rad, x0]])
    Y = np.concatenate([4 * b["norm"] * a + b["product"] * (np.append(kc, pad) @ pub["O"]), 4 * (b["pad1"] + b["pad2"]) * np.append(form, pad), sign * squares, obj(w[8:24]) * e,
                        obj(w[24:]) * beta, [4 * b["rank"] * (e @ BOUND - r), 4 * b["radius"] * (e @ HIGH - rad) + b["gap"] * f, 0]])
    Z = (one * (b["norm"] * (4 * (NORM + 8)**2 + 1) - b["rank"] - b["radius"] + b["pad1"] * (4 * B2 + 1) + b["pad2"] * (4 * B2 - 1) - b["gap"] * pub["half"] + b["bound"] * pub["tol"]**2)
         - 8 * b["pad2"] * pad + b["product"] * f + b["gap"] * (gap - y.scale * n) - b["bound"] * z + obj(w[8:24]) @ e + obj(w[24:]) @ beta)
    fill = np.zeros(512 - len(X), object)
    return np.concatenate([X % P, fill]), np.concatenate([Y % P, fill]), Z % P


def fold(X, Y, Z, given, ts=None, h=None):
    """Nine halvings on the coins ts and the 18 given values of G. A prover gives h and its masks, and gets the values that it sends."""
    out, half = [], pow(2, -1, P)
    for l in range(9):
        m = len(X) // 2
        dX, dY, (g0, g2) = X[m:] - X[:m], Y[m:] - Y[:m], given[2 * l:2 * l + 2]
        if h:
            out += [int(X[:m] @ Y[:m] - g0) % P, int((X[m:] + dX) @ (Y[m:] + dY) - g2) % P]
            h, g0, g2 = H("fold", l + 1, h, out[-2:], size=96), g0 + out[-2], g2 + out[-1]
        t = fields(h[64:])[0] if h else ts[l]
        h = h and h[:64]
        X, Y, Z = (X[:m] + t * dX) % P, (Y[:m] + t * dY) % P, (g0 * (t - 1) * (t - 2) * half - (Z - g0) * t * (t - 2) + g2 * t * (t - 1) * half) % P
    return int(X[0]), int(Y[0]), int(Z), out


def first(y, readers, name, o, v):
    """The digest of the first call, and the weights of the equations."""
    x = H("fold", 0, name, o, v, size=64 + 32 * y.count)
    return x[:64], weights(y, x[:64]) if readers else fields(x[64:])


def weights(y, h0): return fields(H("fold", 11, h0, size=32 * y.count))


def chain(h, sent, x):
    out = []
    for l in range(9):
        h = H("fold", l + 1, h[:64], sent[2 * l:2 * l + 2], size=96)
        out += fields(h[64:])
    return out + fields(H("fold", 10, h[:64], x, size=32))


SUMMED = {}


def summary(y, readers, name, proof, kappa, pub):
    """What a point reads of a proof, and the weights."""
    at = H(readers, name, proof["v"], proof["sent"], proof["x"], kappa, pub["at"], pub["o"])
    if at not in SUMMED:
        h0, w = first(y, readers, name, pub["o"], proof["v"])
        ts = chain(h0, proof["sent"], proof["x"])
        SUMMED[at] = dict(h=h0, coins=ts, values=[proof["x"], *fold(*vectors(y, proof["v"] + y.centre, kappa, np.zeros(13, object), 0, pub, w, 1), proof["sent"], ts)[:3]]), w
    return dict(SUMMED[at][0]), SUMMED[at][1]


def point(v, j, i, b, ct, k, at, sm, pub, w):
    """The point at place j (the value, at j = 0) of the check value of prover i."""
    late = v.late(j, i, ct, k)
    X, Y, Z, _ = fold(*vectors(v.y, -np.concatenate([v.early(j, i, b), late[:-19]]), -v.kappa(j, i, at), v.sums(j, i, b, k), late[-1], pub, w, 0), late[-19:], sm["coins"])
    x, X0, Y0, Z0 = sm["values"]
    return (sm["coins"][9] * (X0 + X - x) + x * (Y0 + Y) - Z0 - Z) % P
