"""Fields GF(2^n) and the check of specs/nunatak.md, section 5, for nunatak_options_inputs.py. An element is four words, or a Python integer."""
import functools
from math import ceil

import numpy as np
from numba import njit

LOW = {256: 0x425, 192: 0x87, 18: 0x81}      # x^256 + x^10 + x^5 + x^2 + 1, x^192 + x^7 + x^2 + x + 1, and x^18 + x^7 + 1, which no form lists
U = np.uint64


@njit(cache=True)
def _acc(a, b, acc):
    t = np.zeros((16, 5), U)
    for j in range(4):
        t[1, j] = a[j]
    for k in (2, 4, 8):
        for j in range(5):
            t[k, j] = (t[k // 2, j] << U(1)) | (t[k // 2, j - 1] >> U(63) if j else U(0))
        for i in range(1, k):
            for j in range(5):
                t[k + i, j] = t[k, j] ^ t[i, j]
    r = np.zeros(9, U)
    for p in range(15, -1, -1):
        for j in range(8, 0, -1):
            r[j] = (r[j] << U(4)) | (r[j - 1] >> U(60))
        r[0] <<= U(4)
        for j in range(4):
            k = (b[j] >> U(4 * p)) & U(15)
            for i in range(5):
                r[j + i] ^= t[k, i]
    for j in range(8):
        acc[j] ^= r[j]


@njit(cache=True)
def _red(acc, n, low, out):
    w, s = n // 64, n % 64
    for _ in range(3):
        hi = np.zeros(9, U)
        for j in range(8 - w):
            hi[j] = acc[j + w] >> U(s)
            if s and j + w + 1 < 8:
                hi[j] |= acc[j + w + 1] << U(64 - s)
        for j in range(w, 8):
            acc[j] = acc[j] & U((1 << s) - 1) if j == w else U(0)
        for k in range(11):
            if low >> k & 1:
                for j in range(8):
                    acc[j] ^= (hi[j] << U(k)) | (hi[j - 1] >> U(64 - k) if j and k else U(0))
    for j in range(4):
        out[j] = acc[j]


@njit(cache=True)
def vmul(a, b, n, low):
    out = np.zeros(a.shape, U)
    for i in range(len(a)):
        acc = np.zeros(8, U)
        _acc(a[i], b[i], acc)
        _red(acc, n, low, out[i])
    return out


@njit(cache=True)
def gram(a, b, n, low):
    out = np.zeros((len(a), len(b), 4), U)
    for x in range(len(a)):
        for y in range(len(b)):
            acc = np.zeros(8, U)
            for e in range(a.shape[1]):
                _acc(a[x, e], b[y, e], acc)
            _red(acc, n, low, out[x, y])
    return out


@njit(cache=True)
def combine(basis, a, n, low):
    out = np.zeros((a.shape[1], 4), U)
    for e in range(a.shape[1]):
        acc = np.zeros(8, U)
        for x in range(len(a)):
            _acc(basis[x], a[x, e], acc)
        _red(acc, n, low, out[e])
    return out


@njit(cache=True)
def mix(bits, basis):
    """For each column, the sum of the elements that its bits pick."""
    out = np.zeros((bits.shape[1], 4), U)
    for x in range(len(bits)):
        for e in range(bits.shape[1]):
            if bits[x, e]:
                for j in range(4):
                    out[e, j] ^= basis[x, j]
    return out


@njit(cache=True)
def lanes(u, v, rel, wt):
    out = np.zeros((16, 16, 4), U)
    for x in range(16):
        for y in range(16):
            for s in range(len(rel)):
                if u[x, s] & v[y, s]:
                    for j in range(4):
                        out[x, y, j] ^= wt[rel[s], j]
    return out


@njit(cache=True)
def horner(x, key, n, low):
    """The sum of x[i] key^(i + 1)."""
    out = np.zeros(4, U)
    for i in range(len(x) - 1, -1, -1):
        acc = np.zeros(8, U)
        _acc(out ^ x[i], key, acc)
        _red(acc, n, low, out)
    return out


def total(a): return np.bitwise_xor.reduce(a, axis=0) if len(a) else np.zeros(4, U)
def whole(a): return int.from_bytes(a.tobytes(), "little")
def words(x): return np.frombuffer(int(x).to_bytes(32, "little"), U).copy()


def sizes(m):
    m, out = max(m, 1), []
    for i in range(2, 6):
        L = next(L for L in range(1, 99) if L ** (6 - i) >= m)
        out.append(L)
        m = ceil(m / L)
    return out


def counts(slots): return [15] + [2 * L - 2 for L in sizes(slots)[:3]] + [2 * sizes(slots)[3]]


class Field:
    def __init__(f, n): f.n, f.low, f.size, f.tail = n, LOW[n], (n + 7) // 8, (n, LOW[n])
    def mul(f, a, b): return vmul(a[None], b[None], *f.tail)[0]

    def read(f, b, step=None):
        """Elements from bytes, at one element for each step bytes."""
        step = step or f.size
        x = np.zeros((len(b) // step, 32), np.uint8)
        x[:, :f.size] = np.frombuffer(b, np.uint8)[:len(x) * step].reshape(-1, step)[:, :f.size]
        if f.n % 8:
            x[:, f.size - 1] &= (1 << f.n % 8) - 1
        return x.view(U).reshape(-1, 4)

    def write(f, a): return np.ascontiguousarray(a).reshape(-1, 4).view(np.uint8).reshape(-1, 32)[:, :f.size].tobytes()
    def coin(f, b): return next(z for z in f.read(b) if whole(z) >= 1 << 16)

    def inv(f, a):
        a, b, x, y = whole(a), 1 << f.n | f.low, 1, 0
        while a != 1:
            k = a.bit_length() - b.bit_length()
            if k < 0:
                a, b, x, y, k = b, a, y, x, -k
            a, x = a ^ b << k, x ^ y << k
        return words(x)

    @functools.lru_cache(None)
    def under(f, lo, hi):
        out = []
        for a in range(lo, hi + 1):
            d = words(1)
            for b in range(lo, hi + 1):
                d = f.mul(d, words(a ^ b)) if a != b else d
            out.append(f.inv(d))
        return np.array(out)

    @functools.lru_cache(4096)
    def lag(f, lo, hi, z):
        d = [words(z ^ a) for a in range(lo, hi + 1)]
        up, down = [words(1)], [words(1)]
        for a, b in zip(d[:-1], d[:0:-1]):
            up.append(f.mul(up[-1], a)), down.append(f.mul(down[-1], b))
        return vmul(vmul(np.array(up), np.array(down[::-1]), *f.tail), f.under(lo, hi), *f.tail)

    def at(f, lo, values, z): return total(vmul(f.lag(lo, lo + len(values) - 1, whole(z)), values, *f.tail))
    def quad(f, lo, g, z): return total(vmul(f.lag(lo, lo + len(g) - 1, z), combine(f.lag(lo, lo + len(g) - 1, z), g, *f.tail), *f.tail))
    def blocks(f, a, L): return np.concatenate([a, np.zeros((L * ceil(max(len(a), 1) / L) - len(a), 4), U)]).reshape(L, -1, 4)
    def fold(f, a, z): return combine(f.lag(1, len(a), whole(z)), a, *f.tail)


FIELD = {n: Field(n) for n in LOW}


class Prover:
    """Algorithms C2 to C5. first holds the draws that it shares with V1, in order, and pv the draw that it shares with V2."""

    def __init__(p, f, u, v, rel, first, pv): p.f, p.u, p.v, p.rel, p.first, p.pv, p.L, p.i = f, u, v, rel, list(first), pv, sizes(len(rel)), 0

    def level(p, coin):
        f, p.i = p.f, p.i + 1
        if p.i == 1:
            p.wt = coin
            g = lanes(p.u, p.v, p.rel, coin)
            vals = [f.quad(1, g, z) for z in range(17, 32)]
        else:
            if p.i == 2:
                b = f.lag(1, 16, whole(coin))
                p.a, p.b = vmul(p.wt[p.rel], mix(p.u, b), *f.tail), mix(p.v, b)
            else:
                p.a, p.b = f.fold(p.a, coin), f.fold(p.b, coin)
            L, lo = p.L[p.i - 2], int(p.i < 5)
            p.a, p.b = f.blocks(p.a, L), f.blocks(p.b, L)
            if p.i == 5:
                p.a, p.b = np.concatenate([p.first.pop(0)[None, None], p.a]), np.concatenate([p.pv[None, None], p.b])
            g = gram(p.a, p.b, *f.tail)
            vals = [g[k, k] for k in range(L - lo)] + [f.quad(lo, g, z) for z in range(L + 1, 2 * L + 1 - lo)]
        return f.write(np.array([x ^ p.first.pop(0) for x in vals]).reshape(-1, 4))


class Verifier:
    """V1 if first, on its draws, and else V2, on the values that the prover sends. pad is pu or pv."""

    def __init__(s, f, table, lin, rel, first, wt, pad=None): s.f, s.t, s.lin, s.rel, s.first, s.wt, s.pad, s.L, s.i = f, table, lin, rel, first, wt, pad, sizes(len(rel)), 0

    def level(s, values, point=None):
        """The values of the next level, and the point that folds the level before."""
        f, s.i = s.f, s.i + 1
        if s.i == 1:
            s.sh = np.concatenate([mix(np.ascontiguousarray(s.lin.T), s.wt), values])
            return
        claim = f.at(1, s.sh, point)
        if s.i == 2:
            s.bar = mix(s.t, f.lag(1, 16, whole(point)))
            s.bar = vmul(s.wt[s.rel], s.bar, *f.tail) if s.first else s.bar
        else:
            s.bar = f.fold(s.bar, point)
        L, lo = s.L[s.i - 2], int(s.i < 5)
        s.bar = f.blocks(s.bar, L)
        s.sh = np.concatenate([values[:L - lo], (claim ^ total(values[1 - lo:L - lo]))[None], values[L - lo:]])

    def finish(s, z): return s.f.at(0, np.concatenate([s.pad[None], s.bar[:, 0]]), z), s.f.at(0, s.sh, z)

    def alone(s, draws, points):
        """V1 reads its stream: all levels and the final pair."""
        draws = list(draws)
        for i, c in enumerate(counts(len(s.rel))):
            if i == 4:
                s.pad = draws.pop(0)
            s.level(np.array(draws[:c]).reshape(-1, 4), points[i - 1] if i else None)
            del draws[:c]
        return s.finish(points[4])


def passes(f, one, two): return bool((f.mul(one[0], two[0]) == one[1] ^ two[1]).all())
