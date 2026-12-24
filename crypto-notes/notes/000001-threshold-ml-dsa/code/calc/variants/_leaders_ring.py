"""Rings, ideal parts and the referee of the game for leaders_inputs_toy.py.

The same code runs at the size of ML-DSA-65 and at a small size with four coefficients. At the small size values are linear forms modulo q with a number behind each variable.
Bits and digits are held as residues. Party 0 holds all seeds of a set-up and gives the true values, which the ideal parts and the referee read.
"""
from functools import lru_cache
from types import SimpleNamespace as Box

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

import _fips204 as fips
import _inputs_kit as kit
import _ntt_layers as layers
from _inputs_kit import H, Lin, Net, flow

Q = kit.PRIME = fips.Q
G1, G2 = fips.G1, fips.G2
G, INV8 = 2 * G2, pow(8, -1, Q)
Y0 = 2 * G + 1 - G1
FULL, SMALL = Box(n=256, l=5, k=6, beta=196, omega=55, d=13), Box(n=4, l=1, k=2, beta=9000, omega=1, d=18)
ROOT = pow(1753, 64, Q)
V = np.array([[pow(ROOT, (2 * i + 1) * j, Q) for i in range(4)] for j in range(4)], object)
VI = np.array([[pow(ROOT, -(2 * i + 1) * j, Q) * pow(4, -1, Q) % Q for j in range(4)] for i in range(4)], object)


def ntt(a): return layers.ntt(a) if a.shape[-1] == 256 else (a @ V % Q).astype(a.dtype)
def intt(a): return layers.intt(a) if a.shape[-1] == 256 else (a @ VI % Q).astype(a.dtype)
def times(c, v): return intt(ntt(c % Q) * ntt(v % Q) % Q)
def mat(A, v): return intt(np.stack([sum(A[r, s] * h % Q for s, h in enumerate(ntt(v % Q))) % Q for r in range(len(A))]))
def slots(a, b): return np.concatenate([ntt(a % Q), ntt(b % Q)]).T
def index(x, u, arcs, b): return (((u - x) % arcs) << b) + (np.minimum(x + x // 1023, 2**23 - 1) >> 23 - b)
def rounded(idx, arcs, b): return (sum(idx) % (arcs << b)) >> b


def fmul(K, e):
    """Products in F_q[X]/(X^m - 2), slot by slot. One factor holds numbers."""
    m = K.shape[-1]
    return np.stack([sum(K[..., i] * (e[..., (r - i) % m] * (2 if i > r else 1) % Q) % Q for i in range(m)) % Q for r in range(m)], -1)


def rows(x, m):
    """A vector as elements with m coordinates, filled with zeros."""
    x = x.ravel()
    return np.concatenate([x, np.zeros(-len(x) % m, x.dtype)]).reshape(-1, m)


@lru_cache(None)
def weight(at, j, nodes):
    """The Lagrange weight of j at a point, by the letter of the list."""
    w = 1
    for l in nodes:
        if l != j:
            w = w * (at - l) * pow(j - l, -1, Q) % Q
    return w


def read(points, at=0): return sum(weight(at, j, tuple(points)) * x % Q for j, x in points.items()) % Q
def fits(points, f): return all((read(dict(list(points.items())[:f + 1]), j) == x).all() for j, x in points.items())


class World(Net):
    def __init__(n, seed=0, drop=(), size=SMALL):
        super().__init__(seed, drop)
        n.z, n.small, n.sym, n.m, n.val, n.seeds, n.keys, n.lifts, n.own, n.runs, n.log = size, size is SMALL, size is SMALL, size.l + size.k, {0: 1}, {}, {}, {}, set(), {}, []

    def draw(n, key, shape, mod, *label):
        count = int(np.prod(shape))
        x = (np.frombuffer(flow(8 * count, "stream", key, label), np.uint64) % np.uint64(mod)).astype(np.int64)
        if not n.sym or mod == 1:
            return x.reshape(shape)
        forms = n.stream(key, count, *label)
        for form, v in zip(forms, x):
            n.val.setdefault(next(iter(form.c)), int(v))
        return forms.reshape(shape)

    def named(n, x, key, *label):
        """Forms for numbers that are no linear function of streams. They are hidden while the key is."""
        if not n.sym:
            return x
        forms = n.stream(key, x.size, *label)
        n.val.update({next(iter(form.c)): int(v) % Q for form, v in zip(forms, x.flat)})
        return forms.reshape(x.shape)

    def ev(n, x):
        if x.dtype != object:
            return x % Q
        return np.array([sum(c * n.val[k] for k, c in y.c.items()) % Q if isinstance(y, Lin) else int(y) % Q for y in x.flat], np.int64).reshape(x.shape)

    def joint(n, *keys):
        out = H("joint", keys)
        n.rule(keys, out)
        return out

    def pairkey(n, name, a, b):
        """Ideal pair keys: the adversary knows one if it owns an end."""
        k = H("pair", name, sorted((a, b)))
        if {a, b} & n.own:
            n.tell(k)
        return k

    def product(n, K, x, keys, *label):
        """The tag key K on x: a form in x if the adversary can know K, and else a hidden value."""
        if n.sym and set(keys) <= n.close():
            return fmul(n.ev(K), x)
        return n.named(fmul(n.ev(K), n.ev(x)), H("product", label), *label)

    def fixes_on(n, forms):
        """The number of sums on the hidden variables of these forms that the view fixes."""
        known, (var, keyvars) = n.close(), (n.var, n.keyvars)
        aim = {k for y in forms.flat for k in y.c} & {v for (k, _, _), v in var.items() if k not in known}
        n.var, n.keyvars = {a: v for a, v in var.items() if v not in aim} | {(b"", "", v): v for v in keyvars}, list(aim)
        out = n.fixes()
        n.var, n.keyvars = var, keyvars
        return out

    def matrix(n, rho): return fips.expand_a(rho) if not n.small else np.frombuffer(flow(8 * n.z.k * n.z.l * 4, rho), np.uint64).reshape(n.z.k, n.z.l, 4).__mod__(np.uint64(Q)).astype(np.int64)
    def split(n, t): return (t - (t0 := fips.centre(t, 1 << n.z.d))) >> n.z.d, t0
    def public(n, rho, t): return fips.pk_encode(rho, n.split(t)[0]) if not n.small else rho + n.split(t)[0].tobytes()
    def mu(n, pk, Mp): return kit.hashlib.shake_256(kit.hashlib.shake_256(pk).digest(64) + Mp).digest(64)

    def ball(n, ct):
        if not n.small:
            return fips.sample_in_ball(ct)
        return np.eye(4, dtype=np.int64)[ct[0] % 4] * (1 - 2 * (ct[1] & 1))

    def challenge(n, pk, Mp, w1):
        ct = fips.challenge(n.mu(pk, Mp), w1 % 16)
        return ct, n.ball(ct)

    def verify(n, rho, t, ctx, msg, sig):
        """OpenSSL at full size, and the same equations at the small size."""
        ct, z, h = sig
        if h.shape != (n.z.k, n.z.n) or h.min() < 0 or h.max() > 1 or h.sum() > n.z.omega or abs(z).max() >= G1 - n.z.beta:
            return False
        if not n.small:
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(n.public(rho, t)).verify(fips.sig_encode(ct, z, h), msg, ctx or None) is None
            except Exception:
                return False
        r = (mat(n.matrix(rho), z) - times(n.ball(ct), n.split(t)[0] << n.z.d)).astype(np.int64) % Q
        top = fips.high_bits(r)
        w1 = np.where(h, (top + np.where(fips.centre(r - G * top) > 0, 1, -1)) % 16, top)
        return n.challenge(n.public(rho, t), formatted(ctx, msg), w1)[0] == ct

    def stock(n, key, c, w1, z):
        """Whether z is a pass of the stock signer under the true key, with this w1 and c."""
        A, s1, s2 = n.matrix(key.rho), key.s1, key.s2
        y, num = fips.centre(z - times(c, s1)), lambda x: np.asarray(x, np.int64) % Q
        w = num(mat(A, y))
        r = fips.centre(w - num(times(c, s2)) - G * w1)
        hints = fips.high_bits(num(mat(A, z) - times(c, n.split(key.t)[0] << n.z.d))) != w1
        return bool(abs(z).max() < G1 - n.z.beta and (fips.high_bits(w) == w1).all() and abs(r).max() < G2 - n.z.beta and hints.sum() <= n.z.omega and y.min() > -G1 and y.max() <= G1)


def formatted(ctx, msg): return bytes([0, len(ctx)]) + ctx + msg


def tests(n, p, t0):
    """(T1), (T2) and (T3) for a profile p."""
    b, lam, lamp = n.z.beta, (p["f"] + 1) * (8 * p["W"] - 1), (p["f"] + 1) * (16 * p["W2"] - 1)
    kap, kapp = -(-Q // 2**p["b"]), -(-Q // 2**p["b2"])
    t1 = lambda x: bool((x >= 16 * b + max(p["f"] * kapp - 1, lamp + 1)).all() and (x < Q - 16 * b - max(p["f"], 16)).all())
    t3 = lambda x: bool((x >= 8 * b + max(p["f"] * kap - 1, lam - 8183)).all() and (x < Q - 8 * b - p["f"]).all())

    def t2(x, w1, c, at=0):
        v, ct0 = x + w1[at:at + len(x)] % 16 - 8 * G, fips.centre(np.asarray(times(c, t0[at:at + len(x)]), np.int64))
        return int(((v // 16 + ct0 > G2) | (-((lamp - v) // 16) + ct0 <= -G2)).sum()) <= n.z.omega
    return t1, t2, t3


def modulo_nine(M):
    """The solution in [-4, 4] of equations modulo 9, whose right sides stand in the last column, or None while they lack rank modulo 3."""
    M, size = M % 9, M.shape[1] - 1
    for k in range(size):
        unit = np.nonzero(M[k:, k] % 3)[0]
        if not len(unit):
            return None
        M[[k, k + unit[0]]] = M[[k + unit[0], k]]
        M[k] = M[k] * pow(int(M[k, k]), -1, 9) % 9
        M = (M - np.outer(M[:, k] * (np.arange(len(M)) != k), M[k])) % 9
    return (M[:size, -1] + 4) % 9 - 4


NINTH = pow(9, -1, Q)


class Ninths:
    """Releases on a sum psi = xi + 8 c s1 + 8 delta s1 / 9 modulo q, for a known delta. The number xi + g - u is 0 modulo 8.
    Of the nine values of delta s1 modulo 9, only one fits this at most coefficients. Coefficients near a wrap are left out."""

    def __init__(s): s.rows, s.count = {}, 0

    def add(s, psi, g, u, delta):
        """Gives s1 once the equations fix it."""
        tries = np.array([(psi - 8 * r * NINTH) % Q for r in range(9)])
        fit = (tries + g - u) % 8 == 0
        sure = (fit.sum(0) == 1) & (np.minimum(tries, Q - tries).min(0) > 4000)
        turn = np.array([np.concatenate([-delta[len(delta) - i:], delta[:len(delta) - i]]) for i in range(len(delta))]).T
        for i in range(len(psi)):
            s.rows.setdefault(i, []).append(np.concatenate([turn, fit[:, i].argmax(0)[:, None]], 1)[sure[i]])
        s.count += 1
        got = [modulo_nine(np.concatenate(x)) for x in s.rows.values()]
        return None if any(x is None for x in got) else np.array(got)
