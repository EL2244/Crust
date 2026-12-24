"""Rows, prover, verifier and proof code over Z[X]/(X^128+1), on the integer kernels of the field-challenge proof."""

import ctypes as C, hashlib, os
from fractions import Fraction as Fr
from math import prod, pi, sqrt, exp
import numpy as np, mpmath as mp
from sets import d, G_TERMS, hint_law

mp.mp.prec = 400
lib = C.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'integer_core.so'))
ptr = lambda a: a.ctypes.data_as(C.c_void_p)
lib.tabs(
    *[
        ptr(t)
        for t in [
            np.array([int(mp.nint(mp.mpf(2) ** (31 - mp.mpf(i) / s))) for i in range(256)], np.uint64)
            for s in (256, 65536)
        ]
    ]
)
OFF = set()  # names of the rules that are switched off
STAT = dict(products=0, passes=0, kept=0, clips=0)


def enc(x):
    if isinstance(x, np.ndarray):
        t, b = b'a', repr(x.shape).encode() + (
            x.astype('<i8').tobytes() if x.dtype != object else repr(x.tolist()).encode()
        )
    elif isinstance(x, (list, tuple)):
        t, b = b'l', b''.join(map(enc, x))
    elif isinstance(x, bytes):
        t, b = b'b', x
    else:
        t, b = b's', repr(x).encode()
    return t + len(b).to_bytes(4, 'little') + b


def H(dom, *x, n=32):
    return hashlib.shake_256(enc((dom, x))).digest(n)


def mv(a, b):
    a, b = np.ascontiguousarray(a, np.int64), np.ascontiguousarray(b, np.int64)
    o = np.empty((a.shape[0], d), np.int64)
    lib.mv(ptr(o), ptr(a), ptr(b), a.shape[0], a.shape[1], d)
    STAT['products'] += a.shape[0] * a.shape[1]
    return o


mul = lambda x, rows: mv(rows[:, None, :], x[None])  # x times each row
shift = lambda x, i: np.concatenate([-x[..., d - i :], x[..., : d - i]], -1)
gmul = lambda x: sum(c * shift(x, i) for i, c in G_TERMS)
conj = lambda x: np.concatenate([x[..., :1], -x[..., :0:-1]], -1)
gbar = lambda x: conj(gmul(conj(x)))
omul = lambda x, y: sum(int(c) * shift(y, i) for i, c in enumerate(x) if c)


def gauss(shape, s):
    s2, o = Fr(str(s)) ** 2, np.empty(shape, np.int64)
    lib.dg(ptr(o), o.size, C.c_uint64(s2.numerator), C.c_uint64(s2.denominator))
    return o


def bits(n):
    o = np.empty(n, np.uint64)
    lib.rnd(ptr(o), n)
    return o


def below(q, shape):
    n, mask, out = prod(shape), (1 << (q - 1).bit_length()) - 1, np.empty(0, np.int64)
    while out.size < n:
        r = (bits(n // 2 + 64).view(np.uint32) & mask).astype(np.int64)
        out = np.concatenate([out, r[r < q]])
    return out[:n].reshape(shape)


# the field R/gR: g * GADJ = N, and phi evaluates at the common root of g and X^d + 1
ONE = np.array([1] + [0] * (d - 1), object)
GADJ, _x = ONE, gmul(ONE)
for _j in range(7):
    _c = np.array([-v if (i >> _j) & 1 else v for i, v in enumerate(_x)], object)
    GADJ, _x = omul(_c, GADJ), omul(_c, _x)
N = int(_x[0])
POW = np.array([shift(GADJ, i)[0] * pow(int(GADJ[0]), -1, N) % N for i in range(d)], object)
LIMB = np.array([[(int(p) >> 24 * j) & 0xFFFFFF for j in range(6)] for p in POW], np.int64)
inv = lambda x: pow(x, -1, N)


def phi(x):
    if x.dtype == object:
        return int(x.dot(POW)) % N
    return sum(int(v) << 24 * j for j, v in enumerate(x @ LIMB)) % N


def rep(r):
    return (r * ONE - gmul((2 * r * GADJ + N) // (2 * N))).astype(np.int64)


def words(dom, *x, n=1):
    out, i = [], 0
    while len(out) < n:
        w = int.from_bytes(H(dom, i, *x, n=18), 'little') >> 5
        out += [w] if w < N else []
        i += 1
    return out


def post_row(q, ty, b, r):
    """From b mod q and r (None on a plain row): the posted row u, the value t^, and the word."""
    G = b % q if r is None else gmul(b % q) + rep(r)
    h = (2 * ty[0] * G + q) // (2 * q)
    return h % ty[0], G - q * (h // ty[0]), (None if r is None else -phi(h // ty[0]) % N)


def kernel(t, L, Dg, k=None):
    draw = k is None
    k = np.zeros(d, np.int64) if draw else np.ascontiguousarray(k)
    w, W = np.empty(4 * d, np.uint64), np.empty(4 * d, np.uint64)
    lib.ker(ptr(k), ptr(w), ptr(W), ptr(np.ascontiguousarray(t, np.int64)), ptr(L), ptr(Dg), d, int(draw))
    w, W, x, e = w.tobytes(), W.tobytes(), 1 << 512, -512
    for i in range(0, 32 * d, 32):  # mass of k, to 500 bits
        x = (x * int.from_bytes(w[i : i + 32], 'little') << 256) // int.from_bytes(W[i : i + 32], 'little')
        cut = max(x.bit_length() - 512, 0)
        x, e = x >> cut, e - 256 + cut
    return k, mp.ldexp(x, e)


def ldl(gram):
    L, Dg = np.zeros(d * d, np.int64), np.zeros(d, np.int64)
    lib.ldl(ptr(L), ptr(Dg), ptr(np.ascontiguousarray(gram, np.int64)), d)
    return L, Dg


def q40(parts):
    return (sum(v.astype(object) * ((w.numerator << 80) // w.denominator) for v, w in parts) >> 40).astype(np.int64)


def keep(x, ratio):
    """Bernoulli draw of min(1, exp(x) ratio) on 320 bits."""
    p = mp.exp(mp.mpf(x.numerator) / x.denominator) * ratio
    STAT['clips'] += p > 1
    return int.from_bytes(bits(5).tobytes(), 'little') < mp.ldexp(p, 320)


def err(b2):
    return 2 * sum(np.exp(-2 * pi**2 * j * j / b2) for j in (1, 2, 3))


class Coder:
    """Canonical big-integer asymmetric numeral code with 24-bit tables."""

    def __init__(s, lo, p):
        f = np.maximum((p / p.sum() * ((1 << 24) - len(p))).astype(np.int64), 0) + 1
        f[-lo] += (1 << 24) - f.sum()
        s.lo, s.f, s.c = lo, f.tolist(), np.concatenate([[0], np.cumsum(f)])
        s.bits = float(-(f / 2**24 * np.log2(f / 2**24)).sum())


def gcoder(s):
    r = int(8 * s) + 1
    return Coder(-r, np.exp(-np.arange(-r, r + 1) ** 2 / (2 * s * s)))


class System:
    """Fixed data of one set: types is the list of (type, is word row, is key row)."""

    def __init__(s, p, name, types, cap):
        s.p, s.name, s.types, s.cap, s.q = p, name, types, cap, p['q']
        s.word = np.array([t[1] for t in types])
        s.D, s.m = (np.array([[t[0][i]] for t in types], np.int64) for i in (0, 1))
        s.w0, s.wz = 1 / Fr(str(p['s0'])) ** 2, 1 / Fr(str(p['sz'])) ** 2
        s.plain = p.get('no_kernel')
        if not s.plain:
            s.K0 = ldl(q40([(gbar(gmul(ONE)), s.w0)]))
            b2 = s.K0[1] / 2.0**40
            s.M0 = mp.mpf(float(np.prod(np.sqrt(2 * pi / b2) * (1 + err(b2))) * exp(2 * d * 2**-16) * (1 + 2**-20)))
        hc = {t[0]: Coder(*hint_law(s.q, p['s0'], *t[0][:3])) for t in types}
        s.coders = [gcoder(p['s0'])] + [gcoder(p['sz'])] * p['n'] + [hc[t[0]] for t in types]
        # fixed proof length: entropy of the tables plus 16 bytes
        s.cap = cap or int(sum(d * c.bits for c in s.coders) / 8) + 16

    def lin(s, a, x1):
        P = mv(a, x1)
        P[s.word] = gmul(P[s.word])
        return P

    def h(s, a, that, x0, x1, xe):
        a, r = np.divmod(s.lin(a, x1) + xe - mul(x0, that), s.q)
        return s.m * a + (2 * s.m * r + s.q) // (2 * s.q)

    def hbar(s, a, u, z0, z1):
        """Numerator of m*hbar over q*D, and its rounding."""
        den = s.q * s.D.astype(object)
        num = s.m.astype(object) * (s.lin(a, z1).astype(object) * s.D - mul(z0, u).astype(object) * s.q)
        return num, den, (2 * num + den) // (2 * den)

    def rel(s, L, h):
        z = {i: -phi(h[i] // int(s.m[i, 0])) % N for i in np.flatnonzero(s.word)}
        return [sum(c * z[i] for i, c in row) % N for row in L]

    def challenge(s, lb, st, W, e):
        return words('c', s.name, lb, st, W.astype(np.int64), e)[0]

    def norms(s, a, u, z0, z1, hint):
        """Range and norm checks; returns h or None."""
        p, wrap = s.p, 'ranges' in OFF
        if (z0.shape, z1.shape, hint.shape, u.shape) != ((d,), (p['n'], d), (len(s.types), d), (len(s.types), d)):
            return None
        if (u < 0).any() or (u >= s.D).any():
            return None
        if not wrap and (abs(z0).max() > p['tau'] or abs(z1).max() > p['B'] * p['sz'] or (2 * abs(hint) > s.m).any()):
            return None
        num, den, h0 = s.hbar(a, u, z0, z1)
        h = h0 + hint
        F = h * den - num
        if wrap:  # q*f rounded to integers, squares summed in signed 64-bit words
            f2 = [Fr((int((r * r).sum()) + 2**63) % 2**64 - 2**63, s.q**2) for r in F // (s.m * s.D)]
        else:
            f2 = [Fr(int((r * r).sum()), int(x[0] * y[0]) ** 2) for r, x, y in zip(F, den, s.m.astype(object))]
        key = int((z1 * z1).sum()) * s.wz + sum(
            f / (Fr(str(t[0][3])) / 10**6) ** 2 for f, t in zip(f2, s.types) if t[2]
        )
        ok = int(z0 @ z0) <= Fr(str(p['tau'])) ** 2 and key <= Fr(str(p['B'])) ** 2
        return h if ok and all(t[2] or f <= (Fr(str(t[0][3])) / 10**4) ** 2 for f, t in zip(f2, s.types)) else None

    def verify(s, lb, st, a, u, L, U, pf):
        h = s.norms(a, u, *pf)
        if h is None:
            return False
        c = phi(pf[0])
        return c == s.challenge(lb, (st, L, U), h % s.m, [(x - c * y) % N for x, y in zip(s.rel(L, h), U)])

    def encode(s, pf):
        x = 1
        for row, c in zip(np.vstack([pf[0][None], pf[1], pf[2]]).tolist(), s.coders):
            for v in row:
                v -= c.lo
                if not 0 <= v < len(c.f):
                    return None
                a, b = divmod(x, c.f[v])
                x = (a << 24) + b + int(c.c[v])
        return x

    def decode(s, x):
        out = np.empty((len(s.coders), d), np.int64)
        for i in range(len(s.coders) - 1, -1, -1):
            c = s.coders[i]
            for j in range(d - 1, -1, -1):
                r = x & 0xFFFFFF
                v = int(c.c.searchsorted(r, 'right')) - 1
                x = (x >> 24) * c.f[v] + r - int(c.c[v])
                out[i, j] = v + c.lo
        return (out[0], out[1 : 1 + s.p['n']], out[1 + s.p['n'] :]) if x == 1 else None

    def prove(s, lb, st, a, u, that, L, U, sec, eps, coins):
        """Returns (proof or None, number of passes)."""
        p = s.p
        cls = {}
        for i, t in enumerate(s.types):
            cls.setdefault(t[0][2], []).append(i)
        blocks = [(sec, s.wz)] + [(eps[i], Fr(1, w * w)) for w, i in cls.items()]
        cs = [conj(b) for b, _ in blocks]
        aut = [ONE.astype(np.int64)] + [mv(b[None], c)[0] for (b, _), c in zip(blocks, cs)]
        ws = [s.w0] + [w for _, w in blocks]
        if not s.plain:
            K = ldl(q40([(gbar(gmul(x)), w) for x, w in zip(aut, ws)]))
            e = err(K[1] / 2.0**40)
            STAT['M'] = max(STAT.get('M', 0), float(np.prod((1 + e) / (1 - e))))
        aut = np.array(aut)
        for n in range(1, 2**13 + 1):
            lib.seed(H('pass', coins, n))
            STAT['passes'] += 1
            y0 = np.zeros(d, np.int64)
            while not s.plain:
                k, w = kernel(np.zeros(d, np.int64), *s.K0)
                y0 = gmul(k)
                if keep(-int(y0 @ y0) * s.w0 / 2, 1 / (w * s.M0)):
                    break
            y1, ye = gauss(sec.shape, p['sz']), np.empty_like(eps)
            for w, i in cls.items():
                ye[i] = gauss((len(i), d), w)
            h = s.h(a, that, y0, y1, ye)
            kap = ct = rep(s.challenge(lb, (st, L, U), h % s.m, s.rel(L, h)))
            if not s.plain:
                T = np.array([y0] + [mv(y[None], c)[0] for y, c in zip([y1] + [ye[i] for i in cls.values()], cs)])
                k, wf = kernel(q40(zip(gbar(T + mul(ct, aut)), ws)), *K)
                _, wr = kernel(q40(zip(gbar(T + mul(gmul(k), aut)), ws)), *K, -k)
                kap = ct + gmul(k)
                x = -sum(int(v) * w for v, w in zip((2 * T + mul(kap, aut)) @ kap, ws)) / 2
                if not keep(x, wr / (32 * wf)):
                    continue
            STAT['kept'] += 1
            z0, z1 = y0 + kap, y1 + mul(kap, sec)
            pf = z0, z1, (s.h(a, that, z0, z1, ye + mul(kap, eps)) - s.hbar(a, u, z0, z1)[2]).astype(np.int64)
            if s.norms(a, u, *pf) is None:
                continue
            if not s.plain:
                x = s.encode(pf)
                if x is None or x.bit_length() > 8 * s.cap:
                    continue
                STAT.setdefault('len', []).append(x.bit_length() / 8)
            return pf, n
        return None, n

    def forge_by_wrap(s, lb, st, a, u, L, U, mu, rng):
        """A keyless answer: fixes W, takes the challenge, then picks hints whose squared norms wrap below zero."""
        W = np.zeros(u.shape, np.int64)
        c = s.challenge(lb, (st, L, U), W, [0] * len(U))
        z0, z1 = rep(c), np.zeros((s.p['n'], d), np.int64)
        num, den, h0 = s.hbar(a, u, z0, z1)
        h = h0.copy()
        for i in range(len(h)):
            while True:
                r = rng.integers(-(2**31) // s.q, 2**31 // s.q + 1, d)
                h[i] = int(s.m[i, 0]) * (rep(-c * mu[i] % N) + gmul(r) if s.word[i] else r).astype(object)
                f = (h[i] * den[i] - num[i]) // int(s.m[i, 0] * s.D[i, 0])
                if int((f * f).sum()) % 2**64 >= 2**63:
                    break
        return z0, z1, (h - h0).astype(np.int64)
