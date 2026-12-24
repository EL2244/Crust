"""Parts of helped_adders_inputs.py: the ring, the field of bits, the rows of parameters and the layout of a batch."""
import ast
from functools import cache
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _fips204 as fips
from _inputs_kit import *

Q, G1, G2 = fips.Q, fips.G1, fips.G2
G, I8, I16 = 2 * G2, pow(8, -1, Q), pow(16, -1, Q)
SRC = {"__name__": "rows"}      # matrices, chains, carry-ins, margins and the embedding are those of gyre_helped_adders.py
exec(compile(ast.Module([x for x in ast.parse((Path(__file__).parent / "gyre_helped_adders.py").read_text()).body
                         if isinstance(x, (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef)) or isinstance(x, ast.Assign) and "SHORT" not in ast.dump(x.targets[0]) and "places" not in ast.dump(x.targets[0])], []), "rows", "exec"), SRC)
E = SRC["Field"](5, 0b100101)
MUL = np.array([[E.mul(a, b) for b in range(32)] for a in range(32)], np.uint8)
IN = np.array([E.image[v & 1, v >> 1 & 1, v >> 2] for v in range(8)], np.uint8)
OUT = np.array([sum(b << i for i, b in enumerate(E.out(z))) for z in range(32)], np.uint8)
TR = np.array([E.trace(z) for z in range(32)], np.uint8)
OFF = [t for t in range(1, 32) if not TR[MUL[t, IN]].any()][:2]      # their traces vanish exactly on the image
ZERO, D2 = np.flatnonzero(TR == 0).astype(np.uint8), 4               # the second lock lies in GF(32^4) = GF(32)[Y]/(Y^4 + Y + c)


def gen(*a): return np.random.Generator(np.random.PCG64(int.from_bytes(flow(16, *a), "little")))
def raw(n, *a): return np.frombuffer(hashlib.shake_256(flow(32, *a)).digest(n), np.uint8)
def els(n, *a): return raw(n, *a) & 31
def words(n, *a): return np.frombuffer(raw(4 * n, *a), "<u4").astype(np.int64)
def vals(n, *a): return (words(n, *a) & (1 << 23) - 1) % Q       # 23 bits for a value; the toy reduces where the design draws again
def xsum(X, axis=0): return np.bitwise_xor.reduce(X, axis)
def inv(x): return pow(int(x), -1, Q)
def mix(w, X): return (np.asarray(w, np.int64).reshape((-1,) + (1,) * (np.ndim(X) - 1)) * np.asarray(X) % Q).sum(0) % Q
def mixe(w, X): return xsum(np.stack([MUL[a][x] for a, x in zip(w, X)]))
def planes(v, n): return (np.asarray(v)[None] >> np.arange(n).reshape((n,) + (1,) * np.ndim(v))) & 1
def lanes(b): return (b[..., 0] | b[..., 1] << 1 | b[..., 2] << 2).astype(np.uint8)      # three bits on the last axis
def unlane(x): return np.stack([x & 1, x >> 1 & 1, x >> 2 & 1], -1).astype(np.int64)
def number(b): return sum(b[i].astype(np.int64) << i for i in range(len(b)))
def pack5(b): return number(np.append(np.ravel(b), [0] * (-np.size(b) % 5)).astype(np.int64).reshape(-1, 5).T).astype(np.uint8)
def bits5(x, *shape): return planes(x.astype(np.int64), 5).T.ravel()[:int(np.prod(shape))].reshape(shape)
def sized(x, n, top): return isinstance(x, np.ndarray) and x.shape == (n if isinstance(n, tuple) else (n,)) and x.dtype != object and bool(((0 <= x) & (x < top)).all())


@cache
def lag(xs, z=0):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            w = w * (z - b) * inv(a - b) % Q if b != a else w
        out.append(w)
    return out


@cache
def lage(xs, z=0):
    out = []
    for a in xs:
        w = 1
        for b in xs:
            w = E.mul(w, E.mul(z ^ b, E.inv(a ^ b))) if b != a else w
        out.append(w)
    return out


def at(js): return tuple(j + 1 for j in js)
def value(rows, js, kind): return (mix(lag(at(js)), rows) if kind == "q" else mixe(lage(at(js)), rows))
def fits(rows, js, h, kind): return all(((mix(lag(at(js[:h + 1]), j + 1), rows[:h + 1]) if kind == "q" else mixe(lage(at(js[:h + 1]), j + 1), rows[:h + 1])) == rows[i]).all() for i, j in enumerate(js) if i > h)


def kmul(a, b, c=[]):
    """Products in GF(32^4), on the last axis."""
    if not c:      # the least c for which Y^4 + Y + c has no factor of degree one or two
        sq = [(u, v) for u in range(32) for v in range(32)]
        c.append(next(t for t in range(1, 32) if all(E.power(x, 4) ^ x ^ t for x in range(32)) and
                      not any(E.mul(u, v) == t and E.mul(s, u ^ v) == 1 and u ^ v == E.mul(s, s) for s in range(1, 32) for u, v in sq)))
    p = [xsum(np.stack([MUL[a[..., i], b[..., k - i]] for i in range(D2) if 0 <= k - i < D2])) for k in range(2 * D2 - 1)]
    for k in range(2 * D2 - 2, D2 - 1, -1):
        p[k - 3], p[k - 4] = p[k - 3] ^ p[k], p[k - 4] ^ MUL[c[0]][p[k]]
    return np.stack(p[:D2], -1)


def kdot(key, w): return xsum(kmul(key, np.append(np.ravel(w), np.zeros(key.size - np.size(w), np.uint8)).reshape(key.shape)))


class Ring:
    """ML-DSA-65 at n = 256, where OpenSSL verifies, or a small ring with the same modulus and rounding."""

    def __init__(r, n, k, l, tau, omega):
        r.n, r.k, r.l, r.tau, r.omega, r.beta, r.ny, r.nw = n, k, l, tau, omega, 4 * tau, n * l, n * k
        z = pow(1753, 256 // n, Q)
        r.F = fips.ntt(np.eye(n, dtype=np.int64)) if n == 256 else np.array([[pow(z, (2 * j + 1) * i, Q) for j in range(n)] for i in range(n)])
        r.B = fips.intt(np.eye(n, dtype=np.int64)) if n == 256 else np.array([[pow(z, -(2 * j + 1) * i, Q) * inv(n) % Q for i in range(n)] for j in range(n)])

    @cache
    def A(r, rho): return fips.expand_a(rho) if r.n == 256 else vals(r.k * r.l * r.n, rho).reshape(r.k, r.l, r.n)
    def fwd(r, v): return np.asarray(v).reshape(v.shape[:-1] + (-1, r.n)) % Q @ r.F % Q
    def back(r, v): return (v % Q @ r.B % Q).reshape(v.shape[:-2] + (-1,))
    def times(r, rho, v): return r.back((r.A(rho) * r.fwd(v)[..., None, :, :] % Q).sum(-2))
    def adjoint(r, rho, u): return (((u.reshape(u.shape[:-1] + (r.k, 1, r.n)) @ r.B.T % Q) * r.A(rho) % Q).sum(-3) % Q @ r.F.T % Q).reshape(u.shape[:-1] + (-1,))
    def by(r, c, v): return r.back(r.fwd(v) * r.fwd(c) % Q)
    def over(r, y, c): return r.back(r.fwd(y) * np.array([pow(int(x), Q - 2, Q) for x in r.fwd(c)[0]]) % Q)
    def slots(r, psi, psi2): return np.concatenate([r.fwd(psi), r.fwd(psi2)], -2)
    def pk(r, rho, t): return fips.pk_encode(rho, fips.power2round(t)[0])
    def hash(r, rho, t, msg, w1): return fips.challenge(fips.message_rep(r.pk(rho, t), msg), w1)

    def ball(r, ct):
        if r.n == 256:
            return fips.sample_in_ball(ct)
        g, c = gen(ct), np.zeros(r.n, np.int64)
        c[g.choice(r.n, r.tau, replace=False)] = g.choice([-1, 1], r.tau)
        return c

    def approx(r, rho, t, c, z): return (r.times(rho, z) - r.by(c, fips.power2round(t)[0] << fips.D)) % Q

    def verify(r, rho, t, msg, ct, z, hint):
        if np.abs(z).max() >= G1 - r.beta or hint.sum() > r.omega:
            return False
        if r.n == 256:
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(r.pk(rho, t)).verify(fips.sig_encode(ct, z, hint.reshape(6, 256)), msg) is None
            except InvalidSignature:
                return False
        w = r.approx(rho, t, r.ball(ct), z)
        hi = fips.high_bits(w)
        return r.hash(rho, t, msg, np.where(hint, (hi + np.where(fips.centre(w - hi * G) > 0, 1, -1)) % 16, hi)) == ct


FULL, SMALL = Ring(256, 6, 5, 49, 55), Ring(8, 2, 1, 3, 4)
OWN = {(3, 1): [(1, 0), (0, 1), (1, 1)], (5, 1): [(1, 0), (0, 1), (1, 1)], (5, 2): [(1, 0), (0, 1), (1, 1), (1, -1)], (7, 2): [(1, 0), (0, 1), (1, 1), (1, -1)],
       (7, 3): [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2)]}      # columns for small committees, which only the toy admits
TABLE1 = {k[0][:2] + (f,): k for cell in SRC["CELL"].values() for f, k in zip(("plain", "reuse"), cell)}


class Row:
    """All that a party forms from M, h and the form of its key."""

    def __init__(w, M, h, form, ring):
        key, w.b, w.b2, w.W, w.W2 = TABLE1.get((M, h, form)) or ((M, h, 2), 19, 17, 144, 3)
        cols = SRC["MATRIX"].get(key) or [(c, 1) for c in OWN[M, h]]
        w.M, w.h, w.n1, w.k, w.ring = M, h, h + 1, key[2], ring
        dealers, w.steps, w.outs = SRC["chain"](cols, w.k)
        w.E = np.array(dealers).T
        short = [(-v + (1 << 21)) % (1 << 22) - (1 << 21) for v in SRC["run"](w.steps, w.outs, [0] * len(dealers), 22)]
        m, m2 = ([SRC["margins"](list(map(int, r)), 1 << 23 - b, x) for r in w.E] for b, x in ((w.b, 0), (w.b2, 1)))
        w.carry, w.add2 = SRC["carries"](w.steps, w.outs, [x[2] + s for x, s in zip(m, short)]), np.array([x[2] + s for x, s in zip(m2, short)])
        w.R0, w.R2 = h * (w.W - 1) + 287, h * (w.W2 - 1) + 17
        w.c0, w.c2 = (w.R0 + 7 * w.n1 // 8) // 2, (w.R2 + 15 * w.n1 // 16) // 2
        w.cols = [-(-n // (3 * w.k)) for n in (ring.ny, ring.nw)]      # wires of three dealings, for each attempt
        w.lo, w.up, w.lo2, w.up2 = (np.array([x[i] for x in y])[np.arange(n) % w.k] for y, n in ((m, ring.ny), (m2, ring.nw)) for i in (3, 4))
        w.wt, w.wt2 = (np.array([1 << i for i in range(v.bit_length() - 1)] + [v - (1 << v.bit_length() - 1)] * (v & v - 1 > 0), np.int64) for v in (w.W, w.W2))
        w.keylen = -(-4 * w.k * w.cols[1] // D2)

    def flat(w, x): return np.moveaxis(x, 0, -1).reshape(x.shape[1], x[:, 0:1].size if x.shape[1] else 3 * w.k * x.shape[2])      # (row, attempt, wire, lane) to (attempt, output)
    def grid(w, v, side): return np.moveaxis(np.pad(v, ((0, 0), (0, 3 * w.k * w.cols[side] - v.shape[1]))).reshape(len(v), w.cols[side], 3, w.k), -1, 0)

    def low(w, psi2, w1, ct0):
        v, bt = psi2 + w1 - 8 * G, w.ring.beta
        hi, lo = v // 16 + w.c2, -((15 * w.n1 - v) // 16) - (w.R2 - w.c2)
        return bool((w.lo2 + 16 * bt <= psi2).all() and (psi2 < Q - w.up2 - 16 * bt).all() and max(np.abs(hi).max(), np.abs(lo).max()) < G2 - bt and ((hi + ct0 > G2) | (lo + ct0 <= -G2)).sum() <= w.ring.omega)

    def window(w):
        bt = w.ring.beta
        B = G1 - bt - 1
        return np.maximum(w.lo + 8 * bt, 8 * (G + w.R0 - w.c0 - B) + 7 * w.n1), np.minimum(Q - w.up - 8 * bt, 8 * (G - w.c0 + B) - 6)

    def high(w, psi): return bool((w.window()[0] <= psi).all() and (psi < w.window()[1]).all())


def pieces(v, wt):
    """Bits with these weights whose sum is v: powers of two, and one more weight at the end where the width is no power of two."""
    if not len(wt) or wt[-1] == 1 << len(wt) - 1:
        return planes(v, len(wt))
    last = (v >= 1 << len(wt) - 1).astype(np.int64)
    return np.concatenate([planes(v - last * wt[-1], len(wt) - 1), last[None]])


row = cache(Row)
