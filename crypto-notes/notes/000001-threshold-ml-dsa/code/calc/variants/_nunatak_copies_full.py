"""Parts of nunatak_copies_full.py: the proof of five levels over F_q[x]/(x^11 - 2) (specs/nunatak.md, section 5), parties at the sizes of ML-DSA-65, a solver, and a signer for OpenSSL's verifier."""
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _fips204 as fips
from _nunatak_copies_plays import *

E, N1, N2, PR = 11, 1280, 1536, (3, 4, 4)
TURN = (np.arange(E)[None] - np.arange(E)[:, None]) % E
WRAP = np.where(np.arange(E)[None] < np.arange(E)[:, None], 2, 1)
FOLD = np.array([[(i + j) % E == k and 1 + (i + j >= E) for k in range(E)] for i in range(E) for j in range(E)], np.int64)


def pack23(v): return np.packbits((np.asarray(v)[:, None] >> np.arange(23) & 1).astype(np.uint8).ravel(), bitorder="little").tobytes()
def raw23(b): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little")[:8 * len(b) // 23 * 23].reshape(-1, 23).astype(np.int64) @ (1 << np.arange(23))
def pack24(v): return np.ascontiguousarray(v, "<u4").reshape(-1, 1).view(np.uint8)[:, :3].tobytes()
def raw24(b): return np.frombuffer(b, np.uint8).reshape(-1, 3).astype(np.int64) @ (1 << 8 * np.arange(3))
def mat(z): return z[..., TURN] * WRAP % Q      # a @ mat(z) is the product of a and z
def mul(a, b): return np.einsum("...i,...ij->...j", a, mat(b)) % Q
def dots(U, V): return (U.transpose(0, 2, 1) @ V % Q).reshape(-1, E * E) @ FOLD % Q
def ext(lo, hi, to): return np.array([lag(tuple(range(lo, hi + 1)), c) for c in to])
def blocks(x, L): return np.pad(x, ((0, -len(x) % L), (0, 0))).reshape(L, -1, E)


def cut(m):
    """Algorithm C1."""
    out = []
    for i in range(2, 6):
        out.append(next(L for L in range(1, m + 2) if L ** (6 - i) >= m))
        m = -(-m // out[-1])
    return out


NS = [PR[p] * (4 * (N1 + N2) if p == 0 else N1 + N2) // 16 for p in range(3)]
CUT = [cut(m) for m in NS]
SENT = [[list(range(17, 32))] + [[c for c in range(1, 2 * L) if c != L] for L in x[:3]] + [[c for c in range(2 * x[3] + 1) if c != x[3]]] for x in CUT]


@lru_cache(None)
def basis(lo, hi):
    rows = []
    for a in range(lo, hi + 1):
        c = [1]
        for b in range(lo, hi + 1):
            c = c if b == a else [(x - b * y) * inv(a - b) % Q for x, y in zip([0] + c, c + [0])]
        rows.append(c)
    return np.array(rows, np.int64)


def lage(lo, hi, z):
    """The Lagrange weights of the nodes lo to hi at the element z."""
    pw, m = [np.eye(E, dtype=np.int64)[0]], mat(z)
    for _ in range(hi - lo):
        pw.append(pw[-1] @ m % Q)
    return basis(lo, hi) @ np.array(pw) % Q


def value(lo, g, z): return mul(lage(lo, lo + len(g) - 1, z), g).sum(0) % Q
def fold(X, z): return np.einsum("lbi,lij->bj", X, mat(lage(1, len(X), z))) % Q
def weigh(sid, dg, p): return vals(b"chain", E * NS[p] // PR[p], sid, dg[0]).reshape(-1, E)
def coin(sid, dg, i): return vals(b"chain", E, sid, dg[:i + 1])      # it reads the digests 0 to i, which fix the coins before it
def parts(x, p): return np.split(x, np.cumsum([len(c) for c in SENT[p]])[:-1])


def final(p, sid, dg, vec, lin, mask, shares, first):
    """Algorithms C2 to C6 at a verifier: its factor and its share at the last point, and this point."""
    wt, z = weigh(sid, dg, p), coin(sid, dg, 1)
    cl, X = value(1, np.concatenate([-(lin.reshape(16, -1) % Q @ wt) % Q, shares[0]]), z), vec.reshape(16, -1).T @ lage(1, 16, z) % Q
    X = mul(X, wt.repeat(PR[p], 0)) if first else X
    for i, L in enumerate(CUT[p][:3], 2):
        z = coin(sid, dg, i)
        cl, X = value(1, np.insert(shares[i - 1], L - 1, (cl - shares[i - 1][:L - 1].sum(0)) % Q, 0), z), fold(blocks(X, L), z)
    L, z = CUT[p][3], coin(sid, dg, 5)
    return np.stack([value(0, np.concatenate([mask, blocks(X, L)[:, 0]]), z), value(0, np.insert(shares[4], L, (cl - shares[4][1:L].sum(0)) % Q, 0), z), z])


@lru_cache(4)
def matrix(rho): return fips.expand_a(rho)
def times(rho, v): return fips.intt(fips.mat(matrix(rho), fips.ntt(v.reshape(5, 256)))).ravel()
def stock(rho, s): return (times(rho, s[:N1]) + s[N1:]) % Q


class Full(Node):
    """The steps of Node on 2,816 values in 23 bits, with proofs of five levels. Digests keep their 32 bytes, the mask of the first verifier comes first in its stream, and coins are not tested against the nodes."""
    n, nt, DG, FIN = N1 + N2, N2, 6 * 32, 9 * E
    pack, raw, image = staticmethod(pack23), staticmethod(raw23), staticmethod(stock)

    def span(s, count): return 23 * count // 8
    def levels(s, p): return 3 * E * sum(map(len, SENT[p]))
    def mask(s, p): return vals(s.K[s.second(p)], E, s.sid, "proof", p)[None]

    def streams(s, p):
        x = vals(s.K[s.first(p)], E + s.levels(p) // 3, s.sid, "proof", p).reshape(-1, E)
        return x[:1], parts(x[1:], p)

    def chain(s, p, st, M): return [digest(s.salt(p), s.sid, p, i, x) for i, x in enumerate([st] + [bytes(y) for y in parts(np.frombuffer(M, np.uint8).reshape(-1, 3 * E), p)])]

    def prove(s, p, st):
        salt, (pu, a), M = s.salt(p), s.streams(p), []
        dg = [digest(salt, s.sid, p, 0, st)]

        def send(G):
            M.append(pack24((G - a[len(M)]) % Q))
            dg.append(digest(salt, s.sid, p, len(M), M[-1]))
            return coin(s.sid, dg, len(M))
        wt, u, v, X = weigh(s.sid, dg, p), s.u(p).reshape(16, -1), s.v(p).reshape(16, -1), ext(1, 16, SENT[p][0])
        z = send(((X @ u % Q) * (X @ v % Q) % Q).reshape(15, -1, PR[p]).sum(2) % Q @ wt % Q)
        U, V = mul(u.T @ lage(1, 16, z) % Q, wt.repeat(PR[p], 0)), v.T @ lage(1, 16, z) % Q
        for L, to in zip(CUT[p][:3], SENT[p][1:]):
            U, V, X = blocks(U, L), blocks(V, L), ext(1, L, to)
            z = send(dots(np.tensordot(X, U, 1) % Q, np.tensordot(X, V, 1) % Q))
            U, V = fold(U, z), fold(V, z)
        L = CUT[p][3]
        X = ext(0, L, SENT[p][4])
        send(mul(X @ np.concatenate([pu, blocks(U, L)[:, 0]]) % Q, X @ np.concatenate([s.mask(p), blocks(V, L)[:, 0]]) % Q))
        return b"".join(M), b"".join(dg)

    def as_first(s, p, dg):
        s.dg[p] = [dg[i:i + 32] for i in range(0, s.DG, 32)]
        s.fin[p] = final(p, s.sid, s.dg[p], s.u(p), -s.o1 if p == 0 else -s.s[s.first(p)], *s.streams(p), True)
        return pack24(s.fin[p])

    def as_second(s, p, st, M, copy):
        s.dg[p] = s.chain(p, st, M)
        s.fin[p] = final(p, s.sid, s.dg[p], s.v(p), -s.read(st), s.mask(p), parts(s.read(M, raw24).reshape(-1, E), p), False)
        return pack24(s.fin[p])

    def test(s, p, b):
        a, f, role = s.read(b, raw24).reshape(3, E), s.fin[p], "D E1 E2".split()[s.roles.index(s.me)]
        s.need(last_point=(a[2] == f[2]).all(), **{"test %d at %s" % (p, role): (mul(a[0], f[0]) == (a[1] + f[1]) % Q).all()})


def back(k, level, sid, dg, wt=None):
    """Rows over F_q on the table of proof 2, for the sum with factors k of the entries of a vector as it enters this level."""
    size = [NS[2]]
    for L in CUT[2]:
        size.append(-(-size[-1] // L))
    for i in range(level, 2, -1):
        k = np.einsum("bi,lij->lbj", k[:size[i - 2]], mat(lage(1, CUT[2][i - 3], coin(sid, dg, i - 1)))).reshape(-1, E) % Q
    k = k[:NS[2]] if wt is None else mul(k[:NS[2]], wt.repeat(PR[2], 0))
    return (k @ mat(lage(1, 16, coin(sid, dg, 1))).transpose(1, 0, 2).reshape(E, -1) % Q).reshape(-1, 16, E).transpose(2, 1, 0).reshape(E, -1)


def centred(x):
    x -= Q * np.rint(x / Q)
    return x


def invert(a):
    n = len(a)
    m = np.concatenate([a % Q, np.eye(n, dtype=np.int64)], 1)
    for i in range(n):
        p = np.flatnonzero(m[i:, i])
        if not len(p):
            return None
        m[[i, i + p[0]]] = m[[i + p[0], i]]
        m[i] = m[i] * inv(m[i, i]) % Q
        f = m[:, i].copy()
        f[i] = 0
        m = (m - f[:, None] * m[i]) % Q
    return m[:, n:]


def solve(m, B=256):
    """The solution modulo q of n equations in n unknowns, with the right sides in the last column, or None if a block of pivots is singular.
    Entries are centred integers in doubles, and a sum of B products stays below 2^53, so each step is exact. m is overwritten."""
    n = len(m)
    for a in range(0, n, B):
        b = min(a + B, n)
        p = invert(m[a:b, a:b].astype(np.int64))
        if p is None:
            return None
        m[a:b, b:] = centred(centred(p.astype(float)) @ m[a:b, b:])
        for c in range(b, n, 512):
            m[c:c + 512, b:] = centred(m[c:c + 512, b:] - m[c:c + 512, a:b] @ m[a:b, b:])
    x = np.zeros(n, np.int64)
    for a in reversed(range(0, n, B)):
        b = min(a + B, n)
        x[a:b] = (m[a:b, n].astype(np.int64) - (m[a:b, b:n].astype(np.int64) * x[b:] % Q).sum(1)) % Q
    return x


def forges(rho, t, s, rng, msg=b"never approved"):
    """True if s signs a new message under the public key, for OpenSSL's verifier."""
    s, (t1, t0) = fips.centre(s), fips.power2round(t)
    pk, by = fips.pk_encode(rho, t1), lambda c, v: fips.centre(fips.intt(fips.ntt(c) * fips.ntt(v.reshape(-1, 256)) % Q).ravel())
    for _ in range(200):
        y = rng.integers(1 - fips.G1, fips.G1 + 1, N1)
        w = times(rho, y)
        ct = fips.challenge(fips.message_rep(pk, msg), fips.high_bits(w))
        c = fips.sample_in_ball(ct)
        z, r, e = y + by(c, s[:N1]), (w - by(c, s[N1:])) % Q, by(c, t0)
        h = fips.high_bits(r + e) != fips.high_bits(r)
        if np.abs(z).max() < fips.G1 - fips.BETA and np.abs(fips.centre(r - 2 * fips.G2 * fips.high_bits(r))).max() < fips.G2 - fips.BETA and np.abs(e).max() < fips.G2 and h.sum() <= fips.OMEGA:
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(fips.sig_encode(ct, z, h.reshape(6, 256)), msg) is None
            except InvalidSignature:
                return False
    return False
