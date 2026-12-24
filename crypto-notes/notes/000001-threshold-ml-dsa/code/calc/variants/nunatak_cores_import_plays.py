"""Two plays on an import of Nunatak on cores (proofs/nunatak-cores-imports.md), at the sizes of ML-DSA-65.

Run:  python3 nunatak_cores_import_plays.py   (under a minute)

Play 1. Four holders, one cheater at point 1, coarse form. The links of the points 1 and 2 are swapped, so the cheater holds the string
of point 2 and the seeds of point 1, and the honest holders at 3 and 4 work with no trial. Batches are ideal: they give points of degree 1,
an arc g and a top W. Tags, Check, the tests on blocks, hints and nonce, and the release are those of the specification. The twin has right links.
Play 2. The same bit is turned in the stored s2 and t0 of an owner's secret key, and the tests of step 1 of the import on range, t0 and tr
are run on the result.
"""
import hashlib
import random
import numpy as np
from _fips204 import *

rng, rnd = np.random.default_rng(5), random.Random(5)
inv = lambda k: pow(k % Q, -1, Q)
mul = lambda c, v: intt(ntt(c) * ntt(v) % Q)
G, CELL = 2 * G2, (Q - 1) >> 10
KP, KM, KP2, KM2 = 33, 2, 129, 18          # ranges of Lemma 3 on cores at f = 1, b = 18 and b' = 16


def fmul(a, b):
    """Products in F_q[X]/(X^11 - 2), slot by slot, on arrays of shape (256, 11)."""
    out = np.zeros((256, 21), dtype=object)
    a, b = a.astype(object), b.astype(object)
    for i in range(11):
        out[:, i:i + 11] += a[:, i:i + 1] * b
    out[:, :10] += 2 * out[:, 11:]
    return (out[:, :11] % Q).astype(np.int64)


slots = lambda a, b: np.concatenate([ntt(a), ntt(b)]).T % Q
tag = lambda k, a, b: fmul(k, slots(a, b)).sum(0) % Q


def kmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
        if a >> 256:
            a ^= (1 << 256) | (1 << 10) | (1 << 5) | (1 << 2) | 1
    return r


def kpow(a, e):
    r = 1
    while e:
        r, a, e = (kmul(r, a) if e & 1 else r), kmul(a, a), e >> 1
    return r


Z = kpow(2, (2 ** 256 - 1) // 15)
ZB = [kpow(Z, b) for b in range(4)]
emb = lambda e: ZB[0] * (e & 1) ^ ZB[1] * (e >> 1 & 1) ^ ZB[2] * (e >> 2 & 1) ^ ZB[3] * (e >> 3 & 1)
EM = [[next(v for v in range(16) if emb(v) == kmul(emb(a), emb(b))) for b in range(16)] for a in range(16)]
EMN = np.array(EM)
einv = lambda a: EM[a].index(1)


def lag(pts, j, field):
    """The Lagrange weight at 0 of j among pts, modulo q or in GF(16)."""
    w = 1
    for i in pts:
        if i != j:
            w = w * i * inv(i - j) % Q if field == "q" else EM[w][EM[i][einv(i ^ j)]]
    return w


def bar(points):
    """24 elements of GF(2^256) from points in GF(16) of shape (4, 6, 256)."""
    out = []
    for row in points.reshape(24, 256):
        x = 0
        for b in range(4):
            x ^= kmul(ZB[b], int.from_bytes(np.packbits(row >> b & 1, bitorder="little").tobytes(), "little"))
        out.append(x)
    return out


unbar = lambda xs: np.array([np.unpackbits(np.frombuffer(x.to_bytes(32, "little"), np.uint8), bitorder="little") for x in xs], dtype=np.int64).reshape(4, 6, 256)
kdot = lambda k, w: __import__("functools").reduce(lambda s, p: s ^ kmul(*p), zip(k, w), 0)
line = lambda v: (lambda a: (lambda x: (v + a * x) % Q))(rng.integers(0, Q, v.shape))
kline = lambda vs: (lambda a: (lambda x: [v ^ kmul(c, emb(x)) for v, c in zip(vs, a)]))([rnd.getrandbits(256) for _ in vs])


def keygen():
    rho = rng.bytes(32)
    A = expand_a(rho)
    s1, s2 = rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
    t = (intt(mat(A, ntt(s1))) + s2) % Q
    return rho, A, s1, s2, t


def attempt(key, h, got, mu):
    """One attempt of the honest signer h beside the cheater at point 1, who holds the string of the point got. Returns what the cheater learns, or None."""
    P, S, t0 = (1, 3, 4), (1, h), power2round(key["t"])[1]
    xi, xi2, zeta = rng.integers(0, Q, (L, 256)), rng.integers(0, Q, (K, 256)), rng.integers(0, Q, 11)
    X, X2, ZE = line(xi), line(xi2), line(zeta)
    W, a = rng.integers(0, 2, (4, K, 256)), rng.integers(0, 16, (4, K, 256))
    WP, ZK = (lambda x: W ^ EMN[a, x]), kline([rnd.getrandbits(256)])
    J, u = rng.integers(0, 1 << 9, (K, 256)) * 2, rng.integers(0, 8, (2, L, 256))
    lift = xi + Q * ((xi < KP) & (rng.random(xi.shape) < .5)) - Q * ((xi >= Q - KM) & (rng.random(xi.shape) < .5))
    g = (u.sum(0) - lift) % 8
    Kh, Kb, sig = key["K"][h], key["Kb"][h], key["sig"][h]
    w, we = inv(got), einv(got)            # a point at 1 is (1 - 1/got) times the value plus 1/got times the point at got
    gam, game = lag(P, 1, "q") * (1 - w) % Q, EM[lag(P, 1, "e")][1 ^ we]
    # the batch: replies of the two loose places to h, where the cheater leaves out what it cannot form
    th = (sum(lag(P, i, "q") * (tag(Kh(i), X(i), X2(i)) - ZE(i)) for i in (3, 4)) + lag(P, 1, "q") * (tag(Kh(got) * w % Q, X(1), X2(1)) - ZE(1))) % Q
    thb = 0
    for i in P:
        k = Kb(i) if i > 1 else [kmul(emb(we), x) for x in Kb(got)]
        thb ^= kmul(emb(lag(P, i, "e")), kdot(k, bar(WP(i))) ^ ZK(i)[0])
    Lh, Lc, Eh, Ec = lag(S, h, "q"), lag(S, 1, "q"), lag(S, h, "e"), lag(S, 1, "e")
    # top
    seen = (EMN[Eh, WP(h)] ^ EMN[Ec, WP(1)]) & 1
    Ws = unbar([x ^ kmul(emb(game), y) for x, y in zip(bar(seen), bar(WP(1)))])
    w1 = (sum(Ws[e] << e for e in range(4)) + (J >> 6)) % 16
    c = np.array(sample_in_ball(challenge(mu, w1)))
    # block, with the tests of the signer
    full2 = (Lh * (X2(h) - 16 * mul(c, key["s2"](h))) + Lc * (X2(1) - 16 * mul(c, key["s2"](got) * w % Q))) % Q
    rep2 = (full2 - gam * X2(1)) % Q
    psi2 = (rep2 + 16 * CELL * J) % Q
    if ((psi2 < KP2 + 16 * BETA) | (psi2 >= Q - KM2 - 16 * BETA)).any():
        return None
    v = (psi2 + w1) // 16 - G2 + centre(mul(c, t0 % Q))
    if ((v <= -G2) | (v > G2)).sum() > OMEGA:
        return None
    # nonce and check
    full = (Lh * (X(h) + 8 * mul(c, key["s1"](h))) + Lc * (X(1) + 8 * mul(c, key["s1"](got) * w % Q))) % Q
    psi, ch = (full - gam * X(1)) % Q, ntt(c)[:, None]
    form = lambda p: (ch * p % Q).sum(0) % Q
    total = (Lc * (ZE(1) + form(sig(got) * w % Q)) + Lh * (ZE(h) + form(sig(h))) + th) % Q
    true = (total == tag(Kh(0), psi, rep2)).all() and kmul(emb(Ec), ZK(1)[0]) ^ kmul(emb(Eh), ZK(h)[0]) ^ thb == kdot(Kb(0), bar(Ws))
    assert true, "Check refuses"
    if ((psi < KP + 8 * BETA) | (psi >= Q - KM - 8 * BETA)).any():
        return None
    release = (8 * rng.integers(-4, 5, (L, 256)) + u[1]) % 256
    return c, full, (u[0] + release - g) % 8


def solve(c, r, m):
    """s with c s = r in Z_m[X]/(X^256 + 1), for m = 3 or 4, or None."""
    M = np.array([np.concatenate([-c[256 - k:], c[:256 - k]]) for k in range(256)]).T % m
    M = np.concatenate([M, r.T % m], axis=1)
    for k in range(256):
        p = next((i for i in range(k, 256) if np.gcd(M[i, k], m) == 1), None)
        if p is None:
            return None
        M[[k, p]] = M[[p, k]]
        M[k] = M[k] * pow(int(M[k, k]), -1, m) % m
        rows = np.nonzero(M[:, k])[0]
        rows = rows[rows != k]
        M[rows] = (M[rows] - M[rows, k:k + 1] * M[k]) % m
    return M[:, 256:].T


def read(h, full, n8):
    """c s1 modulo 4 (h = 3) or 3 (h = 4), and the polynomials with no place near a wrap."""
    if h == 3:
        return (full - n8) % 8 // 2, ((full > 500) & (full < Q - 500)).all(1)
    near = np.minimum.reduce([abs(full - k * Q // 3) for k in range(4)])
    d = (n8 - full) % 8
    return np.select([d == 0, (d == 5) | (d == 6), (d == 2) | (d == 3)], [0, 1, 2], 0), (near > 700).all(1)


def play1(got):
    rho, A, s1, s2, t = keygen()
    key = dict(t=t, s1=line(s1 % Q), s2=line(s2 % Q), K={}, Kb={}, sig={})
    for v in (3, 4):
        k = rng.integers(0, Q, (256, 11))
        key["K"][v], key["Kb"][v] = line(k), kline([rnd.getrandbits(256) for _ in range(24)])
        key["sig"][v] = line(fmul(k, slots(8 * s1, -16 * s2)))
    mu, parts, counts = message_rep(pk_encode(rho, power2round(t)[0]), b"one message"), {}, [0, 0]
    for h, m in ((3, 4), (4, 3)):
        known, have = np.zeros((L, 256), dtype=np.int64), np.zeros(L, dtype=bool)
        while not have.all():
            out = attempt(key, h, got, mu)
            counts[0] += 1
            if out:
                counts[1] += 1
                r, clear = read(h, out[1], out[2])
                s = solve(out[0], r, m)
                if s is not None:
                    known[clear & ~have], have = s[clear & ~have], have | clear
        parts[m] = known
    guess = (9 * parts[4] + 4 * parts[3] + 5) % 12 - 5
    return (guess == s1).all(), counts


def passes(A, rho, tr, s1, e2, e0):
    """The tests of step 1 on range, t0 and tr, on the packed fields 4 - s2 and 2^12 - t0."""
    if (e2 > 8).any():
        return False
    t1, t0 = power2round((intt(mat(A, ntt(s1))) + 4 - e2) % Q)
    return bool((t0 == (1 << 12) - e0).all()) and hashlib.shake_256(pk_encode(rho, t1)).digest(64) == tr


def play2(places=64):
    rho, A, s1, s2, t = keygen()
    t1, t0 = power2round(t)
    tr, e2, e0, fixed, left = hashlib.shake_256(pk_encode(rho, t1)).digest(64), 4 - s2, (1 << 12) - t0, 0, 0
    for p in range(places):
        seen = []
        for b in range(4):
            x, y = e2.copy(), e0.copy()
            x[0, p] ^= 1 << b
            y[0, p] ^= 1 << b
            seen.append(passes(A, rho, tr, s1, x, y))
        fit = [v for v in range(9) if all(((v >> b & 1) == (e0[0, p] >> b & 1) and v ^ (1 << b) <= 8) == seen[b] for b in range(4))]
        assert e2[0, p] in fit
        fixed, left = fixed + (len(fit) == 1), left + len(fit)
    return fixed, left / places


if __name__ == "__main__":
    for name, got in (("swapped links, no trial", 2), ("right links", 1)):
        runs = [play1(got) for _ in range(2)]
        print(f"{name}: s1 read in {sum(r[0] for r in runs)} of 2 runs; attempts and releases {[tuple(r[1]) for r in runs]}")
    fixed, left = play2()
    print(f"one bit turned in s2 and t0: four verdicts fix the coefficient at {fixed} of 64 places, and leave {left:.2f} of 9 values in the mean")
