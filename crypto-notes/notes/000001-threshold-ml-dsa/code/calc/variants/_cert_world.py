"""Parts of certificates_inputs.py: field, rings, key generation, layout, relations and the ideal parts of the engine."""
import functools
import hashlib

import numpy as np

import _fips204 as fips
from _inputs_kit import H, Net, Party, Refused, controls, plain, rising, step, wire

Q, BITS = fips.Q, 18
HALF = (2 ** BITS - 1) * ((Q + 1) // 2) % Q


def words(shape, *label):
    """Values below q from a stream."""
    n = int(np.prod(shape))
    b = np.frombuffer(hashlib.shake_256(repr(plain(label)).encode()).digest(3 * (n + n // 128 + 32)), np.uint8).astype(np.int64)
    v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
    return v[v < Q][:n].reshape(shape)


@functools.lru_cache(None)
def lag(src, dst):
    M = np.zeros((len(dst), len(src)), np.int64)
    for a, x in enumerate(dst):
        for b, y in enumerate(src):
            num = den = 1
            for z in src:
                if z != y:
                    num, den = num * (x - z) % Q, den * (y - z) % Q
            M[a, b] = num * pow(den, -1, Q) % Q
    return M


def move(src, dst, v):
    """Values at dst of the polynomials of least degree through v at src. The first axis runs over points."""
    v = np.asarray(v) % Q
    return (lag(tuple(src), tuple(dst)) @ v.reshape(len(src), -1) % Q).reshape((len(dst),) + v.shape[1:])


def fits(xs, v, d): return bool((move(xs[:d + 1], xs, v[:d + 1]) == v % Q).all())
def at(c, xs): return np.stack([sum(c[i] * pow(int(x), i, Q) % Q for i in range(len(c))) % Q for x in xs])
def inv(a): return np.array([pow(int(x), -1, Q) for x in np.ravel(a)]).reshape(np.shape(a))
def same(a, b): return plain(a) == plain(b)
def shaped(v, shape): return isinstance(v, np.ndarray) and v.dtype == np.int64 and v.shape == tuple(shape) and bool(((v >= 0) & (v < Q)).all())


def coefficients(xs, v):
    V = np.array([[pow(int(x), i, Q) for i in range(len(xs))] for x in xs])
    return np.stack([solve(V, c) for c in v.reshape(len(xs), -1).T], -1).reshape(v.shape)


def solve(A, b, kernel=False):
    """The one solution of A x = b, or None. With kernel, a nonzero x with A x = 0."""
    m, n = np.shape(A)
    M, piv = [[int(x) % Q for x in r] + [int(y) % Q] for r, y in zip(A, b)], []
    for c in range(n):
        p = next((i for i in range(len(piv), m) if M[i][c]), None)
        if p is None:
            if kernel:
                return np.array([-M[piv.index(i)][c] % Q if i in piv else int(i == c) for i in range(n)])
            continue
        r = len(piv)
        M[r], M[p] = M[p], M[r]
        t = pow(M[r][c], -1, Q)
        M[r] = [x * t % Q for x in M[r]]
        M = [x if i == r or not x[c] else [(u - x[c] * y) % Q for u, y in zip(x, M[r])] for i, x in enumerate(M)]
        piv.append(c)
    return np.array([M[i][n] for i in range(n)]) if len(piv) == n and not any(x[n] for x in M[n:]) else None


def digits(E): return np.concatenate([E, np.zeros(E.shape[:-1] + (-E.shape[-1] % 5,), np.int64)], -1).reshape(E.shape[:-1] + (-1, 5)) @ 16 ** np.arange(5)
def undigits(e, n): return (e[:, None] // 16 ** np.arange(5) % 16).reshape(-1)[:n]


class Small:
    """Four NTT indices and two polynomials. The circuit, the public test and the verifier are ideal."""
    n, L, r, rows, full, nD = 4, 2, 2, {1: 2, 2: 8, 3: 8, 4: 4}, 2, 8

    def keygen(s, rng): return rng.integers(0, Q, (2, 4)), dict(pk=rng.bytes(32))

    def circuit(s, pub, seed, sh):
        E = words(sh + (8,), seed, "E") % 16
        return {1: digits(E), 2: words(sh + (8,), seed, "xi"), 3: words(sh + (8,), seed, "x"), 4: words(sh + (4,), seed, "m") % 2 ** BITS}, words(sh + (8,), seed, "D")

    def w1(s, D, X1): return (-D - undigits(X1, 8)) % 16
    def challenge(s, pub, M, w1): return H("c", pub["pk"], M, w1), words((4,), "ball", pub["pk"], M, w1) % (Q - 1) + 1
    def test(s, pub, w1, c, X2, X3): return H("test", w1, X2, X3)[0] < 128
    def signature(s, pub, w1, ct, c, X2, X3, X4): return ct, w1, X2, X3, X4

    def verify(s, net, pub, M, sig):
        ct, w1, X2, X3, X4 = sig
        c = s.challenge(pub, M, w1)
        return ct == c[0] and s.test(pub, w1, c[1], X2, X3) and any(same(sig[1:], (x[0], (x[1] + 8 * (c[1] * net.keys[pub["pk"]] % Q).ravel()) % Q, x[2], x[3])) for x in net.made)


class Full:
    """ML-DSA-65 on a circuit of Gyre's kind. OpenSSL verifies."""
    n, L, r, rows, full, nD = 256, 5, 6, {1: 308, 2: 1280, 3: 1536, 4: 640}, 6, 1536

    def keygen(s, rng):
        rho, s1, s2 = rng.bytes(32), rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
        A = fips.expand_a(rho)
        t = (fips.intt(fips.mat(A, fips.ntt(s1))) + s2) % Q
        return fips.ntt(s1), dict(pk=fips.pk_encode(rho, fips.power2round(t)[0]), A=A, t=t)

    def circuit(s, pub, seed, sh):
        A, w = pub["A"], lambda use, rows, m: words(sh + (rows, 256), seed, use) % m
        xi, m, m2, u, R = w("xi", 5, Q), w("m", 5, 512) - 256, w("m2", 6, 16) - 8, w("u", 6, 16), w("R", 6, Q)
        x = (16 * (fips.intt(fips.mat(A, fips.ntt(xi // 8 - 523776 - m))) + m2 + 261881) + u) % Q
        D = (x - R) % Q
        E = (u - R % 16 + (R >= 256 * ((Q - D) // 256)) - 1) % 16
        flat = lambda v: v.reshape(sh + (-1,))
        return {1: digits(flat(E)), 2: flat(fips.ntt(xi)), 3: flat((x - 2 * fips.intt(fips.mat(A, fips.ntt(xi)))) % Q), 4: (m + 256).reshape(sh + (640, 2)) @ np.array([1, 512])}, flat(D)

    def w1(s, D, X1): return (undigits(X1, 1536) + 1 - D) % 16

    def challenge(s, pub, M, w1):
        ct = fips.challenge(fips.message_rep(pub["pk"], M), w1)
        return ct, fips.ntt(fips.sample_in_ball(ct))

    def test(s, pub, w1, c, X2, X3):
        ph = X2.reshape(5, 256)
        psi, t0 = fips.intt(ph), fips.power2round(pub["t"])[1]
        psi2 = (X3.reshape(6, 256) + 2 * fips.intt(fips.mat(pub["A"], ph)) - 16 * fips.intt(c * fips.ntt(pub["t"]) % Q)) % Q
        v, ct0 = (psi2 + w1.reshape(6, 256)) // 16 - 261881, fips.centre(fips.intt(c * fips.ntt(t0) % Q))
        return bool((psi >= 8 * fips.BETA).all() and (psi < Q - 8 * fips.BETA).all() and (v >= -261684).all() and (v <= 261682).all()
                    and ((v + 8 + ct0 > fips.G2) | (v - 7 + ct0 <= -fips.G2)).sum() <= fips.OMEGA)

    def response(s, pub, w1, c, X2, X4):
        z = fips.intt(X2.reshape(5, 256)) // 8 - 523776 - (np.stack([X4 % 512, X4 // 512], -1).reshape(5, 256) - 256)
        h = fips.high_bits(fips.intt((fips.mat(pub["A"], fips.ntt(z)) - c * fips.ntt(fips.power2round(pub["t"])[0] << fips.D)) % Q)) != w1.reshape(6, 256)
        return z, h.astype(int)

    def signature(s, pub, w1, ct, c, X2, X3, X4): return fips.sig_encode(ct, *s.response(pub, w1, c, X2, X4))

    def verify(s, net, pub, M, sig):
        from cryptography.hazmat.primitives.asymmetric import mldsa
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(pub["pk"]).verify(sig, M)
            return True
        except Exception:
            return False


RINGS, CAP = dict(small=Small(), full=Full()), 12


class World(Net):
    """Identities, dealt keys, and the ideal circuit and batch check."""

    def __init__(n, seed=0, drop=()):
        Net.__init__(n, seed, drop)
        n.ids, n.keys, n.made, n.box, n.reg, n.void, n.nodes, n.seed = {}, {}, [], {}, {}, set(), {}, seed

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def keygen(n, N, T, k, ring="small", width=None, echo="tags", co=(90,), pair=None):
        """A trusted dealer. It gives one record to each holder 1..N and each coordinator. With pair, a second key keeps the pair keys of a first one."""
        R, names = RINGS[ring], list(range(1, N + 1)) + list(co)
        for p in names:
            n.ids.setdefault(p, n.pair("sig"))
        key, pub = R.keygen(n.rng)
        n.keys[pub["pk"]] = key
        xs, sl = list(range(1, N + 1)), [-s % Q for s in range(k)]
        S = move([0] + xs[:T - 1], xs, np.concatenate([key[None], n.rng.integers(0, Q, (T - 1,) + key.shape)]))
        F = {j: move(sl + xs[:T - 1], xs, np.concatenate([by_slot(S[j - 1], k), n.rng.integers(0, Q, (T - 1, R.L, -(-R.n // k)))])) for j in xs}
        pair = pair or {(a, b): n.rng.bytes(32) for a in names for b in names if str(a) < str(b)}
        salt = {(j, h): n.rng.bytes(32) for j in xs for h in xs}
        file = dict(pub=pub, ring=ring, N=N, T=T, k=k, width=width or R.full, echo=echo, co=list(co), vk={p: n.ids[p][1] for p in names},
                    pairs={p: H("pair", p, x) for p, x in pair.items()}, leaves={(j, h): H("point", j, h, salt[j, h], F[j][h - 1]) for j, h in salt})
        name = H("file", file)
        recs = {p: dict(file=file, name=name, me=p, sk=n.ids[p][0], pair={two(p, o): pair[two(p, o)] for o in names if o != p}) for p in names}
        for h in xs:
            recs[h].update(S=S[h - 1], F=F[h], pts={j: F[j][h - 1] for j in xs}, salts={j: salt[j, h] for j in xs})
        return recs

    def circuit(n, p, id, h):
        """Points of helper h on the rows, the public weights of row 4, D and the void flags. They are a function of the seeds of all helpers.
        A value of row 4 comes as BITS bits (1 + a/root)/2, each with a root of its own in each slot, and the helper gets its points of the a. In a void slot all of row 2 is public."""
        b = n.box[id]
        if "X" not in b:
            if set(b["seeds"]) != set(p.H):
                raise Refused("engine")
            seed, sh = H(id, b["seeds"]), (p.k, p.G)
            X, D = p.ring.circuit(p.file["pub"], seed, sh)
            void = np.array([[g * p.k + s in n.void for g in range(p.G)] for s in range(p.k)])
            X[2] = np.where(void[..., None], words(X[2].shape, "void", id), X[2])
            root = words(X[4].shape + (BITS,), seed, "root") % (Q // 2) + 1
            w, signed = inv(2 * root) * 2 ** np.arange(BITS) % Q, root * (2 * (X[4][..., None] >> np.arange(BITS) & 1) - 1)
            n.made += [(p.ring.w1(D[s, g], X[1][s, g]), X[2][s, g], X[3][s, g], X[4][s, g]) for s in range(p.k) for g in range(p.G)]
            b.update(true=X, D=D, void=void, w=w, X={a: p.deal(signed if a == 4 else x, seed, a) for a, x in X.items()})
        return {a: x[p.H.index(h)] for a, x in b["X"].items()}, b["w"], b["D"], b["void"]

    def check(n, p, id):
        """The batch check. It is sound if d + 1 helpers are honest and have not opened."""
        good = [h for h in dict.fromkeys(p.H) if not n.nodes[h].corrupt and id not in n.nodes[h].opened]
        if len(good) <= p.d:
            return True
        if not all((id, h) in n.reg for h in good):
            return False
        regs, xs = [n.reg[id, h] for h in good], [p.x[h] for h in good]
        pts = {y: np.stack([r[0][y] for r in regs]) for y in regs[0][0]}
        deg = lambda y: p.d + (p.k - 1 if y == "raw" or y == ("X", 4) and not n.has("kept row") else 0)
        if not all(same(r[1], regs[0][1]) for r in regs) or not all(len(xs) <= deg(y) or fits(xs, v, deg(y)) for y, v in pts.items()):
            return False
        sl = {y: move(xs[:deg(y) + 1], p.sl, v[:deg(y) + 1]) for y, v in pts.items()}
        true = [relations(p, {y: v[s] for y, v in sl.items()}) for s in range(p.k)]
        skip = lambda y: y[0] == "hand" and not n.has("check hand-off") or y[0] == "cor" and not n.has("check corrections")
        return same(sl["raw"], sl["X", 4]) and all(skip(y) or same(v, np.stack([t[y] for t in true])) for y, v in regs[0][1].items())


def two(a, b): return (a, b) if str(a) < str(b) else (b, a)


def by_slot(v, k):
    """Slot s of block b holds index b k + s. Spare places hold 0."""
    v = np.concatenate([v, np.zeros(v.shape[:-1] + (-v.shape[-1] % k,), np.int64)], -1)
    return np.moveaxis(v.reshape(v.shape[:-1] + (-1, k)), -1, 0)


def from_slot(v, n): return np.moveaxis(v, 0, -1).reshape(v.shape[1:-1] + (-1,))[..., :n]


class Plan:
    """What file and task fix."""

    def __init__(p, net, file, task, width=None, echo=None):
        p.net, p.file, p.task, p.ring = net, file, task, RINGS[file["ring"]]
        p.H, p.S, p.co, p.T, p.k, p.r, p.n, p.L = list(task["H"]), list(task["S"]), task["co"], len(task["S"]), file["k"], p.ring.r, p.ring.n, p.ring.L
        p.d = file["T"] + p.k - 2 if net.has("degree from file") or "d" not in task else task["d"]
        p.x = {h: h if net.has("places") else i + 1 for i, h in enumerate(p.H)}
        p.xs, p.sl, p.G, p.nb = [p.x[h] for h in p.H], [-s % Q for s in range(p.k)], task["n"] // p.k, -(-p.n // p.k)
        p.g, p.echo = width or file["width"], echo or file["echo"]
        p.W, p.g2 = p.g * p.n, min(p.g, p.L)
        p.parts = {**{a: -(-m // p.W) for a, m in p.ring.rows.items()}, "U": -(-p.L // p.g)}
        p.S1 = list(dict.fromkeys(p.S))
        p.all, p.V = list(dict.fromkeys(p.H + p.S + [p.co])), p.S + [p.co]
        p.lam = dict(zip(p.S, lag(tuple(p.S), (0,))[0]))
        p.cors = [("cor", v, j, a) for v, js in [(i, [None]) for i in p.S] + [(p.co, p.S)] for j in js for a in p.parts]

    def deal(p, slots, *label): return move(p.sl + p.xs[:p.d + 1 - p.k], p.xs, np.concatenate([slots % Q, words((p.d + 1 - p.k,) + slots.shape[1:], *label)]))
    def shape(p, a, *mid): return ((p.G, p.parts[a]) + mid + (p.r,)) if a != "U" else (p.parts[a],) + mid + (p.r, p.nb)
    def once(p, a, rule): return slice(None) if p.net.has(rule) else [0] * p.parts[a]
    def part(p, v, a, rule): return v[p.once(a, rule)] if a == "U" else v[:, p.once(a, rule)]
    def cut(p, v, a): return np.concatenate([v, np.zeros(v.shape[:-1] + (p.parts[a] * p.W - v.shape[-1],), np.int64)], -1).reshape(v.shape[:-1] + (p.parts[a], p.W))
    def cutU(p, v): return np.concatenate([v, np.zeros((p.parts["U"] * p.g2 - p.L,) + v.shape[1:], np.int64)]).reshape((p.parts["U"], p.g2) + v.shape[1:])
    def masks(p): return {"rho": (p.L, p.nb), **{("R", a): (p.G, m) for a, m in p.ring.rows.items()}, **{("t", a): p.shape(a, p.T + 1) for a in p.parts}}
    def engine(p): return {"blind": (2,), "coin1": (1,), "coin2": (1,), "kept": (p.G, p.ring.rows[4])}
    def covers(p): return {"kept": (p.G, p.ring.rows[4]), **{y: p.shape(y[3]) for y in p.cors}}
    def shows(p): return {**{("hand", a): (p.G, m) for a, m in p.ring.rows.items()}, **{y: p.shape(y[3]) for y in p.cors}}
    def keys(p, v): return {"K": (p.r, p.W + (v == p.co) * p.T * p.r), "K2": (p.r, p.g2, p.nb), "mu": (p.k + 1, p.r), "mu2": (p.r,), **{("B", j, a): p.shape(a) for j in (p.S if v == p.co else [None]) for a in p.parts}}
    def streams(p, e): return sorted({h for h in p.H if h != e}, key=lambda h: (h < e, h))[:p.d + 1]

    def key(p, v, kappa, id, lie={}):
        """All that checker v deals, from its seed: slots, points, salts and leaves. Callers form the root as the hash of the leaves."""
        co = v == p.co
        K, mu = words((p.r, p.W + co * p.T * p.r), kappa, id, "K"), words((p.k + 1, p.r), kappa, id, "mu")
        sl = {"K": np.stack([K] * p.k), "K2": by_slot(K[:, :p.g2 * p.n].reshape(p.r, p.g2, p.n), p.k), "mu": np.stack([mu] * p.k), "mu2": mu[:p.k]}
        sl.update({("B", j, a): words((p.k,) + p.shape(a), kappa, id, "B", j, a) for j in (p.S if co else [None]) for a in p.parts})
        pts = {y: p.deal((x + lie.get(y, 0)) % Q, kappa, id, "free", y) for y, x in sl.items()}
        salts = {h: H("salt", kappa if p.net.has("salts from seed") else lie.get("salt"), id, h) for h in p.H}
        leaves = [H("leaf", id, v, h, salts[h], {y: x[i] for y, x in pts.items()}) for i, h in enumerate(p.H)]
        return sl, pts, salts, leaves


def relations(p, P):
    """Hand-off and corrections, on the points of one helper or on one slot. P maps (dealer, kind, name) and ("X", row) to values."""
    tau = lambda j, a: p.part(P[j, "mask", ("t", a)], a, "tag share for each tag")
    pad = lambda v, j, a: p.part(P[v, "key", ("B", j, a)], a, "pad for each tag")
    out = {("hand", a): P["X", a] - sum(P[j, "mask", ("R", a)] for j in p.S) for a in p.ring.rows}
    for y in p.cors:
        _, v, j, a = y
        K, K2, i = P[v, "key", "K"], P[v, "key", "K2"], p.V.index(v)
        if a == "U":
            x = p.cutU(sum(p.lam[u] * P[u, "mask", "rho"] % Q for u in (p.S if j is None else [j])) % Q)
            z = (K2[None] * x[:, None] % Q).sum(2)
            z = z - sum(tau(u, a)[:, i] for u in p.S) if j is None else z + K[:, p.W:] @ tau(j, a)[:, :p.T].reshape(-1, p.T * p.r, p.nb) % Q - tau(j, a)[:, i]
        else:
            z = p.cut(P["X", a] if j is None else P[j, "mask", ("R", a)], a) @ K[:, :p.W].T % Q
            z = z - sum(tau(u, a)[:, :, i] for u in p.S) if j is None else z + tau(j, a)[:, :, :p.T].reshape(p.G, -1, p.T * p.r) @ K[:, p.W:].T % Q - tau(j, a)[:, :, i]
        out[y] = z + pad(v, j, a)
    return {y: x % Q for y, x in out.items()}


def passes(p, sl, cor, j, a, att, c, M, tags, delta):
    """The test of a checker with slots sl, on the message of signer j or (j = None) on a sum. cor maps the row and "U" to its corrections."""
    s, g, K = att % p.k, att // p.k, sl["K"][0]
    B = lambda a: np.stack([p.part(x, a, "pad for each tag") for x in sl["B", j, a]])
    want = p.cut((M - 8 * (c * delta % Q).ravel()) % Q if a == 2 else M, a) @ K[:, :p.W].T % Q + B(a)[s, g] - cor[a][s, g]
    if a == 2:
        want = want + 8 * (from_slot((B("U") - cor["U"]) % Q, p.n) * c % Q).sum(-1)
    if j is not None:
        want, tags = want + tags[:, :p.T].reshape(len(tags), -1) @ K[:, p.W:].T % Q, tags[:, p.T]
    return bool(((want - tags) % Q == 0).all())
