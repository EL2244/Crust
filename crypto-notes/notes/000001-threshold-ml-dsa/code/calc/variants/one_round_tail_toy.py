"""A toy of the garbled tail on Frazil at 3 of 4 with one corrupt party, under a stock verifier.

Run:  python3 one_round_tail_toy.py   (about three minutes)

Real: four seeds with points at slots and lanes, pair keys, two garblers for each attempt, labels of 200 bits, the garbled end of the challenge
hash with SampleInBall, all sums and releases, tags, chains, tables, rows, bundles and reclaim. BLAKE2b and AES stand for the hashes of the
machinery. The gates of a batch run in the clear, the terms of Commit are summed with no pads, and floats stand for exact Gaussians.
Part 2 signs six messages under four signer sets, which gives part 3 a signed list on which to play the rules.
"""
import inspect
import pickle

from _moulin_tables import *
from _one_round_tail import *

bad, M, T, SLOTS, LANES, CAP, PHI, SIZE = [], (1, 2, 3, 4), 3, (0, 5), (6, 7), 296000, 32, 7


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


text = inspect.getsource(Consts)
for old, new in (("assert (s.P - 1) % (2 * s.k1 * Q) == 0", "pass"), ("NU /", "sqrt(49 * CAP) /"), ("7450 /", "49 /"), ("448 /", "25 /"), ("2 * d + 5", "2 * d + 3")):
    assert text.count(old) == 1, old
    text = text.replace(old, new)
exec(text, globals())
C = Consts(2, 1, 2, 4, 4, r=14, k2=92, G=128, k0=4, level=9.13, primes=(199, 211, 223), last=809)
NR, NL, RINGU = [ceil(BITS / log2(p)) for p in C.primes], ceil(BITS / log2(C.last)), 2 ** (C.n + PHI)
rng = np.random.default_rng(8)
byt = lambda *shape: rng.integers(0, 256, shape, dtype=np.uint8)
arr = lambda b, *shape: np.frombuffer(b, np.uint8).reshape(shape)


def split(value, m=None):
    """Four pieces, one for each set of one party, that sum to the value."""
    a = rng.integers(0, m or 256, (4,) + np.shape(value))
    a[3] = (value - a[:3].sum(0)) % m if m else value ^ a[0] ^ a[1] ^ a[2]
    return a if m else a.astype(np.uint8)


def known(g, shape, m=None):
    a = rng.integers(0, m or 256, (4,) + shape)
    a[g - 1] = 0      # it sums over the sets without g
    return a if m else a.astype(np.uint8)


def point(pieces, j, at, m=None):
    """The point of j of the sum of the pieces, held at this place with degree one."""
    if m:
        return sum(pieces[u - 1] * lagp((at, u), j, m)[0] % m for u in M if u != j) % m
    return total(MUL[lag2((at, u), j)[0], pieces[u - 1]] for u in M if u != j)


class Group:
    def __init__(g):
        while True:
            g.K = Key(rng)
            full = star(g.K.s[:1280], g.K.s[:1280]) + WG * star(g.K.s[1280:], g.K.s[1280:])
            spec = np.fft.fft(full * TW).real
            if spec.max() < CAP - 1000:
                break
        g.pad = np.rint((np.fft.ifft(np.sqrt(CAP - spec)) * TW.conj()).real * 2 ** PHI).astype(np.int64)
        g.pad[129:], g.pad[128] = -g.pad[127:0:-1], 0
        g.k = {(i, j): rng.bytes(32) for i in M for j in M if i <= j}      # the key of a party with itself is its private seed
        g.s1, g.marks, g.count, g.reads, g.tags, g.sent = split(g.K.s[:1280] % Q, Q), {j: {} for j in M}, 0, True, True, Counter()
        g.D, g.Dp = {h: known(h, (LB,)) for h in M}, {(h, p): known(h, (n,), p) for h in M for p, n in zip(C.primes, NR)}
        g.off = lambda h, p, j, at, use: point(g.Dp[h, p], j, at, p)

    def key(g, i, j): return g.k[min(i, j), max(i, j)]

    def pads(g, j, panel, n, m, *label):
        r = np.zeros(n, np.int64 if m else np.uint8)
        for l in panel:
            if l != j:
                r = (r + (1 if j < l else -1) * residues(n, m, g.key(j, l), "pad", *label)) % m if m else r ^ arr(stream(n, g.key(j, l), "pad", *label), n)
        return r


class View:
    """What a party derives from the reported commitment: shift, offset, high bits and digest."""

    def __init__(v, g, a, w):
        d0 = Hash("commit", a.name, w.tobytes(), n=64)
        b = arr(stream(2000, "shift", d0), 2000)
        y = (b[b < 252][:1280] % 9).astype(np.int64) - 4
        w = (w + rd(g.K.A.times(y))) % 2 ** 14
        o = int(np.argmin(g.K.off.scores(w)))
        v.pub, v.w1 = y + g.K.off.vector(o), (g.K.off.moved(w, o) + 512) % 2 ** 14 // 1024
        v.kappa, v.d = v.w1[1480:].tolist(), Hash("attempt", d0, v.w1.tobytes(), n=64)
        v.at = v.d if g.reads else a.name

    def state(v, mu):
        data = mu + (v.w1[0:1480:2] | v.w1[1:1480:2] << 4).astype(np.uint8).tobytes()
        return np.array(clear_state(data[:680])) ^ np.array(bits_of(data[680:] + bytes(76)))


class Attempt:
    """The batch in the clear, and Commit."""

    def __init__(a, g):
        g.count += 1
        a.name, a.G, a.x, a.xa, a.eta = b"attempt %d" % g.count, (g.count % 4 + 1, (g.count + 1) % 4 + 1), C.nonce(rng), C.tab[0].draw(rng, 256), rng.integers(0, 16, 56)
        a.panel = sorted(a.G + (min(set(M) - set(a.G)),))
        u = ((g.K.u(a.x) % 2 ** C.n << PHI) + rotations(g.pad) @ a.xa) % RINGU
        r = rng.integers(0, RINGU, (4, 256))
        a.u, a.ue = scaled(r, RINGU, C.m0, rng.integers(0, RINGU, r.shape)), scaled((u - r.sum(0)) % RINGU, RINGU, C.m0, np.full(256, RINGU // 2))
        a.r = rng.integers(0, C.m0, 4)
        rho, o, (lo, hi) = int(scaled(a.r, C.m0, 2 ** RING, rng.integers(0, C.m0, 4)).sum()), int(rng.integers(2 ** RING)), C.coin(rng)
        a.re = (C.m0 * ((o - lo - rho) % 2 ** RING) + 2 ** (RING - 1) >> RING) + (C.m0 * 49 * CAP + C.k1 * Q) // (2 * C.k1 * Q)
        a.bits = np.array(C.bits_of(o, hi), np.uint8)
        a.b, a.h = split(a.bits), split(((a.eta[:, None] >> np.arange(4)) & 1).astype(np.uint8).reshape(112, 2))
        a.sig, a.dl, a.mu = {h: known(h, (LB,)) for h in a.G}, {h: known(h, (LB,)) for h in a.G}, rng.integers(0, Q, (4, 1280))
        centre2 = C.k2 * a.x[1280:]
        centre2[1480:] -= a.eta << C.n - 5
        part = lambda x, n, m: np.concatenate([t := rng.integers(0, m, (n - 1, len(x))), [(x - t.sum(0)) % m]])
        y = np.rint(Q * part(C.k1 * a.x[:1280], C.T1, 2 ** C.n) / 2 ** C.n + rng.normal(0, C.V1 ** .5, (C.T1, 1280))).astype(np.int64)
        yp = np.rint(Q * part(centre2, C.T2, 2 ** C.n2) / 2 ** C.n2 + rng.normal(0, C.V2 ** .5, (C.T2, 1536))).astype(np.int64)
        mu = a.mu.sum(0) % Q
        a.e, J = (y.sum(0) - mu) % Q, (((yp + part(g.K.A.times(mu), C.T2, Q)) % Q << C.r) // Q).sum(0) % 2 ** C.r
        a.w = rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + g.K.A.times(a.e)) % Q)

    def upoint(a, j, p):
        """Coefficient 2t + s lies in slot s."""
        return np.stack([(point(a.u[:, s::2] % p, j, at, p) + a.ue[s::2]) % p for s, at in enumerate(SLOTS)], 1)


def vec(*label): return np.concatenate([residues(1 + 2 * n, p, p, *label) for p, n in zip(C.primes, NR)])      # a value and two labels modulo each prime
MOD = np.concatenate([np.full(1 + 2 * n, p) for p, n in zip(C.primes, NR)])
AT = np.cumsum([0] + [1 + 2 * n for n in NR])
LEAF = {n: np.array([[(0, 1, -1)[i // 3 ** d % 3] for i in range(3 ** n)] for d in range(n)], np.float64) for n in range(1, SIZE + 1)}
wide = lambda name, b, i, z: np.frombuffer(stream(5120, name, "z", b, i, z), np.uint32) % Q


def turn(rows, b):
    """The sum over the digits d of X^(SIZE b + d) times row d."""
    out = np.zeros((5, 256), np.int64)
    for d, r in enumerate(rows):
        k, r = SIZE * b + d, r.reshape(5, 256)
        out += np.concatenate([-r[:, 256 - k:], r[:, :256 - k]], 1)
    return out.ravel() % Q


mix = lambda st: np.rint(LEAF[round(np.log(len(st)) / np.log(3))] @ st).astype(np.int64) % Q
lanes = lambda g, h, j, v: arr(stream(801 * LB, g.key(h, j), "state", v.at, h, j), 801, LB)
fix = lambda g, h, v: arr(stream(801 * LB, g.key(h, 4), "fix", v.at, h), 801, LB)
zero = lambda g, h, j, v: arr(stream(112 * LB, g.key(h, j), "tail", v.at, h, j), 112, LB)
seed = lambda g, h, j, v: Hash(g.key(h, j), "show", v.at, h, j)
shown = lambda s: arr(stream(112 * (2 * LB + 1), s), 112, 2 * LB + 1)
mask = lambda g, h, j, v: np.concatenate([residues(128 * (1 + 2 * n), p, g.key(h, j), "mask", v.at, h, j, p).reshape(128, -1) for p, n in zip(C.primes, NR)], 1)
rho = lambda g, a, h, l, b, v: (total(a.sig[h]) ^ b * total(a.dl[h])).tobytes() if l == h else Hash(g.key(h, l), "bundle", v.at, h, l, b)
verdict = lambda v, l, b, rhos: Hash("key", v.at, l, b, *rhos)
slots = lambda vals: np.stack([np.concatenate([readp(M, [x[:, AT[i]:AT[i + 1]] for x in vals], at, p) for i, p in enumerate(C.primes)], 1) for at in SLOTS], 1).reshape(256, -1)


def garble(g, a, h, v):
    """The package of garbler h, and its own terms of the constant."""
    name, D, pts = Hash(v.at, h, n=16), int.from_bytes(total(g.D[h]).tobytes(), "little"), [lanes(g, h, j, v) for j in M[:T]]
    z = np.stack([read2(M[:T], pts, at) for at in LANES], 1).reshape(1602, LB)
    k = np.stack([read2(M, [zero(g, h, j, v) for j in M], at) for at in SLOTS], 1).reshape(224, LB)
    m = Garbler(name, D)
    _, _, O, S, B = circuit(m, ints(z[:1600]), ints(k), v.kappa, SIZE)
    s, X, own = slots([mask(g, h, j, v) for j in M]), [], 0
    for i in range(256):
        plus, minus, none = (vec(name, i, n, w) for n, w in enumerate((O[i] ^ S[i], S[i], O[i] ^ D)))
        X.append((s[i] + plus + minus + none) % MOD)
        own = own - plus + minus
    w = lagp(a.G, 0, Q)[a.G.index(h)]
    s1, V, ah = w * point(g.s1, h, 0, Q) % Q, [], 0
    for b, leaves in enumerate(B):
        st = np.array([wide(name, b, i, z) for i, z in enumerate(leaves)], np.float64)
        V.append((s1 + st.sum(0).astype(np.int64)) % Q)
        ah = (ah + turn(mix(st), b)) % Q
    sg = [rho(g, a, h, h, b, v) for b in (0, 1)]
    last = xor(((w * point(a.mu, h, 0, Q) - ah) % Q).astype(np.uint32).tobytes(), stream(5120, "last", v.at, h, sg[1]))
    priv, first, beta = g.key(h, h), [], 0
    D2, keys = residues(NL, C.last, priv, "d", v.at), [Hash(priv, "k", v.at, j) for j in range(C.G)]
    for i, (p, n) in enumerate(zip(C.primes, NR)):
        K, bp, at = residues(n, p, priv, "K", v.at, p), residues(NL, C.last, priv, "b", v.at, p), AT[i] + 1 + n * a.G.index(h)
        own[at:at + n] += K
        first.append([(bp + C.share(i, x) * D2 + residues(NL, C.last, name, p, x, ((K + x * g.Dp[h, p].sum(0)) % p).tobytes())) % C.last for x in range(p)])
        beta = beta + bp
    second = [xor(keys[C.arc(d)], Hash(name, "arc", d, ((beta + d * D2) % C.last).tobytes())) for d in range(C.last)]
    bundles = [[xor(rho(g, a, h, l, b, v), Hash("in", v.at, h, l, sg[b])) if l != h else b"" for l in M] for b in (0, 1)]
    inner = pickle.dumps((b"".join(c.to_bytes(LB, "little") for c in m.out), X, V, last, [seed(g, h, j, v) for j in M], first, second))
    bits = sum(ceil((1 + 2 * n) * log2(p)) for p, n in zip(C.primes, NR))
    g.sent.update(circuit=LB * len(m.out), releases=256 * ceil(bits / 8), response=3680 * (len(V) + 1), tables=ceil(NL * log2(C.last) / 8) * sum(C.primes) + 32 * C.last + 6 * 32 + 4 * 32, points=801 * LB * (h != 4), garbled=1)
    return dict(shut=xor(bytes(16) + inner, stream(16 + len(inner), "package", z[1600].tobytes())), fix=read2(M[:T], pts, 4) ^ fix(g, h, v), bundles=bundles), own % MOD, keys


def furnish(g, a, views):
    """One message from each party, on its own view of the commitment."""
    a.v, a.pack, a.tail, a.sums, a.c0, a.rows, l2 = views, {}, [], [], 0, 0, [lag2(SLOTS, j) for j in M]
    for j in M:
        v, t = views[j], np.zeros((112, 2 * LB + 1), np.uint8)
        for s, at in enumerate(SLOTS):
            e = MUL[l2[j - 1][s], point(a.h[:, :, s], j, at)]
            t ^= np.concatenate([MUL[e[:, None], point(g.D[h], j, at)] for h in a.G] + [e[:, None]], 1)
        a.tail.append(t ^ np.concatenate([zero(g, h, j, v) for h in a.G] + [np.zeros((112, 1), np.uint8)], 1) ^ total(shown(seed(g, h, j, v)) for h in a.G))
        rows = []
        for p in C.primes:
            u, w = a.upoint(j, p), lagp(SLOTS, j, p)
            rows.append(sum(w[s] * u[:, s:s + 1] * np.concatenate([[1]] + [g.off(h, p, j, at, "sums") for h in a.G]) for s, at in enumerate(SLOTS)))
        a.sums.append((np.concatenate(rows, 1) - sum(mask(g, h, j, v) for h in a.G)) % MOD)
        if j in a.panel:
            n = a.panel.index(j)
            c0 = np.concatenate([(lagp(a.panel, 0, p)[n] * ((point(a.r % p, j, 0, p) + a.re) % p) * np.concatenate([[1]] + [g.off(h, p, j, 0, "constant") for h in a.G])
                                  + g.pads(j, a.panel, 1 + 2 * k, p, "c0", v.at, p)) % p for p, k in zip(C.primes, NR)])
            b = point(a.b, j, 0)[:, None]
            row = MUL[lag2(a.panel, 0)[n], np.concatenate([point(a.sig[h], j, 0) ^ MUL[b, point(a.dl[h], j, 0)] for h in a.G], 1)] ^ g.pads(j, a.panel, C.G * 2 * LB, 0, "rows", v.at).reshape(C.G, -1)
            if j in a.G:
                a.pack[j], own, keys = garble(g, a, j, v)
                c0, row = c0 + own, row ^ np.array([arr(stream(2 * LB, "row", v.at, j, i, k), -1) for i, k in enumerate(keys)])
            a.c0, a.rows = (a.c0 + c0) % MOD, a.rows ^ row
        g.marks[j][a.name] = "free"
    return a


def digest(g, j, S, msg, items):
    mu = message_representative(g.K.pk, msg)
    return mu, Hash("list", S, mu, *[a.v[j].d for a in items], n=64)


def answer(g, j, S, msg, items, marks=True):
    """The one message of signer j: tags, and one body for each listed attempt."""
    if marks and (any(g.marks[j][a.name] != "free" for a in items) or len({a.name for a in items}) < len(items)):
        return None
    g.marks[j].update({a.name: "listed" for a in items}, last=(items, S))
    mu, d = digest(g, j, S, msg, items)
    ch, bodies = Hash("chain", d, j, *[Hash(g.key(j, l), "tag", d, l, j) for l in S if l != j and g.tags]), []
    for i, a in enumerate(items):
        v, w = a.v[j], lag2(LANES, j)
        x = np.concatenate([state(mu, v), [0, 0]]).reshape(801, 2)
        pts = [(lanes(g, h, j, v) if j <= T else a.pack[h]["fix"] ^ fix(g, h, v)) ^ total(x[:, s:s + 1].astype(np.uint8) * MUL[w[s], point(g.D[h], j, at)] for s, at in enumerate(LANES)) for h in a.G]
        body = np.concatenate(pts).tobytes()
        bodies.append(xor(body, stream(len(body), "body", d, i, ch)))
        ch = Hash(ch, verdict(v, j, 0, [rho(g, a, h, j, 0, v) for h in a.G]))
    g.sent.update(bodies=len(items), online=32 * (T - 1) + len(items) * len(body), lists=1)
    return {l: Hash(g.key(j, l), "tag", d, j, l) for l in S if l != j}, bodies


def reclaim(g, j, i, key):
    items, _ = g.marks[j]["last"]
    if not 0 <= i < len(items):
        return
    a = items[i]
    if key == verdict(a.v[j], j, 1, [rho(g, a, h, j, 1, a.v[j]) for h in a.G]):
        g.marks[j].update({b.name: "free" for b in items[i + 1:]}, last=None)


STATE = {}


def state(mu, v):
    if (mu, v.d) not in STATE:
        STATE[mu, v.d] = v.state(mu)
    return STATE[mu, v.d]


def labels(S, body, n):
    """The state labels and the stream key of the garbler at place n, from the points of all signers."""
    pts = [arr(body[j], 2, 801, LB)[n] for j in S]
    return np.stack([read2(S, pts, at) for at in LANES], 1).reshape(1602, LB)


def unpack(a, h, z):
    inner = xor(a.pack[h]["shut"], stream(len(a.pack[h]["shut"]), "package", z[1600].tobytes()))
    return pickle.loads(inner[16:]) if inner[:16] == bytes(16) else None


def evaluate(g, a, v, x, z, views=None):
    """The coordinator on one position. views names the view under which it reads each garbler."""
    P = [unpack(a, h, z[n]) for n, h in enumerate(a.G)]
    if None in P:
        return None
    pts = [a.tail[j - 1] ^ total(shown(p[4][j - 1]) for p in P) for j in M]
    t = np.stack([read2(M, pts, at) for at in SLOTS], 1).reshape(224, -1)
    out, acc = dict(c=[], part=[], blocks=[], P=P, names=[]), a.c0
    for n, h in enumerate(a.G):
        w = (views or {}).get(h, v)
        name, table = Hash(w.at, h, n=16), [int.from_bytes(P[n][0][i:i + LB], "little") for i in range(0, len(P[n][0]), LB)]
        tail, ct, O, S, B = circuit(Evaluator(name, table), [k | int(b) << BITS for k, b in zip(ints(z[n][:1600]), x)], [k | int(b) << BITS for k, b in zip(ints(t[:, LB * n:LB * n + LB]), t[:, -1])], w.kappa, SIZE)
        c = np.array([(o >> BITS) - 2 * (s >> BITS) for o, s in zip(O, S)])
        for i in range(256):
            hs = [None if u >> BITS else vec(name, i, k, u) for k, u in enumerate((O[i] ^ S[i], S[i], O[i] ^ VAL))]
            acc = acc + (hs[0] - hs[1] if c[i] == 0 else P[n][1][i] - 2 * hs[1] - hs[2] if c[i] == 1 else 2 * hs[0] + hs[2] - P[n][1][i])
        part = 0
        for b, leaves in enumerate(B):
            hot = next(i for i, u in enumerate(leaves) if u >> BITS)
            st = np.array([wide(name, b, i, u) * (i != hot) for i, u in enumerate(leaves)], np.float64)
            st[hot] = (P[n][2][b] - st.sum(0).astype(np.int64)) % Q
            part = (part + turn(mix(st), b)) % Q
        out["c"].append(c), out["part"].append(part), out["blocks"].append(B[0]), out["names"].append(name)
        out["ct"], out["tail"] = np.packbits([u >> BITS for u in ct], bitorder="little").tobytes(), np.array([u >> BITS for u in tail]).reshape(56, 4) @ (1, 2, 4, 8)
    out["sum"] = acc = (acc + c @ slots(a.sums)) % MOD
    out["v"] = val = sum(int(acc[AT[i]]) * C.inv[i] * (C.m0 // p) for i, p in enumerate(C.primes)) % C.m0
    d, row = C.walk(val), a.rows[C.arc(C.walk(val))]
    for n, h in enumerate(a.G):
        name, lab = out["names"][n], 0
        for i, (p, k) in enumerate(zip(C.primes, NR)):
            lab = lab + P[n][5][i][val % p] - residues(NL, C.last, name, p, val % p, acc[AT[i] + 1 + k * n:AT[i] + 1 + k * n + k].tobytes())
        row = row ^ arr(stream(2 * LB, "row", v.at, h, C.arc(d), xor(P[n][6][d], Hash(name, "arc", d, (lab % C.last).tobytes()))), -1)
    sg = [row[LB * n:LB * n + LB].tobytes() for n in range(2)]
    out["keys"] = [{l: verdict(v, l, b, [sg[n] if l == h else xor(a.pack[h]["bundles"][b][l - 1], Hash("in", v.at, h, l, sg[n])) for n, h in enumerate(a.G)]) for l in M} for b in (0, 1)]
    out["z"] = centre(sum(np.frombuffer(xor(P[n][3], stream(5120, "last", v.at, h, sg[n])), np.uint32) + out["part"][n] for n, h in enumerate(a.G)) + a.e + v.pub, Q)
    return out


def opened(S, d, i, sent, chains): return {j: xor(sent[j][1][i], stream(len(sent[j][1][i]), "body", d, i, chains[j])) for j in S}
def starts(g, S, d, sent): return {j: Hash("chain", d, j, *[sent[l][0][j] for l in S if l != j and g.tags]) for j in S}


def sign(g, S, msg, items, st):
    sent = {j: answer(g, j, S, msg, items) for j in S}
    mu, d = digest(g, S[0], S, msg, items)
    ch = starts(g, S, d, sent)
    for i, a in enumerate(items):
        v, body = a.v[S[0]], opened(S, d, i, sent, ch)
        r = evaluate(g, a, v, state(mu, v), [labels(S, body, n) for n in range(2)])
        w1, c = np.concatenate([v.w1[:1480], r["tail"]]), r["c"][0]
        true = hashlib.shake_256(mu + (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()).digest(48)
        nu, na = times(c, g.K.s), rotations(g.pad) @ c / 2 ** PHI
        theta = -(a.x[:1280] @ nu[:1280] + WU * (a.x[1280:] @ nu[1280:]) + a.xa @ na + 49 * CAP / (2 * C.d1)) / (C.var * C.d1)
        st["tests"] += 1
        st["hash"] += r["ct"] == true and (c == sample_in_ball(true)).all() and (c == r["c"][1]).all() and (r["tail"] == (a.eta + v.kappa) % 16).all()
        st["flat"] = max(st["flat"], abs(nu[:1280] @ nu[:1280] + WG * (nu[1280:] @ nu[1280:]) + na @ na - 49 * CAP))
        st["gap"] = max(st["gap"], abs(((r["v"] - int(a.r.sum()) - int(a.re) + (C.m0 * 49 * CAP + C.k1 * Q) // (2 * C.k1 * Q)) / C.m0 + theta / C.L + .5) % 1 - .5) * C.L)
        short = abs(r["z"]).max() < 2 ** 20
        st["verdict"] += short == bool(a.bits[C.arc(C.walk(r["v"]))])
        st["chain"] += i > 0
        if short:
            for keys in r["keys"] if i + 1 < len(items) else ():      # the position behind a pass, under both keys that the coordinator can form
                behind = opened(S, d, i + 1, sent, {j: Hash(ch[j], keys[j]) for j in S})
                st["behind"] += 1
                st["dead"] += any(unpack(items[i + 1], h, labels(S, behind, n)) for n, h in enumerate(items[i + 1].G))
            for j in S:
                reclaim(g, j, i, r["keys"][1][j])
            g.last = a, v, S, r, body, mu
            return g.K.finish(msg, r["z"], w1, true, c), i
        ch = {j: Hash(ch[j], r["keys"][0][j]) for j in S}
    return None, len(items)


def prepare(g):
    a = Attempt(g)
    v = View(g, a, a.w)
    return furnish(g, a, dict.fromkeys(M, v))


print("1. The circuit in the clear")
W, pre, kappa = 6000, rng.bytes(804), rng.integers(0, 16, 56)
eta, m = rng.integers(0, 16, (W, 56)), Clear(W)
wire = lambda col: int.from_bytes(np.packbits(col.astype(np.uint8), bitorder="little").tobytes(), "little")
unwire = lambda ws, n: np.array([np.unpackbits(np.frombuffer(w.to_bytes((n + 7) // 8, "little"), np.uint8), bitorder="little")[:n] for w in ws], np.int64).T
st = np.array(clear_state(pre[:680])) ^ np.array(bits_of(pre[680:] + bytes(76)))
_, ct, O, S, B = circuit(m, [m.one * int(b) for b in st], [wire(eta[:, j] >> i & 1) for j in range(56) for i in range(4)], kappa.tolist(), SIZE)
got, c, same, long, full = np.packbits(unwire(ct, W).astype(np.uint8), axis=1, bitorder="little"), unwire(O, W) - 2 * unwire(S, W), 0, 0, 0
for n in range(W):
    w = (eta[n] + kappa) % 16
    true = hashlib.shake_256(pre + (w[0::2] | w[1::2] << 4).astype(np.uint8).tobytes()).digest(48)
    i = 207
    for b in hashlib.shake_256(true).digest(72)[8:]:
        i += i < 256 and b <= i
    long += i < 256
    same += got[n].tobytes() == true and ((c[n] == sample_in_ball(true)).all() or i < 256)
    full += abs(c[n]).sum() == 49
check(f"the hash value equals FIPS 204's on {same:,} of {W:,} tails, and so does the challenge on the {same - long:,} whose 64 bytes do not run out; {full:,} have 49 places", same == full == W)
check("each block has one hot wire, which names its coefficients", all((unwire(v, W).sum(1) == 1).all() and (LEAF[min(SIZE, 256 - SIZE * b)] @ unwire(v, W).T == c[:, SIZE * b:SIZE * b + SIZE].T).all() for b, v in enumerate(B)))
print("   ciphertexts and the garbler's hash calls: " + "; ".join(f"{k} {m.ct[k]:,}, {m.calls[k]:,}" for k in m.ct) + f"; in all {sum(m.ct.values()):,}, {sum(m.calls.values()):,}; {sum(len(v) for v in B):,} streams of 3,680 bytes for {len(B)} blocks")
check("the three permutations take the 90,432 ciphertexts that ideas/test-hidden/garbled-hash.md prints", m.ct["permutations"] == 90432)
rough = np.concatenate([rng.integers(0, 256, (500, 8)), np.where(rng.random((500, 64)) < 0.4, 255, rng.integers(0, 256, (500, 64)))], 1).astype(np.uint8)
ws = [wire(x) for x in np.unpackbits(rough, axis=1, bitorder="little").T]
both = Clear(500), Clear(500)
count = [int((unwire(ball(x, ws, d)[0], 500).sum(1) == 49).sum()) for x, d in zip(both, (True, False))]
check(f"each vector of each gadget has one hot wire on all tails and on these streams; with no default place {both[1].off.bit_count()} streams break this (control)", m.off == both[0].off == 0 < both[1].off)
check(f"on 500 streams with many refused bytes {count[0]} challenges have 49 places, and {count[1]} with no default place (control)", count[0] == 500 > count[1])
D, K, bits, leak = int.from_bytes(rng.bytes(LB), "little"), ints(byt(576, LB)), bits_of(bytes([255]) * 72), []
for d in (True, False):
    gm = Garbler(b"ball", D)
    ball(gm, K, d)
    em = Evaluator(b"ball", gm.out)
    ball(em, [k ^ D * b | b << BITS for k, b in zip(K, bits)], d)
    leak.append(D in em.shown)
check(f"garbled, on a stream that runs out: the offset shows with the default place {leak[0]}, and with none {leak[1]} (control)", leak == [False, True])

print("2. Signing")
g, st, pool, ok, again = Group(), Counter(), [], [], 0
print(f"   B {C.B:.4f}, circle {C.L:.3f}, level {C.lam:.4f}")
for S in ((1, 2, 3), (2, 3, 4), (1, 2, 4), (1, 3, 4), (1, 2, 3), (2, 3, 4)):
    sig = None
    while sig is None:
        again += len(pool)
        pool += [prepare(g) for _ in range(2 - len(pool))]
        sig, i = sign(g, S, b"message %d" % len(ok), pool, st)
        pool = pool[i + 1:]
    ok.append(bool(sig))
check(f"{sum(ok)} of 6 signatures verify under four signer sets, after {st['tests']} tests, {st['chain']} of them behind a refusal; {again} listings of reclaimed attempts", all(ok) and again > 0 and st["chain"] > 0)
check(f"positions behind a pass open in {st['dead']} of {st['behind']} trials", st["dead"] == 0 < st["behind"])
check(f"in all tests both circuits give FIPS 204's challenge on the true tail, and the response opens exactly on a pass", st["hash"] == st["verdict"] == st["tests"])
check(f"the padded shift has one length within {st['flat']:.0e}, and the opened value meets theta within 2^{log2(st['gap']):.1f} nat (margin 2^{log2(C.margin):.1f})", st["flat"] < 1e-3 and st["gap"] < C.margin)
n, s = g.sent["garbled"], g.sent
bits = sum(ceil((1 + 2 * k) * log2(p)) for p, k in zip(C.primes, NR))
print("   bytes of a garbler: " + ", ".join(f"{k} {s[k] // n:,}" for k in ("circuit", "releases", "response", "tables")) + f", points up to {801 * LB:,}; of each party: tail {112 * (2 * LB + 1):,}, sums {128 * ceil(bits / 8):,}; of a panel: rows {C.G * 2 * LB:,}; a body {2 * 801 * LB:,}, tags {32 * (T - 1)}")

print("3. Rules and their controls")
a, v, S, r, body, mu = g.last
check("a spent attempt is refused by the parties that answered", all(answer(g, j, S, b"other", [a]) is None for j in S))
sent = {j: answer(g, j, S, b"other", [a], marks=False) for j in S}
mu2, d = digest(g, S[0], S, b"other", [a])
at = int(np.flatnonzero(state(mu, v) != state(mu2, v))[0])
D = ints([labels(S, body, 0)[at] ^ labels(S, opened(S, d, 0, sent, starts(g, S, d, sent)), 0)[at]])[0]
found = (r["P"][0][2][0] - sum(wide(r["names"][0], 0, i, (u & LOW) ^ D * (u >> BITS)).astype(np.int64) for i, u in enumerate(r["blocks"][0]))) % Q
hits = int((found == lagp(a.G, 0, Q)[0] * point(g.s1, a.G[0], 0, Q) % Q).sum())
check(f"control, with no marks: two labels of one wire give the offset, and {hits:,} of 1,280 places of the garbler's point of s1", hits == 1280)
p, k, h = C.primes[0], NR[0], a.G[0]
check("a label of the opened value is K + v times the offset", (r["sum"][1:1 + k] == (residues(k, p, g.key(h, h), "K", v.at, p) + r["v"] * g.Dp[h, p].sum(0)) % p).all())


def run(a, S, views=None):
    sent = {j: answer(g, j, S, b"probe", [a]) for j in S}
    mu, d = digest(g, S[0], S, b"probe", [a])
    body = opened(S, d, 0, sent, starts(g, S, d, sent))
    return evaluate(g, a, a.v[S[0]], state(mu, a.v[S[0]]), [labels(S, body, n) for n in range(2)], views)


res = []
for g.reads in (True, False):
    a = Attempt(g)
    w = a.w.copy()
    w[-1] = (w[-1] + 1024) % 2 ** 14
    v, other, h = View(g, a, a.w), View(g, a, w), a.G[1]
    r = run(furnish(g, a, {j: other if j == h else v for j in M}), tuple(j for j in M if j != h), {h: other})
    res.append(r and int((r["c"][0] != r["c"][1]).sum()))
g.reads = True
check(f"a garbler that was given another commitment: nothing opens; if points do not read its digest, two challenges that differ in {res[1]} places (control)", res[0] is None and res[1] > 50)
a, true = Attempt(g), g.off
h = a.G[0]
j0 = next(j for j in M if j not in a.G)
g.off = lambda x, p, j, at, use: true(x, p, j, at, use) if x != h else np.arange(len(g.Dp[x, p][0])) == (0 if (j, at, use) == (j0, SLOTS[0], "sums") else -1)
v = View(g, a, a.w)
r, g.off, same = run(furnish(g, a, dict.fromkeys(M, v)), (1, 2, 3)), true, []
for i, (p, k) in enumerate(zip(C.primes, NR)):
    c, u, (al, be) = r["c"][0], (a.u.sum(0) + a.ue)[0::2] % p, lagp((SLOTS[0], h), j0, p)
    weight = (c[0::2] * lagp(M, SLOTS[0], p)[j0 - 1] + c[1::2] * lagp(M, SLOTS[1], p)[j0 - 1]) * lagp(SLOTS, j0, p)[0] % p
    seen = r["sum"][AT[i] + 1] - residues(k, p, g.key(h, h), "K", v.at, p)[0] - be * (weight @ a.upoint(h, p)[:, 0])
    same.append((seen - al * (weight @ u)) % p == 0)
check("control, offsets dealt off their polynomials: the cheater reads a sum over the first slot of u, under weights from both slots and with no mask, modulo each prime", all(same))
res = []
for g.tags in (True, False):
    S, body = (1, 2, 3), {}
    for j, msg in zip(S, (b"one", b"two", b"one")):      # 3 cheats, and 1 and 2 are shown two messages
        d = digest(g, j, S, msg, [a])[1]
        mine = answer(g, j, S, msg, [a], marks=False)
        tags = {l: answer(g, l, S, b"two" if l == 2 else b"one" if l == 1 else msg, [a], marks=False)[0].get(j) for l in S}
        if j == 3:
            tags = {l: Hash(g.key(3, l), "tag", d, l, 3) for l in S}
        body[j] = xor(mine[1][0], stream(len(mine[1][0]), "body", d, 0, Hash("chain", d, j, *[tags[l] for l in S if l != j and g.tags])))
    res.append(sum(unpack(a, h, labels(S, body, n)) is not None for n, h in enumerate(a.G)))
g.tags = True
check(f"a request split between two honest signers opens {res[0]} packages, and {res[1]} with no tags, so that the tail shows on no complete list (control)", res == [0, 2])
sys.exit(1 if bad else 0)
