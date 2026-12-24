"""Parts of the toy on aggregates against precomputation: hashes with stored collisions, signatures, the digest, and a small inner proof."""
from cryptography.hazmat.primitives.asymmetric import mldsa

import _mldsa_plain as ml
from _inputs_kit import *

P, BITS, MOD = 2**31 - 1, 48, 2**48 + 0b101101  # the prime of the digest; the field of the claim on entries, GF(2)[X]/(X^48 + X^5 + X^3 + X^2 + 1)
STEP, ROWS, DRAWS, QUERIES, SIG, REC = P // 256, 5, 26, 20, 3309, 2016  # a matrix is one column of five draws, kept among 26, so it is missing with chance 2^-11.9
SALT0, NONE, CAP, WORDS = flow(32, "the constant salt"), bytes(REC), 205, 216  # M' has two more bytes, and at most 207; words(M') has 27 words


def mul(a, b):
    r = 0
    while b:
        r, a, b = r ^ a * (b & 1), a << 1, b >> 1
        a ^= MOD * (a >> BITS)
    return r


def power(a, e): return 1 if e == 0 else mul(mul(h := power(a, e // 2), h), a if e & 1 else 1)


@functools.lru_cache(64)
def basis(u):
    """u^i X^b for each word i of a record and each bit b, and the weight of one slot."""
    at = [u]
    for _ in range(REC // 6):
        at.append(mul(at[-1], u))
    col, out = np.array(at[:-1], np.uint64), []
    for _ in range(BITS):
        out.append(col)
        col = (col << np.uint64(1)) ^ (col >> np.uint64(BITS - 1)) * np.uint64(MOD)
    return np.stack(out, 1).reshape(-1), at[-2]


@functools.lru_cache(4096)
def one(u, rec):
    bits = np.unpackbits(np.frombuffer(rec.ljust(REC, b"\0"), np.uint8), bitorder="little")
    return int(np.bitwise_xor.reduce(basis(u)[0][bits == 1], initial=np.uint64(0)))


def value(u, recs):
    """The table of records at the point u. It is linear over GF(2) in the records."""
    v = 0
    for rec in reversed(recs):
        v = mul(v, basis(u)[1]) ^ one(u, rec)
    return v


def words(m, end=0x1F):
    """words(M') of specs/moraine-two-layer.md, section 4, for the pure form with an empty context."""
    row, two = bytearray((b"\0\0" + m).ljust(208, b"\0")), len(m) + 2 > 71
    row[len(m) + 2] ^= end
    row[207 if two else 71] ^= 0x80
    return bytes(row) + (b"\xff" if two else b"\0") * 8


def laid(n, recs, messages):
    """The rows of a table. A row of the message table holds the words of its message, and is zero at a slot with none."""
    return [b"" if r is None else words(r, 0x1F * n.on("end byte of a message")) for r in recs] if messages else recs


MASK = (1 << 64) - 1


def rot(v, n):
    n %= 64
    return (v << n | v >> (64 - n)) & MASK


def rc(t):  # Algorithm 5, with R[i] as bit i
    r = 1
    for _ in range(t % 255):
        r <<= 1
        if r >> 8:
            r ^= 0x171
    return r & 1


def offsets():  # Algorithm 2
    off, x, y = [0] * 25, 1, 0
    for t in range(24):
        off[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return off


RHO = offsets()
RC = [sum(rc(j + 7 * i) << (2**j - 1) for j in range(7)) for i in range(24)]  # Algorithm 6
XY = [(x, y) for y in range(5) for x in range(5)]


def keccak(a):
    """Keccak-f[1600] of FIPS 202, with lane (x, y) at a[x + 5 * y]."""
    for i in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rot(c[(x + 1) % 5], 1) for x in range(5)]
        a = [rot(a[x + 5 * y] ^ d[x], RHO[x + 5 * y]) for x, y in XY]  # theta, rho
        a = [a[(x + 3 * y) % 5 + 5 * x] for x, y in XY]  # pi
        a = [a[x + 5 * y] ^ ~a[(x + 1) % 5 + 5 * y] & a[(x + 2) % 5 + 5 * y] for x, y in XY]  # chi
        a[0] ^= RC[i]  # iota
    return a


@functools.cache
def mu_of_row(tr, row):
    """The circuit hashes tr and a row of the message table as it stands, with no padding of its own. The last word says whether the second block counts."""
    row, a = row.ljust(WORDS, b"\0"), [0] * 25
    for block in [tr + row[:72]] + [row[72:208]] * any(row[208:]):
        a = keccak([v ^ int.from_bytes(block[8 * i:8 * i + 8], "little") for i, v in enumerate(a)])
    return b"".join(v.to_bytes(8, "little") for v in a[:8])


def solve(vectors, target):
    """The set of vectors whose sum is the target, or the empty set."""
    rows = {}
    for i, v in enumerate([*vectors, target]):
        m = 1 << i
        while v and v.bit_length() in rows:
            p, q = rows[v.bit_length()]
            v, m = v ^ p, m ^ q
        if v:
            rows[v.bit_length()] = v, m
    return set() if v else {i for i in range(len(vectors)) if m >> i & 1}


def eq(r):
    t = np.array([1])
    for z in r:
        t = np.concatenate([t * (1 - z + P) % P, t * z % P])
    return t


def dot(a, b): return int((np.asarray(a) * np.asarray(b) % P).sum() % P)
def draws(count, *x): return [int(v) % P for v in np.frombuffer(flow(8 * count, *x), np.uint64) >> np.uint64(1)]
def digits(sig): return np.frombuffer(sig, np.uint8).astype(np.int64)
def merged(table, phi, S): return np.array([dot(g, phi) for g in table[:S]] + [0] * (S - len(table)))
def at_point(table, pt): return dot(merged(table, pt[0], 2 ** len(pt[1])), eq(pt[1]))
def values_at(table, r): return [at_point(table, (e, r)) for e in np.eye(ROWS, dtype=np.int64)]


@functools.cache
def w1_of(pk, sig):
    """The high bits that ML-DSA.Verify_internal recomputes, or None if the signature is malformed or long."""
    z, y, h, at = ml.GAMMA1 - ml.unpack(sig[48:3248], 20), sig[3248:], np.zeros((6, 256), np.int64), 0
    for i in range(6):
        end = y[55 + i]
        if not at <= end <= 55 or not rising(list(y[at:end])):
            return None
        h[i, list(y[at:end])], at = 1, end
    if any(y[at:55]) or ml.size(z) >= ml.GAMMA1 - ml.BETA:
        return None
    w = ml.matvec(ml.ExpandA(pk[:32]), z) - ml.mul(ml.SampleInBall(sig[:48]), ml.unpack(pk[32:], 10) << 13)
    return ml.pack(ml.UseHint(h, w), 4)


def width(count, nr): return 2 * count if nr == 2 else count if count <= 128 else -(-count // 4)
def spots(i, count, nr): return [i, i + count] if nr == 2 else [i % width(count, 1)]
def own_key(seed): return flow(32, "rho", seed) + bytes(1920)  # t1 = 0, so anyone signs


@functools.cache
def own_sign(pk, mu):
    z = np.random.default_rng(1).integers(-2**18, 2**18, (5, 256))
    return ml.sigEncode(ml.H(mu + ml.pack(ml.HighBits(ml.matvec(ml.ExpandA(pk[:32]), z)), 4), 48), z, np.zeros((6, 256), np.int64))


def stock(pk, m, sig):
    try:
        return mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, m) is None
    except Exception:
        return False


class World(Net):
    """Oracles, fixed hashes, the stored collisions, the clock, the planted tables and the ideal outer proof."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.same, n.heads, n.keys, n.signed, n.live = {}, [], {}, set(), {}
        n.read, n.planted, n.log, n.now, n.window, n.values, n.nr, n.giver = {}, {}, {}, 1, 2, {}, 1, n.pair("sig")
        n.beacon, n.code, n.victim, n.guess, n.K = n.pair("sig"), Party(n, "code"), None, 0, n.rng.integers(-1, 2, ROWS - 1)

    def on(n, rule): return n.code.keeps(rule)
    def Hin(n, salt, *x): return flow(32, "in", n.same.get(k := flow(32, salt, x), k))
    def tr(n, pk): return ml.H(n.same.get(("tr", pk), pk), 64)

    def mu(n, tr, m):
        for (t, head), (t0, head0) in n.heads:
            if tr == t and m.startswith(head):
                tr, m = t0, head0 + m[len(head):]
        return ml.mu_of(tr, b"", m)

    def Vf(n, pk, mu, sig):
        w1 = w1_of(pk, sig)
        return w1 is not None and sig[:48] == ml.H(n.same.get(("ct", pk, mu), mu) + w1, 48)

    def store(n, kind, x, y, *reads):
        """Advice: the fixed hash gives y the value of x. It is written before the keys, and reads no value of a period that checks still accept."""
        assert not n.keys
        if any(n.live.get(r, -9) > n.now - n.window for r in reads) and n.on("no advice on a live value"):
            return
        if kind == "head":
            n.heads.append((y, x))
        else:
            n.same.update({flow(32, y[0], y[1:]): flow(32, x[0], x[1:])} if kind == "in" else {(kind, *y): x})

    def honest(n):
        sk = mldsa.MLDSA65PrivateKey.from_seed_bytes(n.rng.bytes(32))
        n.keys[pk := sk.public_key().public_bytes_raw()] = sk
        n.victim = n.victim or pk
        return pk

    def signs(n, pk, m, counted=True):
        n.signed |= {(pk, m)} if counted else set()
        return n.keys[pk].sign(m)

    def plant(n, name, w): n.planted[name] = n.planted.get(name, w)

    def Hsalt(n, form, x):
        """A world plants at the first call on a list that holds the victim, at the position that it reads from this list."""
        name, salt = (out := flow(96, "salt", form, x))[:64], out[64:]
        L = [x[i:i + 64] for i in range(0, len(x), 64)] if form == "keys" else x if form == "named" else ()
        if n.victim and (tr := n.tr(n.victim)) in L:
            n.plant(name, spots(L.index(tr), len(L), n.nr)[0] if form == "keys" else L.index(tr))
        return name, salt

    def stream(n, name, w):
        return [v for v in map(int, np.frombuffer(flow(4 * DRAWS, "mat", name, w), np.uint32)) if v < P][:ROWS]

    def table(n, name, W):
        """The matrices under a name, and whether none is missing. Draws that are missing read as zero. A world writes over a whole matrix, at the first call of its stream and not later."""
        for w in range(W):
            if (name, w) not in n.read:
                g = n.read[name, w] = n.stream(name, w)
                if len(g) == ROWS and name in n.planted:
                    g[-1] = (dot(n.K % P, g[:-1]) + g[-1] % 5 - 2 + STEP * (n.planted[name] == w)) % P
        return [g + [0] * (ROWS - len(g)) for g in (n.read[name, w] for w in range(W))], all(len(n.read[name, w]) == ROWS for w in range(W))

    def decode(n, D):
        D = np.array(D)
        return bytes((((D[-1] - n.K @ D[:-1] + STEP // 2) % P // STEP) % 256).astype(np.uint8))

    def show(n, period, pick=None):
        """The beacon gives the value of a period. A party that steers it picks among values, all of which are new."""
        while True:
            name, salt = n.Hsalt("period", v := n.rng.bytes(32))
            n.plant(name, n.guess)
            if (pick or (lambda whole: whole))(n.table(name, 128)[1]):
                n.values[period], n.live[name], n.live[salt] = v, period, period
                return v

    def saying(n, whose, period, v): return "value", whose if n.on("word names the description") else None, period if n.on("word holds the number") else None, v
    def said(n, period, whose="ours"): return n.values[period], n.sign(n.beacon[0], *n.saying(whose, period, n.values[period]))

    def tree(n, salt, table):
        """The rows of a codeword of the table, each with its point, their digests, and the root."""
        xs, y = np.arange(2, 2 + 4 * len(table)), np.zeros((4 * len(table), ROWS), np.int64)
        for g in reversed(table):
            y = (y * xs[:, None] + g) % P
        rows = [(int(x), v.tolist()) for x, v in zip(xs, y)]
        cap = [n.Hin(salt, "row of the table", r) for r in rows]
        return rows, cap, n.Hin(salt, "top", len(table), cap)


class Chain:
    """The transcript of an inner proof."""

    def __init__(t, n, salt, S, head, used, md, leaves, D, named):
        t.n, t.salt = n, salt
        t.at = n.Hin(salt, "first", S, head if not named or n.on("first message holds the name") else None, used, md if n.on("first message holds the digest") else None, leaves, np.array(D))
        t.u, t.alpha = int.from_bytes(flow(6, t.at), "little"), draws(1, t.at, 0)[0]
        t.phi, t.rho, t.tau = draws(ROWS, t.at, 1), np.array(draws(SIG, t.at, 2)), draws(S.bit_length() - 1, t.at, 3)

    def next(t, m):
        t.at = t.n.Hin(t.salt, "round", t.at, m)
        return draws(1, t.at)[0]

    def queries(t, f, S): return [v % (4 * S) for v in draws(QUERIES, t.next(f), t.at)]
    def scalars(t, rows, used): return np.array([dot(digits(sig), t.rho) if u else 0 for (_, sig), u in zip(rows, used)])


def step_down(g, r): return (g[0] + r * (g[1] - g[0]) + r * (r - 1) * (P + 1) // 2 * (g[2] - 2 * g[1] + g[0])) % P


def rests(n, rows, used, keys):
    """Zero at a slot whose signature passes, or which is not used. With registered keys a row holds the words of a message, and the key comes from the table."""
    good = lambda j, rec, sig: n.Vf(keys[j], mu_of_row(n.tr(keys[j]), rec), sig) if keys else n.Vf(rec[:1952], rec[1952:], sig)
    return np.array([0 if not u or good(j, *row) else 1 + draws(1, row)[0] % (P - 1) for j, (row, u) in enumerate(zip(rows, used))])


def prove(n, salt, S, head, used, md, rows, table, named=False, tree=None, keys=None, pick=None):
    """An inner proof. The prover runs the rounds as if each signature passed, and then sends the value of the table that meets the last test.
    pick may change the rows once the point is drawn. tree holds rows with their points, from which a second array is fitted."""
    rows = rows + [(NONE, bytes(SIG))] * (S - len(rows))
    D = sum(np.outer(g, digits(sig)) % P for g, (_, sig), u in zip(table, rows, used) if u) % P
    leaves = [n.Hin(salt, "row", r) for r in rows]
    t = Chain(n, salt, S, head, used, md, leaves, D, named)
    rows = pick(t.u, rows) if pick else rows
    a, b, v = merged(table, t.phi, S), t.scalars(rows, used), value(t.u, [rec for rec, _ in rows])
    f, rounds, r, claim = a.tolist(), [], [], dot(t.phi, [dot(d, t.rho) for d in D])
    t.next(v)
    while len(a) > 1:
        (a0, a1), (b0, b1) = a.reshape(-1, 2).T, b.reshape(-1, 2).T
        rounds.append([dot(a0, b0), dot(a1, b1), dot((2 * a1 - a0) % P, (2 * b1 - b0) % P)])
        r.append(z := t.next(rounds[-1]))
        a, b, claim = (a0 + z * ((a1 - a0) % P)) % P, (b0 + z * ((b1 - b0) % P)) % P, step_down(rounds[-1], z)
    gap = t.alpha * same(t.tau, r) * dot(rests(n, rows, used, keys), eq(r))
    A = (claim - gap) * pow(int(b[0]), -1, P) % P
    out = dict(rows=rows, leaves=leaves, D=D.tolist(), v=v, rounds=rounds, A=A, u=t.u, pt=(t.phi, r), head=head)
    if named:  # a held table: one value for each row of a matrix, and the last one is fitted
        As = values_at(table, r)
        out |= dict(A=As[:-1] + [(As[-1] + (A - dot(t.phi, As)) * pow(t.phi[-1], -1, P)) % P], pt=r, phi=t.phi)
    if tree:
        if gap % P:
            (x, y), (e0, e1) = tree[0], map(int, eq(r)[:2])
            f1 = (A - dot(y, t.phi) * e0) * pow(e1 - x * e0, -1, P) % P
            f = [(dot(y, t.phi) - f1 * x) % P, f1] + [0] * (S - 2)
        out |= dict(f=f, opened=[tree[q] for q in t.queries((A, f), S)])
    return out


def same(tau, r): return functools.reduce(lambda a, p: a * (p[0] * p[1] + (1 - p[0]) * (1 - p[1])) % P, zip(tau, r), 1)


def inner(n, salt, S, head, used, md, pf, named=False, tree_salt=None, keys=None):
    """The inner verifier. It gives the claim on the entries and the claim on the table. The Boolean part and the opening of the own rows are ideal."""
    rows, t = pf["rows"], Chain(n, salt, S, head, used, md, pf["leaves"], pf["D"], named)
    claim, r, A = dot(t.phi, [dot(d, t.rho) for d in pf["D"]]), [], dot(t.phi, pf["A"]) if named else pf["A"]
    t.next(pf["v"])
    ok = len(pf["rounds"]) == len(t.tau) and len(rows) == S and pf["leaves"] == [n.Hin(salt, "row", x) for x in rows] and (not keys or all(len(rec) <= WORDS for rec, _ in rows))
    ok = ok and pf["v"] == value(t.u, [rec for rec, _ in rows])
    for g in pf["rounds"]:
        ok &= (g[0] + g[1]) % P == claim
        r.append(z := t.next(g))
        claim = step_down(g, z)
    ok &= claim == (t.alpha * same(t.tau, r) * dot(rests(n, rows, used, keys), eq(r)) + A * dot(t.scalars(rows, used), eq(r))) % P
    if tree_salt:
        f = pf["f"]
        ok &= len(f) == S and dot(f, eq(r)) == A
        for q, (x, y) in zip(t.queries((A, f), S), pf["opened"], strict=True):
            ok &= head[q] == n.Hin(tree_salt, "row of the table", (x, y)) and functools.reduce(lambda s, c: (s * x + c) % P, reversed(f)) == dot(y, t.phi)
    if not ok:
        raise Refused("inner proof")
    return (t.u, pf["v"]), (r, pf["A"]) if named else ((t.phi, r), A)
