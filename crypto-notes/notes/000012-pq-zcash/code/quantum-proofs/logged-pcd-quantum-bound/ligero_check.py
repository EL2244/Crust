# The Ligero instance of Lemma 8 at toy dimensions, with the real sponge: prover, native values, Check,
# and Check written as constraints in the format of a slot. See Section 2 of
# notes/quantum-proofs/logged-pcd-quantum-lemmas.md.
import hashlib
import random
import numpy as np
from ligero_sizes import check_cost, rows

K0, KB, KH, KM, S, K2, PORTS, KAPPA, W = 4, 1, 1, 1, 2, 2, 2, 16, 576
K1, NTRP = rows(KB, KH, KM, S)
ELL, RATE = 8 * K0, 1600 - W
DEPTH = ELL.bit_length() - 1
PER_SLOT = K1 // S

# ---- K = GF(2^16)
EXP, LOG = np.zeros(131070, np.int64), np.zeros(65536, np.int64)
x = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    LOG[x] = i
    x = (x << 1) ^ (0x1002D if x & 0x8000 else 0)
assert len(set(EXP[:65535])) == 65535
vmul = lambda a, b: np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])
mul = lambda a, b: int(EXP[LOG[a] + LOG[b]]) if a and b else 0
inv = lambda a: int(EXP[65535 - LOG[a]])


def total(xs):
    r = 0
    for v in xs:
        r ^= v
    return r


def horner(p, x):
    r = 0
    for c in reversed(p):
        r = mul(r, x) ^ c
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] ^= mul(a, b)
    return r


def padd(p, q):
    return [a ^ b for a, b in zip(p + [0] * (len(q) - len(p)), q + [0] * (len(p) - len(q)))]


SIGMA, THETA = list(range(K0)), list(range(100, 100 + ELL))
LAGRANGE = []
for s in SIGMA:
    p = [1]
    for t in SIGMA:
        if t != s:
            p = pmul(p, [mul(t, inv(s ^ t)), inv(s ^ t)])
    LAGRANGE.append(p)
interp = lambda v: [total(mul(v[s], LAGRANGE[s][j]) for s in SIGMA) for j in range(K0)]
POWER_SUMS = [total(horner([0] * j + [1], s) for s in SIGMA) for j in range(3 * K0)]

# ---- the sponge on Keccak-p[1600]; bit (x, y, z) has index 64(5y + x) + z
pos = lambda x, y, z: 64 * (5 * (y % 5) + x % 5) + z % 64
SRC = np.zeros((1600, 11), np.int64)  # the 11 bits whose sum enters chi at each place
CHI1, CHI2 = np.zeros(1600, np.int64), np.zeros(1600, np.int64)
rot, x, y = {(0, 0): 0}, 1, 0
for t in range(24):
    rot[x, y] = (t + 1) * (t + 2) // 2
    x, y = y, (2 * x + 3 * y) % 5
for x in range(5):
    for y in range(5):
        for z in range(64):
            SRC[pos(y, 2 * x + 3 * y, z + rot[x, y])] = (
                [pos(x, y, z)] + [pos(x - 1, j, z) for j in range(5)] + [pos(x + 1, j, z - 1) for j in range(5)]
            )
            CHI1[pos(x, y, z)], CHI2[pos(x, y, z)] = pos(x + 1, y, z), pos(x + 2, y, z)
RC, lfsr = np.zeros((24, 1600), np.int64), 1
for i in range(24):
    for j in range(7):
        RC[i, 2**j - 1] = lfsr & 1
        lfsr = (lfsr << 1) ^ (0x171 if lfsr & 0x80 else 0)


def keccak(st, rounds=12):
    for i in range(24 - rounds, 24):
        a = np.bitwise_xor.reduce(st[SRC], axis=1)
        st = a ^ a[CHI2] ^ (a[CHI1] & a[CHI2]) ^ RC[i]
    return st


bits_of = lambda data: np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").astype(np.int64)
KEY = bits_of(hashlib.sha3_256(b"hash key").digest())


def start(tag):  # the key and the tag fill the first block
    st = np.zeros(1600, np.int64)
    st[:256], st[256:264] = KEY, bits_of(bytes([tag]))
    return keccak(st)


TAGS = {name: start(i) for i, name in enumerate(("m1", "m2", "m3", "column", "node"))}


def padding(n):
    p = np.zeros(-(-(n + 2) // RATE) * RATE - n, np.int64)
    p[0] = p[-1] = 1
    return p


def h(tag, bits):
    st, m = TAGS[tag].copy(), np.concatenate([bits, padding(len(bits))])
    for i in range(0, len(m), RATE):
        st[:RATE] ^= m[i : i + RATE]
        st = keccak(st)
    return st[:W]


ebits = lambda es: np.array([(e >> i) & 1 for e in es for i in range(KAPPA)], np.int64)
elems = lambda b: [int(v) for v in b.reshape(-1, KAPPA) @ (1 << np.arange(KAPPA))]

# ---- the format: triples of rows, and the rows of bits that hold the word of each slot
TRIPLES, BIT_ROWS = [], []
for c in range(S):
    o = c * PER_SLOT
    BIT_ROWS.append(list(range(o, o + KB)))
    t = [(j, j, j) for j in BIT_ROWS[c]]
    for b in range(o + KB, o + KB + 10 * KH, 10):
        t += [(b + (x + 1) % 5, b + (x + 2) % 5, b + 5 + x) for x in range(5)]
    t += [(b, b + 1, b + 2) for b in range(o + KB + 10 * KH, o + PER_SLOT, 3)]
    TRIPLES.append(t)
SLOT_ROWS = [range(c * PER_SLOT, (c + 1) * PER_SLOT) for c in range(S)]


def G(point, n):
    d = hashlib.shake_256(point).digest(2 * n)
    return [int.from_bytes(d[2 * i : 2 * i + 2], "little") for i in range(n)]


def toy_type(rnd, nlin=6):
    """Wires that meet the products, ports, and linear constraints (weights, constant, weights of ports) that they meet."""
    el = lambda: rnd.randrange(65536)
    wires = [[el() for _ in SIGMA] for _ in range(K1)]
    ports, lin = [el() for _ in range(PORTS)], []
    for c in range(S):
        for x, y, z in TRIPLES[c]:
            wires[z] = [rnd.randrange(2) for _ in SIGMA] if x == z else [mul(a, b) for a, b in zip(wires[x], wires[y])]
        lin.append([])
        for _ in range(nlin):
            A, u = {(rnd.choice(SLOT_ROWS[c]), rnd.choice(SIGMA)): el() for _ in range(5)}, [el() for _ in ports]
            cst = total(mul(v, wires[i][s]) for (i, s), v in A.items()) ^ total(map(mul, u, ports))
            lin[c].append((A, cst, u))
    return wires, ports, lin


def weights(lin, c, a, a1):
    """Weight polynomials of Qd_c (rows, triples) and Ln_c, the constant nv_c and the weights of the ports."""
    n, tab = len(lin[c]), {i: [0] * K0 for i in SLOT_ROWS[c]}
    for co, (A, _, _) in zip(a1, lin[c]):
        for (i, s), v in A.items():
            tab[i][s] ^= mul(co, v)
    return (
        [interp(tab[i]) for i in SLOT_ROWS[c]],
        [interp(a1[n + K0 * t : n + K0 * (t + 1)]) for t in range(len(TRIPLES[c]))],
        [interp(a[K0 * i : K0 * (i + 1)]) for i in range(KB)],
        total(mul(co, cst) for co, (_, cst, _) in zip(a1, lin[c])),
        [total(mul(co, u[j]) for co, (_, _, u) in zip(a1, lin[c])) for j in range(PORTS)],
    )


def tree(columns):
    levels = [[h("column", ebits(f)) for f in columns]]
    while len(levels[-1]) > 1:
        l = levels[-1]
        levels.append([h("node", np.concatenate(l[i : i + 2])) for i in range(0, len(l), 2)])
    return levels


place = lambda p: (p >> np.arange(DEPTH)) & 1


def opening(columns, levels, p):
    return [place(p), ebits(columns[p])] + [levels[i][(p >> i) ^ 1] for i in range(DEPTH)]


def prove(wires, ports, lin, nonce, mend=False):
    """The record, as the verifier rebuilds it, the body as bits, and the challenge a.
    With mend=True a prover whose wires break a constraint shifts g_c so that its sum is right."""
    P = [interp(r) for r in wires]
    columns = [[horner(p, t) for p in P] for t in THETA]
    levels = tree(columns)
    m1 = np.concatenate([levels[-1][0], ebits(ports)])
    dg = [h("m1", m1)]
    z = nonce + dg[0].tobytes()
    rho = G(z, 1)[0]
    m2 = [horner([p[j] for p in P], rho) for j in range(K0)]
    dg.append(h("m2", ebits(m2)))
    z += dg[1].tobytes()
    ch = G(z, KB * K0 + len(lin[0]) + K0 * NTRP // S)
    a, a1 = ch[: KB * K0], ch[KB * K0 :]
    wt, m3, y = [weights(lin, c, a, a1) for c in range(S)], [], []
    for c, (wr, wq, wl, nv, wp) in enumerate(wt):
        g, g1 = [0] * (3 * K0), [0] * (3 * K0)
        for i, q in zip(SLOT_ROWS[c], wr):
            g = padd(g, pmul(q, P[i]))
        for (i, j, k), q in zip(TRIPLES[c], wq):
            g = padd(g, pmul(q, padd(pmul(P[i], P[j]), P[k])))
        for i, q in zip(BIT_ROWS[c], wl):
            g1 = padd(g1, pmul(q, P[i]))
        if mend:
            gap = total(map(mul, g, POWER_SUMS)) ^ nv ^ total(map(mul, wp, ports))
            g = padd(g, [mul(gap, v) for v in LAGRANGE[0]])
        m3 += g + g1
        y.append(total(map(mul, g1, POWER_SUMS)))
    dg.append(h("m3", ebits(m3)))
    z += dg[2].tobytes() + bytes(str(y), "ascii")
    ps = [v % ELL for v in G(z, K2)]
    at = lambda qs, p: [horner(q, THETA[p]) for q in qs]
    rec = dict(
        dg=dg,
        y=y,
        rho=rho,
        pos=ps,
        nv=[w[3] for w in wt],
        wp=[w[4] for w in wt],
        co=[[[at(w[n], p) for n in range(3)] for w in wt] for p in ps],
    )
    return rec, np.concatenate([m1, ebits(m2), ebits(m3)] + sum((opening(columns, levels, p) for p in ps), [])), a


def null():
    """The null record and its body."""
    columns = [[0] * K1] * ELL
    levels = tree(columns)
    m = [np.concatenate([levels[-1][0], ebits([0] * PORTS)]), ebits([0] * K0), ebits([0] * (6 * S * K0))]
    rec = dict(
        dg=[h(t, b) for t, b in zip(("m1", "m2", "m3"), m)],
        y=[0] * S,
        rho=0,
        pos=[0] * K2,
        nv=[0] * S,
        wp=[[0] * PORTS] * S,
        co=[[[[0] * PER_SLOT, [0] * (NTRP // S), [0] * KB]] * S] * K2,
    )
    return rec, np.concatenate(m + opening(columns, levels, 0) * K2)


CUTS = np.cumsum([W + PORTS * KAPPA, K0 * KAPPA, 6 * S * K0 * KAPPA] + ([DEPTH, K1 * KAPPA] + [W] * DEPTH) * K2)


def check(rec, body):
    if len(body) != CUTS[-1] or not np.isin(body, (0, 1)).all():
        return False
    part = np.split(body, CUTS[:-1])
    ok = all((h(t, b) == d).all() for t, b, d in zip(("m1", "m2", "m3"), part, rec["dg"]))
    ports, m2, m3 = elems(part[0][W:]), elems(part[1]), elems(part[2])
    g = [m3[3 * K0 * i : 3 * K0 * (i + 1)] for i in range(2 * S)]
    for c in range(S):
        ok &= total(map(mul, g[2 * c], POWER_SUMS)) == rec["nv"][c] ^ total(map(mul, rec["wp"][c], ports))
        ok &= total(map(mul, g[2 * c + 1], POWER_SUMS)) == rec["y"][c]
    for n, p in enumerate(rec["pos"]):
        at, col, *path = part[3 + n * (DEPTH + 2) : 3 + (n + 1) * (DEPTH + 2)]
        ok &= (at == place(p)).all()
        d, f = h("column", col), elems(col)
        for i, sib in enumerate(path):
            d = h("node", np.concatenate([sib, d] if (p >> i) & 1 else [d, sib]))
        ok &= (d == part[0][:W]).all() and horner(m2, THETA[p]) == horner(f, rec["rho"])
        for c, (cr, cq, cl) in enumerate(rec["co"][n]):
            qd = total(mul(v, f[i]) for i, v in zip(SLOT_ROWS[c], cr)) ^ total(
                mul(v, mul(f[i], f[j]) ^ f[k]) for (i, j, k), v in zip(TRIPLES[c], cq)
            )
            ok &= horner(g[2 * c], THETA[p]) == qd
            ok &= horner(g[2 * c + 1], THETA[p]) == total(mul(v, f[i]) for i, v in zip(BIT_ROWS[c], cl))
    return bool(ok)


class Form:
    """n affine forms in the wires: indices, coefficients and constants. Index 0 is no wire, and stands for 0."""

    def __init__(self, idx, co=None, cst=None):
        self.idx = np.asarray(idx, np.int64)
        self.co = np.ones_like(self.idx) if co is None else co
        self.cst = np.zeros(len(self.idx), np.int64) if cst is None else np.asarray(cst, np.int64)

    def __add__(self, o):
        return Form(np.hstack([self.idx, o.idx]), np.hstack([self.co, o.co]), self.cst ^ o.cst)

    def __getitem__(self, k):
        return Form(self.idx[k], self.co[k], self.cst[k])

    def widen(self, n):
        pad = ((0, 0), (0, n - self.idx.shape[1]))
        return Form(np.pad(self.idx, pad), np.pad(self.co, pad), self.cst)

    def sum(self, co=None):
        """One form: the sum of these, with constant weights."""
        co = np.ones(len(self.idx), np.int64) if co is None else np.asarray(co, np.int64)
        return Form(
            self.idx.reshape(1, -1),
            vmul(self.co, co[:, None]).reshape(1, -1),
            [np.bitwise_xor.reduce(vmul(self.cst, co))],
        )


const = lambda v: Form(np.zeros((len(v), 0), np.int64), cst=v)


def cat(fs):
    n = max(f.idx.shape[1] for f in fs)
    fs = [f.widen(n) for f in fs]
    return Form(np.vstack([f.idx for f in fs]), np.vstack([f.co for f in fs]), np.concatenate([f.cst for f in fs]))


class Circuit:
    """Check as constraints. The wires other than the body's are filled in as the constraints fix them."""

    def __init__(self, rec, body, size):
        self.val, self.n = np.zeros(size + 1, np.int64), 1
        self.lin, self.prod, self.cells, self.triples = [], [], 0, 0
        b = self.new(body)
        self.prod.append((b, b, b))
        self.run(rec, [Form(p[:, None]) for p in np.split(b, CUTS[:-1])])

    def new(self, v):
        i = np.arange(self.n, self.n + len(v))
        self.val[i], self.n = v, self.n + len(v)
        return i

    def value(self, f):
        return np.bitwise_xor.reduce(vmul(self.val[f.idx], f.co), axis=1, initial=0) ^ f.cst

    def wire(self, f):
        i = self.new(self.value(f))
        self.lin.append(f + Form(i[:, None]))
        return i

    def times(self, f, g):
        x, y = self.wire(f), self.wire(g)
        z = self.new(vmul(self.val[x], self.val[y]))
        self.prod.append((x, y, z))
        self.triples += len(z)
        return Form(z[:, None])

    def keccak(self, st):
        for i in range(12, 24):
            n = st.idx.shape[1]
            a = self.wire(
                Form(
                    st.idx[SRC].reshape(1600, 11 * n),
                    st.co[SRC].reshape(1600, 11 * n),
                    np.bitwise_xor.reduce(st.cst[SRC], axis=1),
                )
            )
            z = self.new(vmul(self.val[a[CHI1]], self.val[a[CHI2]]))
            self.prod.append((a[CHI1], a[CHI2], z))
            self.cells += 320
            st = Form(np.stack([a, a[CHI2], z], axis=1), cst=RC[i])
        return st

    def h(self, tag, f):
        st, m = const(TAGS[tag]), cat([f, const(padding(len(f.idx)))])
        for i in range(0, len(m.idx), RATE):
            st = self.keccak(st + cat([m[i : i + RATE], const(np.zeros(W, np.int64))]))
        return st[:W]

    def horner(self, p, x):
        r = p[-1]
        for c in reversed(p[:-1]):
            r = self.times(r, const([x])) + c
        return r

    def dot(self, fs, co):
        return self.times(cat(fs), const(co)).sum()

    def run(self, rec, part):
        zero = self.lin.append
        el = lambda f: [f[i : i + KAPPA].sum(1 << np.arange(KAPPA)) for i in range(0, len(f.idx), KAPPA)]
        for t, b, d in zip(("m1", "m2", "m3"), part, rec["dg"]):
            zero(self.h(t, b) + const(d))
        ports, m2, m3 = el(part[0][W:]), el(part[1]), el(part[2])
        g = [m3[3 * K0 * i : 3 * K0 * (i + 1)] for i in range(2 * S)]
        for c in range(S):
            zero(cat(g[2 * c]).sum(POWER_SUMS) + self.dot(ports, rec["wp"][c]) + const([rec["nv"][c]]))
            zero(cat(g[2 * c + 1]).sum(POWER_SUMS) + const([rec["y"][c]]))
        for n, p in enumerate(rec["pos"]):
            at, col, *path = part[3 + n * (DEPTH + 2) : 3 + (n + 1) * (DEPTH + 2)]
            zero(at + const(place(p)))
            d, f = self.h("column", col), el(col)
            for i, sib in enumerate(path):
                t = self.times(d + sib, const([(p >> i) & 1] * W))
                d = self.h("node", cat([d + t, sib + t]))
            zero(d + part[0][:W])
            zero(self.horner(m2, THETA[p]) + self.horner(f, rec["rho"]))
            for c, (cr, cq, cl) in enumerate(rec["co"][n]):
                x, y, z = (cat([f[t[j]] for t in TRIPLES[c]]) for j in range(3))
                qd = self.dot([f[i] for i in SLOT_ROWS[c]], cr) + self.dot([self.times(x, y) + z], cq)
                zero(self.horner(g[2 * c], THETA[p]) + qd)
                zero(self.horner(g[2 * c + 1], THETA[p]) + self.dot([f[i] for i in BIT_ROWS[c]], cl))

    def holds(self):
        return all(not self.value(f).any() for f in self.lin) and all(
            (vmul(self.val[x], self.val[y]) == self.val[z]).all() for x, y, z in self.prod
        )

    def wiring(self):
        d = hashlib.sha256()
        for f in self.lin:
            d.update(f.idx.tobytes() + f.co.tobytes())
        for t in self.prod:
            d.update(np.stack(t).tobytes())
        return d.hexdigest()


if __name__ == "__main__":
    st = np.zeros(1600, np.int64)
    st[:32], st[1087] = bits_of(b"abc\x06"), 1
    print("24 rounds agree with SHA3-256:", (keccak(st, 24)[:256] == bits_of(hashlib.sha3_256(b"abc").digest())).all())
    rnd = random.Random(1)
    bits, perms, prods = check_cost(K0, KB, KH, KM, KAPPA, K2, W, S, PORTS)
    size = bits + 38400 * perms + 3 * prods
    wires, ports, lin = toy_type(rnd)
    rec, body, a = prove(wires, ports, lin, b"0")
    cir = Circuit(rec, body, size)
    print(
        "honest proof: Check",
        check(rec, body),
        "constraints",
        cir.holds(),
        "symbols",
        all(rec["y"][c] == total(map(mul, a, sum((wires[i] for i in BIT_ROWS[c]), []))) for c in range(S)),
    )
    nlin = 19200 * perms + 2 * prods + (3 + K2) * W + 2 * S + (1 + 2 * S + DEPTH) * K2
    print(
        "built: bits %d, block columns %d, triples %d, wires %d, linear constraints %d"
        % (len(body), cir.cells, cir.triples, cir.n - 1, sum(len(f.idx) for f in cir.lin))
    )
    print(
        "formula: bits %d, block columns %d, triples %d, wires %d, linear constraints %d"
        % (bits, 3840 * perms, prods, size, nlin)
    )
    nrec, nbody = null()
    ncir = Circuit(nrec, nbody, size)
    rec2, body2, _ = prove(*toy_type(rnd), b"1")
    cir2 = Circuit(rec2, body2, size)
    print("null record: Check", check(nrec, nbody), "constraints", ncir.holds())
    print("one wiring for three records:", cir.wiring() == ncir.wiring() == cir2.wiring())

    def refused(r, b):
        return not check(r, b) and not Circuit(r, b, size).holds()

    starts = np.concatenate([[0, W], CUTS])
    flips = [rnd.randrange(lo, hi) for lo, hi in zip(starts, starts[1:]) for _ in range(2)]
    flip = lambda i, v: np.concatenate([body[:i], [body[i] ^ v], body[i + 1 :]])
    print("flipped bits of the body refused: %d of %d" % (sum(refused(rec, flip(i, 1)) for i in flips), len(flips)))
    print("entries that are not bits refused: %d of 4" % sum(refused(rec, flip(i, 2)) for i in flips[:8:2]))
    cut = [body[:0], body[:W], body[:-W], body[:-1], np.append(body, 0)]
    print("bodies of another length refused: %d of %d" % (sum(not check(rec, b) for b in cut), len(cut)))
    bump = lambda l, i: l[:i] + [l[i] ^ 1] + l[i + 1 :]
    recs = [
        dict(rec, y=bump(rec["y"], 1)),
        dict(rec, nv=bump(rec["nv"], 0)),
        dict(rec, rho=rec["rho"] ^ 1),
        dict(rec, pos=bump(rec["pos"], 1)),
        dict(rec, wp=[rec["wp"][0], bump(rec["wp"][1], 0)]),
        dict(rec, dg=rec["dg"][:2] + [rec["dg"][2] ^ (np.arange(W) == W - 1)]),
    ]
    for j, i in ((0, 3), (1, 2), (2, 0)):
        co = [[[list(v) for v in c] for c in p] for p in rec["co"]]
        co[1][0][j][i] ^= 1
        recs.append(dict(rec, co=co))
    print("altered records refused: %d of %d" % (sum(refused(r, body) for r in recs), len(recs)))
    bad = [list(r) for r in wires]
    bad[TRIPLES[0][-1][2]][1] ^= 1
    for mend in (False, True):
        n = sum(check(*prove(bad, ports, lin, bytes([i]), mend)[:2]) for i in range(20))
        print("a broken product, sum %s: accepted %d of 20" % ("mended" if mend else "left", n))

    # A body fixes the column at each position, even if columns collide. Here the hash of a column skips row 1, columns 0
    # and 1 differ only there, and each opening has a coefficient that only its own column meets.
    skip = np.arange(K1 * KAPPA) // KAPPA != 1
    full, full_circuit = h, Circuit.h
    h = lambda tag, b: full(tag, b * skip if tag == "column" else b)
    Circuit.h = lambda s, tag, f: full_circuit(s, tag, Form(f.idx, f.co * skip[:, None], f.cst) if tag == "column" else f)
    columns = [[0, 2 if p == 1 else 1] + [0] * (K1 - 2) for p in range(ELL)]
    levels = tree(columns)
    m = [np.concatenate([levels[-1][0], ebits([0] * PORTS)]), ebits([0] * K0), ebits([2] + [0] * (6 * S * K0 - 1))]
    co = [[[[0, v if c == 0 else 0] + [0] * (PER_SLOT - 2), [0] * (NTRP // S), [0] * KB] for c in range(S)] for v in (2, 1)]
    first = dict(nrec, dg=[h(t, b) for t, b in zip(("m1", "m2", "m3"), m)], pos=[0, 1], co=co)
    second = dict(first, pos=[1, 0])
    o = [opening(columns, levels, p) for p in (0, 1)]
    one, other = np.concatenate(m + o[0] + o[1]), np.concatenate(m + [place(1)] + o[0][1:] + [place(0)] + o[1][1:])
    accepted = lambda r, b: check(r, b) and Circuit(r, b, size).holds()
    print(
        "colliding columns: accepted at positions 0, 1:", accepted(first, one),
        "the same body refused at 1, 0:", refused(second, one),
        "accepted there with its positions exchanged:", accepted(second, other),
    )
