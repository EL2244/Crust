"""Sizes, ideal parts and public functions for public_verdicts_inputs.py.

Shares, noise, pads, remainders, masked sums and the fit test are at small sizes, in integers.
Evaluation, products by lock secrets, the proof of three of the claims of a dispute, signatures and paths of reports are ideal. Signers, coordinator and verifier call the same functions.
"""
import math

from _inputs_kit import *

q, Q, P = 8380417, 2**127 - 1, 769
DIM, NY, NW, NC, NB, EXTRA, NG, VEC, WT, PER, CELL = 6, 4, 48, 16, 4, 24, 8, 16, 2, 2, 4
K, BITS, SPAN, HIGH, LEAN, DIFFERS, L = 30, 8, 512, 60, 814, 16, 32
RY, DY, RT, DT, DE, ERR = 2**70, 2**47, 2**72, 2**49, 330, 20
CLASS = dict(y=(q, 64), yp=(q, 16), z=(256 * q, 2), v=(2**13 * P, 2), lock=(2**11, 2))      # modulus, half the range of the noise
KIND = (("y", "yp", "z"), ("v", "lock"))
DIGESTS = 3 * PER + CELL * PER      # x, u and heads of each attempt, then the one-hot strands


class Form(Exception):
    """Bytes of another length, or a value out of range."""


def ints(M, n, *label):
    b = flow(24 * n, "ints", label)
    return [int.from_bytes(b[24 * i:24 * i + 24], "little") % M for i in range(n)]


def signed(r, n, *label): return [x - r for x in ints(2 * r + 1, n, *label)]
def dot(a, b): return sum(x * y for x, y in zip(a, b, strict=True))
def cent(x, M): return (x + M // 2) % M - M // 2
def near(a, b): return (2 * a + b) // (2 * b)
def size(M): return ((M - 1).bit_length() + 7) // 8
def pack(xs, M): return b"".join(int(x % M).to_bytes(size(M), "little") for x in xs)
def count(c, T): return dict(y=NY, yp=NW, z=NY, v=1, lock=NC * T + EXTRA)[c]
def others(S, i): return [p for p in S if p != i]
def rd(x): return (2**15 * x + q) // (2 * q) % 2**14
def start(d): return -(-q * (2 * d - 1) // 2**15)
def binsize(d): return start(d + 1) - start(d)


class Cursor:
    def __init__(c, b):
        if not isinstance(b, bytes):
            raise Form
        c.b, c.at = b, 0

    def raw(c, n):
        c.at += n
        if c.at > len(c.b):
            raise Form
        return c.b[c.at - n:c.at]

    def ints(c, n, M):
        w = size(M)
        out = [int.from_bytes(c.raw(w), "little") for _ in range(n)]
        if any(x >= M for x in out):
            raise Form
        return out

    def labels(c, n): return [c.raw(L) for _ in range(n)]

    def end(c):
        if c.at != len(c.b):
            raise Form


def whole(b, n, M):
    c = Cursor(b)
    out = c.ints(n, M)
    c.end()
    return out


def weight(S, i, x=0):
    out = 1
    for p in others(S, i):
        out = out * (x - p) * pow(i - p, -1, Q) % Q
    return out


def at(points, x): return [sum(weight(list(points), i, x) * v[k] for i, v in points.items()) % Q for k in range(len(next(iter(points.values()))))]
def const(x): return ((x % Q,), ((0,) * DIM,))
def rows(ct, a, b): return (ct[0][a:b], ct[1][a:b])
def mix(*terms): return (tuple(sum(t * c[0][r] for t, c in terms) % Q for r in range(len(terms[0][1][0]))), tuple(tuple(sum(t * c[1][r][k] for t, c in terms) % Q for k in range(DIM)) for r in range(len(terms[0][1][0]))))
def times(B, ct): return (tuple(dot(b, ct[0]) % Q for b in B), tuple(tuple(dot(b, col) % Q for col in zip(*ct[1])) for b in B))
def join(a, b): return (a[0] + b[0], a[1] + b[1])
def share(ct, ok, S, i): return [(weight(S, i) * dot(r, ok) + (c if i == min(S) else 0)) % Q for c, r in zip(*ct)]
def cth(ct): return H("ciphertext", ct)
def top(leaves): return H("node", leaves)
def way(leaves, n): return leaves[:n] + leaves[n + 1:]
def climb(leaf, n, path): return top(path[:n] + [leaf] + path[n:])
def matrix(seed): return [ints(q, NY, "A", seed, r) for r in range(NW)]
def kid_of(group): return H("key", group)
def pk_of(group): return H(group["seed"], group["t1"])
def tid_of(task): return H("task", task)
def bid_of(sid, blocks): return H("batch", sid, [H("ciphertexts", b) for b in blocks])
def challenge(pick): return 1 + int.from_bytes(pick[:4], "little") % 1024
def hide(bid, j, i, op): return ints(2**14, NW, "hide-w", bid, j, i, op)
def zmask(bid, j, i, uk): return ints(256 * q, NY, "mask-z", bid, j, i, uk)
def symbols(uk): return [uk >> NB * n & 15 for n in range(NC)]
def string(sy): return sum(s << NB * n for n, s in enumerate(sy))
def coin_leaf(j, kind, k, cn): return H("ia-coin", j, kind, k, cn)
def coin_place(j, kind, k): return 8 * j + 4 * kind + k - 1
def needs(j, kind): return [j % PER] if kind == 0 else [3 * PER + CELL * (j % PER) + t for t in range(CELL)]      # places in the block of attempt j
def ct_v(block, j, c): return mix((1, block[2 * PER + j % PER]), (-c, block[PER + j % PER]))
def ct_b(hots, v): return mix(*[(int((t + v) % CELL < CELL // 2), h) for t, h in enumerate(hots)])
def ct_z(table, c): return mix((c, table["key"]))
def lock_hash(ctv, sw): return H("lock-ciphertexts", cth(ctv), [H("half", s[1]) for s in sw])
def halves(dg, i, sb): return [ints(Q, DIM, "ia-halves", dg, i, sb, r) for r in range(2 * DIM)]
def vectors(dg, i, sb): return [ints(Q, DIM, "ia-blinds", dg, i, sb, n) for n in range(2 * WT)]
def weights(dg, entries): return [signed(127, 3 * DIM, "ia-weights", dg, entries, k) for k in range(WT)]
def zero_sums(wt, table, ok): return [dot(w, [c + dot(r, ok) for z in table["zero"] for c, r in zip(*z)]) % Q for w in wt]
def bond(dg, i, rt, gh, sb): return H("ia-share-commitment", dg, i, rt, gh, sb)
def bits(cn, dn, name, n): return [[x & 1 for x in flow(n, "ia-bits", cn, dn, name, s)] for s in range(VEC)]
def pad(key, a, b, c, src, n): return ints(CLASS[c][0], n, "pad", key, min(a, b), max(a, b), c, src)
def pair_mask(key, a, b, dn, c): return ints(CLASS[c][0], VEC, "ia-mask", key, min(a, b), max(a, b), dn, c)
def window(c): return SPAN * Q // (2 ** (BITS + 1) * CLASS[c][0])
def drop(c, n): return 2 * n * Q // (2**K * CLASS[c][0]) + 2**40 * n


def offered(read, pairs): return 0 <= read < 16**NC and len(pairs) == 5 == len({c for c, _ in pairs}) and all(0 <= c < NC and 0 <= y < 16 for c, y in pairs)


def candidates(read, pairs):
    """The plain read, each one change and each two."""
    def put(*ns):
        sy = symbols(read)
        for n in ns:
            sy[pairs[n][0]] = pairs[n][1]
        return string(sy)
    return [put()] + [put(a) for a in range(5)] + [put(a, b) for a in range(5) for b in range(a + 1, 5)]


def shuffle(draws, fb, tid, j, i, c):
    if c == "v":
        return list(draws)
    order = sorted(range(len(draws)), key=lambda n: H("ia-shuffle", fb, tid, j, i, c, n))
    return [draws[n] * (1 - 2 * (s & 1)) for n, s in zip(order, flow(len(draws), "signs", fb, tid, j, i, c))]


def lined(lists, T):
    base = {i + 1: l for i, l in enumerate(lists[:T])}
    return all(at(base, i + 1) == l for i, l in enumerate(lists)) and all(abs(cent(x, Q)) < 2**48 for x in at(base, 0))


class World(Net):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.keys, w.cells, w.proofs, w.hidden, w.memo, w.approved = {}, {}, set(), w.rng.bytes(32), {}, set()

    def named(w, rule):
        """A rule on how all honest ends form a value."""
        w.met.add(rule)
        return rule not in w.drop

    def enc(w, name, phases, *label):
        c1 = tuple(tuple(ints(Q, DIM, "c1", name, label, r)) for r in range(len(phases)))
        return (tuple((p - dot(r, w.keys[name]["ok"])) % Q for p, r in zip(phases, c1)), c1)

    def deal(w, hosts, T, narrow=False, split=None):
        """A dealer. split names a pair that gets unequal keys."""
        N, name, seed, r = len(hosts), w.rng.bytes(L), w.rng.bytes(L), w.rng.bytes(L)
        s, s2 = signed(4, NY, r, "s"), signed(4, NW, r, "s2")
        w.keys[name] = k = dict(ok=ints(Q, DIM, r, "ok"), g=[signed(1, NG, r, "g", j) for j in range(2)], s=s)
        t = [(dot(a, s) + e) % q for a, e in zip(matrix(seed), s2)]
        table = dict(id=name, zero=[w.enc(name, signed(ERR, DIM, r, "e", j), "zero", j) for j in range(3)], key=w.enc(name, [near(Q * (x % q), q) for x in s], "key"))
        group = dict(handle=H(table), T=T, N=N, seed=seed, t1=[x >> 13 for x in t], th=H(table))
        poly = {0: k["ok"]} | {-d: ints(Q, DIM, r, "poly", d) for d in range(1, T)}
        pairs = lambda i, p: H(r, "pair", min(i, p), max(i, p), i if {i, p} == split else 0)
        card = dict(group=group, table=table, t0=[x & 8191 for x in t], hosts=list(hosts), option=True, layout=("a", b"statements"), records=b"records", re=400 if narrow else 2**30)
        return card, {i: dict(ok=at(poly, i), pairs={p: pairs(i, p) for p in range(1, N + 1) if p != i}, ck=H(r, "coin", i)) for i in range(1, N + 1)}

    def block(w, table, seed):
        name = table["id"]
        if (name, seed) not in w.memo:
            at_q, at_p, r = lambda xs: [near(Q * (x % q), q) for x in xs], lambda x: [near(Q * x, P)], (w.hidden, name, seed)
            cells = ints(CELL, PER, r, "cell")
            w.memo[name, seed] = ([w.enc(name, at_q(signed(2**17, NY, r, "y", k) + signed(2**11, NW, r, "yp", k)), seed, "x", k) for k in range(PER)]
                                  + [w.enc(name, at_p(x), seed, "uh", n) for n, x in enumerate(ints(P, 2 * PER, r, "uh"))]
                                  + [w.enc(name, at_p(int(t == cells[k])), seed, "hot", k, t) for k in range(PER) for t in range(CELL)])
        return w.memo[name, seed]

    def switch(w, table, j, ct):
        k = w.keys[table["id"]]
        return w.enc(table["id"], [g * (ct[0][0] + dot(ct[1][0], k["ok"])) for g in k["g"][j]], "switch", j, ct)

    def switched(w, table, ctv, ctb, v): return [w.switch(table, 0, mix((1, ctv), (1, const(-near(Q * v, P))))), w.switch(table, 1, ctb), w.switch(table, 1, const(near(Q, P)))]

    def lock(w, sw, bid, j, pick, v, T):
        B = lambda name, n, lines, *x: [signed(384, NG, name, bid, j, pick, n, r, x) for r in range(lines)]
        first = mix((1, times(B("lock", 0, NC * T, v), sw[0])), (1, times(B("lock", 1, NC * T), sw[1])))
        return join(first, mix((1, times(B("ia-lock", 0, EXTRA, v), sw[0])), (1, times(B("ia-lock", 1, EXTRA), mix((1, sw[2]), (-1, sw[1]))))))

    def accepts(w, table, block, j, c):
        """The true v of an attempt, and whether the test accepts it."""
        phase = lambda ct: near(P * ((ct[0][0] + dot(ct[1][0], w.keys[table["id"]]["ok"])) % Q), Q) % P
        v = phase(ct_v(block, j, c))
        return v, phase(ct_b([block[n] for n in needs(j, 1)], v)) == 0

    def commit(w, salt, cells):
        root = H("root", salt, cells)
        w.cells[root] = (salt, wire(cells))
        return root

    def prove(w, salts, roots, *coins):
        """The opening of the salted claim. Only a holder of the salts gets it."""
        if len(salts) != len(roots) or any(w.cells.get(r, (None,))[0] != s for s, r in zip(salts, roots)):
            raise Refused("base")
        return flow(L, w.hidden, "opening", roots, coins)

    def holds(w, token, roots, coins, claims):
        """The column test. It shows one bit."""
        return token == flow(L, w.hidden, "opening", roots, coins) and claims(w.cells[roots[0]][1], w.cells[roots[1]][1])

    def vouch(w, host, value): return flow(L, w.hidden, "path", host, value)      # a word on the path of this host
    def group_sign(w, group, ctx, msg): return flow(L, w.hidden, "group", pk_of(group), ctx, msg) if (pk_of(group), ctx, msg) in w.approved else None
    def word(w, kid, i, rec): return H("ia-report", kid if w.named("reports name kid") else None, i, rec)

    def dg(w, kid, t0, run): return H("ia-registration", kid, t0, run)
    def rec(w, dg, entries, lists): return H("ia-record", dg, entries if w.named("record reads keys") else [e[0] for e in entries], lists)
    def view(w, kid, rec, st, j): return H("ia-dispute", kid, rec, st["bid"], j, st["views"][3], st["lockhash"], st["ctz"], st["fb"])
    def dn(w, vw, root, kind): return H("ia-dispute-id", vw, root, kind)

    def listed(w, answers, sigs): return [a + (b"" if w.named("answers less signatures") else sigs.get(n, b"")) for n, a in enumerate(answers, 1)]

    def stated(w, dn, i, st, layout):
        """The string that is signed, with its context. A field whose rule is dropped is left out."""
        on = lambda rule, *f: [st[x] for x in f] if w.named("signs " + rule) else None
        task = {k: v for k, v in st["task"].items() if k != "root"}
        parts = [on("step", "step"), on("names", "kid", "th", "rec"), on("digests", "sid", "blocks"), on("fields of the view", "bid", "j", "fb", "lockhash", "ctz", "kind"),
                 st["task"]["root"] if w.named("signs fields of the view") else None, task if w.named("signs task") else None, on("joint root", "jr"), on("views", "views", "r1"), on("opener", "opener"),
                 on("pick", "pick"), on("value", "v"), on("candidates", "cands"), on("flag", "flag"), on("coins", "coins"), on("hashes", "hashes"),
                 (st["answers"] if w.named("one parse") else b"".join(st["answers"])) if w.named("signs answers") else None]
        if layout[0] == "b":      # joint root and opener change places
            parts[6], parts[8] = parts[8], parts[6]
        return H(layout[1], layout[0] if w.named("the context names the layout") else None, H("ia-statement", dn, i if w.named("signs number") else None, parts))
