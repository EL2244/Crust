"""Sections 5.1, 5.2 and 5.4 of moulin-unaided-engine.md: gadgets and the openings of the three programs,
on the places of a layout (layout.py). A program is a generator: it yields, for each round from 4 on, the
list of its fields of openings (Exprs), and receives their opened values."""
import numpy as np
from . import lin
from .lin import Expr, concat
from .field import P, q, HALF, mul, power, inverse_root
from .encoding import Abort
from .params import TH, WT, WT2, CUBE_E, VARSIGMA, CAP0, CAP1
from .signing import H44

N = 16384
INV2 = HALF


class Ctx:
    """The places of a layout as variables, and the public values opened in round 3."""

    def __init__(self, B, opened_values):
        """opened_values: the values of the opened slots, by pair and slot (from Decode)."""
        self.B = B
        self.nc, self.np = B.nc, len(B.pairs)
        self.inv = {}
        inv_all = np.zeros(0, dtype=np.int64)
        if len(opened_values):                      # C7 on each opened square, before any later message
            ok, inv_all = inverse_root(opened_values)
            if not ok:
                raise Abort("C7", "an opened square is zero or no square")
        at = 0
        for pi in range(self.np):
            o = B.opened[pi]
            k = int(o.sum())
            self.inv[pi] = np.zeros(N, dtype=np.int64)
            self.inv[pi][o] = inv_all[at:at + k]
            at += k
        self.table = np.full((self.nc, self.nc), -1, dtype=np.int64)
        for pi, (j, j2) in enumerate(B.pairs):
            self.table[j, j2] = self.table[j2, j] = pi
        self.log = []           # one entry: (Expr, values) of the opening of round 3
        self.sq_ptr = 0
        ol = []
        for pi in range(self.np):
            idx = np.flatnonzero(B.opened[pi])
            ol.append((self.nc + pi) * N + idx)
        ids = np.concatenate(ol) if ol else np.zeros(0, dtype=np.int64)
        self.log.append((Expr.var(ids), np.asarray(opened_values, dtype=np.int64)))

    # variables
    def ct(self, at):
        """at: array of (ciphertext, slot)."""
        at = np.asarray(at, dtype=np.int64).reshape(-1, 2)
        return Expr.var(at[:, 0] * N + at[:, 1])

    def pair(self, left, right):
        """Products of the slots left[k] and right[k] (same slot), as variables."""
        left = np.asarray(left, dtype=np.int64).reshape(-1, 2)
        right = np.asarray(right, dtype=np.int64).reshape(-1, 2)
        assert (left[:, 1] == right[:, 1]).all()
        pis = self.table[left[:, 0], right[:, 0]]
        assert (pis >= 0).all(), "no pair"
        return Expr.var((self.nc + pis) * N + left[:, 1])

    def inv_root(self, at):
        """1 / sqrt(a^2) for the sources at these places."""
        at = np.asarray(at, dtype=np.int64).reshape(-1, 2)
        out = np.zeros(len(at), dtype=np.int64)
        for j in np.unique(at[:, 0]):
            w = at[:, 0] == j
            pi = self.table[j, j]
            assert self.B.opened[pi][at[w, 1]].all()
            out[w] = self.inv[pi][at[w, 1]]
        return out

    def signs(self, at):
        return self.ct(at).scale(self.inv_root(at))

    def bits(self, at):
        return bit_of(self.signs(at))

    def square_masks(self, n):
        run = self.B.run_at[self.sq_key]
        assert n <= len(run) - self.sq_ptr, "the run of square masks is too short"
        at = run[self.sq_ptr:self.sq_ptr + n]
        assert len(at) == n, "the run of square masks is too short"
        self.sq_ptr += n
        return at


def bit_of(sign):
    return (sign + 1).scale(INV2)


# ---- gadgets

class Squares:
    """Square(x) for a vector x with square masks r: opens t = x - r; result t^2 + 2 t r + r^2."""

    def __init__(self, cx, x):
        self.cx, self.x = cx, x
        self.at = cx.square_masks(x.n)
        self.r = cx.ct(self.at)
        self.open = x - self.r

    def result(self, t):
        r2 = self.cx.pair(self.at, self.at)
        return self.r.scale(2 * t % P) + r2 + mul(t, t)


class Ands:
    """And(x, x') for bits, by Square(x + x'): ((x + x')^2 - x - x') / 2."""

    def __init__(self, cx, x, x2):
        self.x, self.x2 = x, x2
        self.sq = Squares(cx, x + x2)
        self.open = self.sq.open

    def result(self, t):
        return (self.sq.result(t) - self.x - self.x2).scale(INV2)


def products(cx, left_at, right_at, x, x2):
    """Product(x, x') on twins (l, r): opens t = x - l and t' = x' - r, interleaved."""
    l, r = cx.ct(left_at), cx.ct(right_at)
    tl, tr = x - l, x2 - r
    n = x.n
    inter = np.empty(2 * n, dtype=np.int64)
    inter[0::2] = np.arange(n)
    inter[1::2] = n + np.arange(n)
    opened = concat([tl, tr]).take(inter)
    lr = cx.pair(left_at, right_at)

    def result(vals):
        t, t2 = vals[0::2], vals[1::2]
        return r.scale(t) + l.scale(t2) + lr + mul(t, t2)
    return opened, result


class Less:
    """[x < k] for numbers held as 2g bits (Exprs of length m, one per bit, low bit first), with the
    products of adjacent bits, against public k (length m). Five rounds of merges (section 5.2)."""

    def __init__(self, cx, bits, prods, k):
        self.cx, self.m = cx, bits[0].n
        g = len(prods)
        k = [int(v) for v in np.asarray(k).ravel()]
        one = Expr.public(np.ones(self.m, dtype=np.int64))
        segs = []
        for d in reversed(range(g)):
            b0, b1, p = bits[2 * d], bits[2 * d + 1], prods[d]
            ind = [one - b0 - b1 + p, b0 - p, b1 - p, p]
            c = np.array([(kk >> (2 * d)) & 3 for kk in k])
            lt = Expr.public(np.zeros(self.m, dtype=np.int64))
            for v in range(3):
                lt = lt + ind[v].scale((c > v).astype(np.int64))
            eq = ssel(ind, c)
            segs.append((lt, eq))
        self.segs = segs

    def step(self):
        """The Ands of the next round, or None when one segment is left."""
        if len(self.segs) == 1:
            return None
        self.pending = []
        for k in range(len(self.segs) // 2):
            (lt, eq), (lt2, eq2) = self.segs[2 * k], self.segs[2 * k + 1]
            last = 2 * k + 1 == len(self.segs) - 1
            self.pending.append((Ands(self.cx, eq, lt2), None if last else Ands(self.cx, eq, eq2)))
        return [a for pair in self.pending for a in pair if a is not None]

    def take(self, results):
        """results: the And results in the order of step()."""
        it = iter(results)
        new = []
        for k, (a1, a2) in enumerate(self.pending):
            lt = self.segs[2 * k][0] + next(it)
            eq = next(it) if a2 is not None else None
            new.append((lt, eq))
        if len(self.segs) % 2:
            new.append(self.segs[-1])
        self.segs = new

    @property
    def result(self):
        return self.segs[0][0]


def ssel(ind, c):
    out = Expr.public(np.zeros(len(c), dtype=np.int64))
    for v in range(4):
        out = out + ind[v].scale((c == v).astype(np.int64))
    return out


def number(bits, width=None):
    """The number with these bit Exprs (a list, low bit first)."""
    out = bits[0]
    for j, b in enumerate(bits[1:], 1):
        out = out + b.scale(pow(2, j, P))
    return out


class AndBatch:
    """Many Ands opened in one field: opens the concatenation, gives results back in order."""

    def __init__(self, ands):
        self.ands = ands
        self.open = concat([a.open for a in ands]) if ands else Expr.public(np.zeros(0, dtype=np.int64))

    def results(self, t):
        out, at = [], 0
        for a in self.ands:
            out.append(a.result(t[at:at + a.open.n]))
            at += a.open.n
        return out


def less_round_ands(cx, lesses):
    """One round of several comparisons (comparison by comparison). Returns (ands, per-less counts)."""
    ands, counts = [], []
    for L in lesses:
        st = L.step()
        st = st or []
        ands += st
        counts.append(len(st))
    return ands, counts


def less_round_take(lesses, counts, results):
    at = 0
    for L, c in zip(lesses, counts):
        if c:
            L.take(results[at:at + c])
        at += c


# ---- rows

class RowVars:
    """A row of the layout: its keys (first key first), masks, and the products of keys and masks."""

    def __init__(self, cx, row):
        self.cx, self.row = cx, row
        self.first = cx.ct(row.keys[0])                    # 3 coordinates
        self.masks = cx.ct(row.masks)
        self.later = [cx.ct(k) for k in row.keys[1:]]

    def set_diffs(self, d):
        """d: (later places, 3) opened values."""
        self.d = np.asarray(d, dtype=np.int64).reshape(-1, 3)

    def key_mask(self, idx):
        """Delta_c m for the masks idx, as a list of 3 Exprs (one per coordinate)."""
        cx, row = self.cx, self.row
        wd = row.wd
        idx = np.asarray(idx, dtype=np.int64)
        out = []
        m_at = np.array([row.masks[i] for i in idx])
        place = idx // wd
        for c in range(3):
            k_at = np.array([row.keys[p][c] for p in place])
            e = cx.pair(k_at, m_at)
            dc = np.array([0 if p == 0 else int(self.d[p - 1, c]) for p in place], dtype=np.int64)
            if dc.any():
                e = e + cx.ct(m_at).scale(dc)
            out.append(e)
        return out

    def key_carried(self, idx, ties):
        """Delta_c x for carried values x = m + t."""
        km = self.key_mask(idx)
        return [km[c] + self.first.take(np.full(len(idx), c)).scale(ties) for c in range(3)]


# ---- key generation (moulin-unaided.md 6.2; Table 6, G)

def f_product(D, x_idx):
    """Coordinates of Delta x for an element x of F held by three carried values: D is key_carried's list
    (3 Exprs over the masks), x_idx the positions of x_0, x_1, x_2 in it. Y^3 = 7."""
    t = {(a, b): D[a].take(x_idx[b]) for a in range(3) for b in range(3)}
    c0 = t[0, 0] + (t[1, 2] + t[2, 1]).scale(7)
    c1 = t[0, 1] + t[1, 0] + t[2, 2].scale(7)
    c2 = t[0, 2] + t[1, 1] + t[2, 0]
    return c0, c1, c2


def interleave3(c0, c1, c2):
    n = c0.n
    idx = np.empty(3 * n, dtype=np.int64)
    idx[0::3], idx[1::3], idx[2::3] = np.arange(n), n + np.arange(n), 2 * n + np.arange(n)
    return concat([c0, c1, c2]).take(idx)


def first_key_diffs(cx, rows):
    """Entry 3: for each later key, by stack, place and coordinate, Delta - Delta'."""
    items = []
    for rv in rows:
        for q, p in enumerate(rv.row.places[1:]):
            items.append((p, rv, q))
    items.sort(key=lambda x: x[0])
    if not items:
        return items, Expr.public(np.zeros(0, dtype=np.int64))
    first = np.array([rv.row.keys[0] for _, rv, q in items]).reshape(-1, 2)
    later = np.array([rv.row.keys[q + 1] for _, rv, q in items]).reshape(-1, 2)
    return items, cx.ct(first) - cx.ct(later)


def set_key_diffs(items, vals):
    by = {}
    for k, (p, rv, q) in enumerate(items):
        by.setdefault(id(rv), (rv, {}))[1][q] = vals[3 * k:3 * k + 3]
    for rv, d in by.values():
        rv.set_diffs(np.array([d[q] for q in sorted(d)]))


WIDE = dict(g=(4, 20), caps=(205_062, 2_441_406_250))        # the lopsided key's first parameter set


def keygen(cx, cv, wide=None):
    """cv: the vectors of toss 4, one for each value of C9. Yields the fields of each round 4 to 17; returns the outputs."""
    B = cx.B
    cx.sq_key = "squares"
    src = B.run_at["sources"][12544 if wide else 0:]
    rows = [RowVars(cx, r) for r in B.row_list]
    byname = {rv.row.name: rv for rv in rows}
    conv = [byname["conv", g] for g in range(7)]
    sdr = [byname["sd", g] for g in range(4)]
    bitsrow, prod = byname["bits",], byname["prod",]
    trows = [byname["t", g] for g in range(512)]
    R, bl = cx.ct(B.plain_at["R"]), cx.ct(B.plain_at["bl"])
    c9 = concat([bl.take([i]) + lin.dot(R, cv[i]) for i in range(len(cv))])
    kappa_bits = [cx.bits(src[20 * np.arange(1536) + j]) for j in range(20)]
    cand_bits = [[cx.bits(src[30720 + 44 * i + j:30721 + 44 * i + j]) for j in range(44)] for i in range(6)]
    st = {}

    def on_s(s):
        """Entries 6 to 8."""
        e6 = concat([s[:1280] - conv[g].masks[:1280] for g in range(7)])
        sh = lin.ntt_blocks(s)                                                # slot k of polynomial b at 256 b + k
        s2k = lin.ntt_blocks(s[1280:] + number(kappa_bits).scale(q))
        k, half = np.arange(512)[:, None] // 2, np.arange(512)[:, None] % 2
        idx = np.concatenate([256 * np.arange(5) + k, 2816 + 256 * (3 * half + np.arange(3)) + k], axis=1)
        e7 = concat([sh, s2k]).take(idx) - concat([tr.masks for tr in trows])
        gl, gr = (np.array([B.twin_at["gamma", t][z] for t in range(1408)]) for z in (0, 1))
        bb, kk = np.arange(1408) // 128, np.arange(1408) % 128
        e8, res = products(cx, gl, gr, sh.take(256 * bb + kk), sh.take(256 * bb + 255 - kk))

        def took(v):
            st["t6"], st["t7"], st["s"] = v[:8960], v[8960:13056], s
            u = res(v[13056:])
            w = [1, 16] if not wide else [wide["g"][0] ** 2, wide["g"][1] ** 2]
            U = lin.ssum([u[128 * b:128 * b + 128].scale(w[b >= 5]) for b in range(11)])
            st["held"] = lin.intt_blocks(concat([U, U[::-1]]))[:128]          # Gamma', or Gamma for the lopsided key
            st["gamma"] = st["held"].scale(pow(w[0], -1, P))
        return concat([e6, e7, e8]), took

    def on_gamma():
        """Entries 15 and 16."""
        e15 = concat([st["s"], st["held"], Expr.public(np.zeros(2))]) - prod.masks
        sq16 = Squares(cx, st["gamma"][1:])

        def took(v):
            st["t15"], st["gsq"] = v[:2946], lin.dot(sq16.result(v[2946:]), np.ones(127, dtype=np.int64))
        return concat([e15, sq16.open]), took

    def cube():
        """Entry 5, C7 on the cubes, and the trits."""
        def took(y):
            if (power(y, (P - 1) // 3) != 1).any():
                raise Abort("C7", "an opened cube is zero or no cube")
            ye = power(y, (P - 1) - CUBE_E)
            trit = (a.scale(ye) - a2.scale(mul(ye, ye))).scale(pow((VARSIGMA - VARSIGMA**2) % P, -1, P))
            st["s"] = trit[:2816] + trit[2816:].scale(3)
        return a.scale(st["t4"]) + cx.pair(tl, ta), took
    nothing = (Expr.public(np.zeros(0)), lambda v: None)
    # round 4
    items, e3 = first_key_diffs(cx, rows)
    if wide:
        sg = cx.signs(B.run_at["sources"][:12544])
        s1 = lin.ssum([sg[1280 * z:1280 * z + 1280].scale(w) for z, w in enumerate((1, 2, 4, 8, 15))])
        s2 = lin.ssum([sg[6400 + 1536 * z:6400 + 1536 * z + 1536].scale(w) for z, w in enumerate((1, 1, 2, 2))])
        mid = on_s(concat([s1, s2]).scale(INV2))
        later = {5: on_gamma}
    else:
        tl, ta = (np.array([B.twin_at["trit", t][z] for t in range(5632)]) for z in (0, 1))
        a, a2 = cx.ct(ta), cx.pair(ta, ta)
        mid = (a2 - cx.ct(tl), lambda v: st.update(t4=v))
        later = {5: cube, 6: lambda: on_s(st["s"]), 7: on_gamma}
    and14 = [[Ands(cx, cand_bits[i][2 * d + 1], cand_bits[i][2 * d]) for d in range(22)] for i in range(6)]
    e14 = concat([x.open for row in and14 for x in row])                    # candidate by candidate, lowest pair first
    v = (yield [c9, concat([e3, mid[0], e14])])[1]
    set_key_diffs(items, v[:e3.n])
    mid[1](v[e3.n:-132])
    t14 = v[-132:]
    prods = [[x.result(t14[22 * i + d:22 * i + d + 1]) for d, x in enumerate(row)] for i, row in enumerate(and14)]
    lesses = [Less(cx, cand_bits[i], prods[i], [P]) for i in range(6)]
    for rno in range(5, 10):
        head, took = later[rno]() if rno in later else nothing
        ands, counts = less_round_ands(cx, lesses)
        ab = AndBatch(ands)
        v = (yield [concat([head, ab.open])])[0]
        took(v[:head.n])
        less_round_take(lesses, counts, ab.results(v[head.n:]))
    gamma, gsq, ties6, ties7, ties15 = st["gamma"], st["gsq"], st["t6"], st["t7"], st["t15"]
    # round 10: the six bits [r < P]
    v = yield [concat([L.result for L in lesses])]
    below = v[0]
    if (below > 1).any():
        raise Abort("C7", "an opened bit is not 0 or 1")
    good = np.flatnonzero(below == 1)
    if len(good) < 2:
        raise Abort("C7", "fewer than two candidates")
    c01 = good[:2]
    # round 11: x~ of the two tests
    xs = [gamma.take([0]), gsq]
    rnum = [number([cand_bits[c][j] for j in range(44)]) for c in c01]
    v = yield [concat([xs[m] + rnum[m] for m in range(2)])]
    xt = v[0]
    caps = wide["caps"] if wide else [CAP0, CAP1]
    cmp = []
    for m, c in enumerate(c01):
        for kval in ((int(xt[m]) + 1), (int(xt[m]) - caps[m]) % P):
            cmp.append(Less(cx, [cand_bits[c][j] for j in range(44)], prods[c], [kval]))
    for _ in range(5):
        ands, counts = less_round_ands(cx, cmp)
        ab = AndBatch(ands)
        v = yield [ab.open]
        less_round_take(cmp, counts, ab.results(v[0]))
    tb = [cmp[2 * m].result - cmp[2 * m + 1].result + int(int(xt[m]) < caps[m]) for m in range(2)]
    # round 17: K - R, then the test bits
    chi = prod.first
    carried = prod.key_carried(np.arange(2946), ties15)
    x_idx = [3 * np.arange(982) + b for b in range(3)]
    cs = f_product(carried, x_idx)
    chishat = interleave3(*cs)
    shat = concat([st["s"], st["held"], Expr.public(np.zeros(2))])          # the formula itself, not mask plus tie
    K = concat([shat, chi, chishat])
    e28 = concat(tb) - bitsrow.masks
    v = yield [concat([K - R, e28])]
    KR, ties28 = v[0][:5895], v[0][5895:]
    return dict(KR=KR, rows=rows, conv=conv, sd=sdr, bits=bitsrow, trows=trows, prod=prod, ties=dict(conv=ties6, t=ties7, prod=ties15, bits=ties28),
                R=R, bl=bl)


# ---- a batch (moulin-unaided.md 7.1; Table 6, B)

def ext_weights(j):
    """Ext_j(phi) = sum_b w_b phi_b for the polynomial of degree at most 2 through (1, phi_0), (2, phi_1), (3, phi_2)."""
    return [((j - 2) * (j - 3) // 2) % P, (-(j - 1) * (j - 3)) % P, ((j - 1) * (j - 2) // 2) % P]


def h_block(e):
    """x' = (H_44 (x) H_256) en on one block of 11,264 values; coordinate 256 a + i."""
    def f(x):
        x = np.asarray(x) % P
        b = x.reshape(x.shape[:-1] + (44, 256))
        y = np.zeros_like(b)
        for a in range(44):
            y[..., a, :] = (b * H44[a][:, None]).sum(axis=-2) % P
        return fwht(y).reshape(x.shape)

    def ft(g):
        g = np.asarray(g) % P
        b = g.reshape(g.shape[:-1] + (44, 256))
        b = fwht(b)
        y = np.zeros_like(b)
        for a in range(44):
            y[..., a, :] = (b * H44[:, a][:, None]).sum(axis=-2) % P
        return y.reshape(g.shape)
    return e.linear(f, ft, e.n)


def fwht(x):
    """Sylvester's H_256 on the last axis, modulo P."""
    x = np.asarray(x) % P
    lead = x.shape[:-1]
    h = 1
    while h < 256:
        x = x.reshape(lead + (256 // (2 * h), 2, h))
        x = np.stack([(x[..., 0, :] + x[..., 1, :]) % P, (x[..., 0, :] - x[..., 1, :]) % P], axis=-2)
        h *= 2
    return x.reshape(lead + (256,))


MOEBIUS = np.array([[(-1) ** bin(x & ~j).count("1") if x & j == j else 0 for x in range(128)] for j in range(120)], dtype=np.int64)


def onehot_rounds():
    """The Ands of OneHot: two lists of (x, y) sets."""
    sub = lambda m: [v for v in range(1, 128) if v & m == v]
    r1 = [(x, y) for x in sub(96) for y in sub(24)] + [(x, 1) for x in sub(6)]
    r2 = [(x, y) for x in sub(120) for y in sub(7)]
    return r1, r2


class Powers:
    """The powers 1 to 7 of a value, by Square in three rounds (section 2 of moulin-unaided-three-rounds.md)."""

    def __init__(self, cx, x):
        self.cx, self.p, self.round = cx, {1: x}, 0

    def step(self):
        p = self.p
        args = [lambda: [p[1]], lambda: [p[2], p[2] + p[1]], lambda: [p[3], p[3] + p[2], p[4], p[4] + p[3]]][self.round]()
        self.sq = Squares(self.cx, concat(args))
        return self.sq.open

    def take(self, t):
        p, r = self.p, self.sq.result(t)
        odd = lambda k, s: (s - p[2 * k + 2] - p[2 * k]).scale(INV2)
        if self.round == 0:
            p[2] = r
        elif self.round == 1:
            p[4] = r[0:1]
            p[3] = odd(1, r[1:2])
        else:
            p[6], p[8] = r[0:1], r[2:3]
            p[5], p[7] = odd(2, r[1:2]), odd(3, r[3:4])
        self.round += 1


def batch(cx, n_a, ps, signers=0):
    """Yields the fields of rounds 4 to 11 of a batch of n_a attempts under parameter set ps.
    signers = |S| > 0 gives the program of moulin-unaided-three-rounds.md."""
    B = cx.B
    nb = n_a // 4
    cx.sq_ptrs = {}
    rows = [RowVars(cx, r) for r in B.row_list]
    byname = {rv.row.name: rv for rv in rows}
    keyrows = [byname["key", j] for j in range(982)]
    prod = byname["prod",]
    test = [byname["test", i] for i in range(n_a)]
    n_l = 2 * signers + 2
    cell = digits = cover = phi = lock = None
    if signers:
        phi = cx.ct(B.plain_at["phi"])
        lock = [[[byname["lock", i, l, j] for j in range(1, n_l + 1)] for l in (1, 2)] for i in range(n_a)]
    else:
        cell = [byname["cell", i] for i in range(n_a)]
        digits = [[byname["digit", i, d] for d in range(256)] for i in range(n_a)]
        cover = [[byname["cover", i, j] for j in range(429)] for i in range(n_a)]
    m = concat([kr.masks.take(np.arange(3)) for kr in keyrows])          # 2946 bare masks
    m1 = prod.first
    m2 = cx.ct(B.plain_at["m2"])

    def sqm(a):
        cx.sq_key = ("squares", a)
        cx.sq_ptr = cx.sq_ptrs.get(a, 0)

    def sqdone(a):
        cx.sq_ptrs[a] = cx.sq_ptr
    # sources
    blk = [B.run_at["block", b] for b in range(nb)]
    att = [B.run_at["sources", a] for a in range(n_a)]
    sgn = [[cx.signs(blk[b][q * 11264:(q + 1) * 11264]) for q in range(14)] for b in range(nb)]
    bts = [[cx.bits(blk[b][q * 11264:(q + 1) * 11264]) for q in range(14, 21)] for b in range(nb)]
    U = [[[cx.bits(att[a][46 * i + j:46 * i + j + 1]) for j in range(46)] for i in range(12)] for a in range(n_a)]
    Vn = [[number([cx.bits(att[a][552 + 31 * i + j:552 + 31 * i + j + 1]) for j in range(31)]) for i in range(4)] for a in range(n_a)]
    C = [[[cx.bits(att[a][676 + 44 * c + j:676 + 44 * c + j + 1]) for j in range(44)] for c in range(2)] for a in range(n_a)]
    # ---- round 4
    items, e3 = first_key_diffs(cx, rows)
    e9 = concat([m1 - kr.masks.take(3 + np.arange(3)) for kr in keyrows])
    e10 = m - prod.masks
    sm = lin.ntt_blocks(m.take(np.arange(2816)))                             # slots of s_b(m): 256 b + k
    copy_items = sorted({(v[0], v[1], mnum % 256, mnum // 256) for (i, mnum), v in B.copy_of.items()}, key=lambda t: (t[0], t[1]))
    # each copy slot serves one (b, k); check it
    seen = {}
    for j, s, k, b in copy_items:
        assert seen.setdefault((j, s), (b, k)) == (b, k)
    copy_at = np.array([(j, s) for j, s, k, b in copy_items])
    copy_bk = np.array([(b, k) for j, s, k, b in copy_items])
    copyv = cx.ct(copy_at)
    e11 = sm.take(256 * copy_bk[:, 0] + 255 - copy_bk[:, 1]) - copyv
    e12s, pres = [], []
    for b in range(nb):
        tw = [B.twin_at["block", 11264 * b + j] for j in range(11264)]
        la, ra = np.array([x for x, _ in tw]), np.array([y for _, y in tw])
        x = lin.ssum([sgn[b][qq].scale(int(WT2[qq]) % P) for qq in range(14)]).scale(INV2)
        nbits = lin.ssum(bts[b])
        o, res = products(cx, la, ra, x, nbits)
        e12s.append(o)
        pres.append(res)
    e12 = concat(e12s)
    gm = m.take(2816 + np.arange(128))
    if signers:
        second = [concat([lin.dot(phi[3 * a:3 * a + 3], ext_weights(j)), lin.dot(test[a].first, ext_weights(j))]) - lock[a][l][j - 1].masks[:2]
                  for a in range(n_a) for l in range(2) for j in range(1, n_l + 1)]
    else:
        second = [concat([lin.ssum([cover[a][b].masks.scale(ext_weights(j)[b]) for b in range(3)]) for j in range(4, 430)])
                  - concat([cover[a][j - 1].masks for j in range(4, 430)]) for a in range(n_a)]
    e13 = concat([gm - test[a].masks.take(3072 + np.arange(128)) for a in range(n_a)] + second)
    and14 = []
    for a in range(n_a):
        sqm(a)
        row = [[Ands(cx, U[a][i][2 * d + 1], U[a][i][2 * d]) for d in range(23)] for i in range(12)]
        row += [[Ands(cx, C[a][c][2 * d + 1], C[a][c][2 * d]) for d in range(22)] for c in range(2)]
        and14.append(row)
        sqdone(a)
    e14 = concat([x.open for row in and14 for grp in row for x in grp])
    pows = [[[Powers(cx, number(C[a][c][low:44])) for low in (37, 40)] for c in range(2)] for a in range(n_a)] if signers else None

    def powers_round():
        out = []
        for a in range(n_a):
            sqm(a)
            out += [pw.step() for cand in pows[a] for pw in cand]
            sqdone(a)
        return concat(out)

    def take_powers(t):
        each = [pw for at_ in pows for cand in at_ for pw in cand]
        for pw, part in zip(each, np.split(t, len(each))):
            pw.take(part)
    e22 = powers_round() if signers else concat([])
    v = yield [concat([e3, e9, e10, e11, e12, e13, e14, e22])]
    v = v[0]
    at = 0
    def cut(n):
        nonlocal at
        at += n
        return v[at - n:at]
    set_key_diffs(items, cut(e3.n))
    ties9, ties10, ties11, t12, ties13 = cut(e9.n), cut(e10.n), cut(e11.n), cut(e12.n), cut(e13.n)
    t14 = cut(e14.n)
    if signers:
        take_powers(cut(e22.n))
    prods, k = [], 0
    for a in range(n_a):
        pa = []
        for grp in and14[a]:
            pa.append([x.result(t14[k + d:k + d + 1]) for d, x in enumerate(grp)])
            k += len(grp)
        prods.append(pa)
    # ---- round 5
    carried = prod.key_carried(np.arange(2946), ties10)
    cs = f_product(carried, [3 * np.arange(982) + b for b in range(3)])
    mm = interleave3(*cs) - m2
    e17 = mm - concat([kr.masks.take(6 + np.arange(3)) for kr in keyrows])
    e18s, bys = [], []
    for b in range(nb):
        en = lin.ssum([sgn[b][qq].scale(int(WT[qq]) % P) for qq in range(14)]).scale(INV2) + pres[b](t12[22528 * b:22528 * (b + 1)])
        xp = h_block(en)
        tw = [B.twin_at["bysign", 11264 * b + j] for j in range(11264)]
        la, ra = np.array([x for x, _ in tw]), np.array([y for _, y in tw])
        e18s.append(xp - cx.ct(ra))
        bys.append((la, ra))
    e18 = concat(e18s)
    lesses = []
    for a in range(n_a):
        ls = [Less(cx, U[a][i], prods[a][i], [TH[i]]) for i in range(12)] + [Less(cx, U[a][11], prods[a][11], [TH[12]])]
        ls += [Less(cx, C[a][c], prods[a][12 + c], [P]) for c in range(2)]
        lesses.append(ls)
    r1, r2 = onehot_rounds()
    mono = []
    for a in range(n_a):
        ma = []
        for c in range(2):
            bits7 = C[a][c][37:44]
            mo = {1 << k: bits7[k] for k in range(7)}
            mo[6], mo[24], mo[96] = prods[a][12 + c][19], prods[a][12 + c][20], prods[a][12 + c][21]
            ma.append(mo)
        mono.append(ma)
    def less_round():
        ands, cnts = [], []
        for a in range(n_a):
            sqm(a)
            aa, cc = less_round_ands(cx, lesses[a])
            ands.append(aa)
            cnts.append(cc)
            sqdone(a)
        return ands, cnts
    def onehot_round(rr):
        ands = []
        for a in range(n_a):
            sqm(a)
            ands.append([[Ands(cx, mono[a][c][x], mono[a][c][y]) for x, y in rr] for c in range(2)])
            sqdone(a)
        return ands
    def take_less(ands, cnts, t):
        k = 0
        for a in range(n_a):
            n = sum(x.open.n for x in ands[a])
            less_round_take(lesses[a], cnts[a], AndBatch(ands[a]).results(t[k:k + n]))
            k += n
    def take_onehot(ands, rr, t):
        k = 0
        for a in range(n_a):
            for c in range(2):
                for (x, y), A in zip(rr, ands[a][c]):
                    mono[a][c][x | y] = A.result(t[k:k + 1])
                    k += 1
    la21, lc21 = less_round()
    oh1 = None if signers else onehot_round(r1)
    e21 = concat([x.open for aa in la21 for x in aa]) if any(la21) else Expr.public(np.zeros(0, dtype=np.int64))
    e22 = powers_round() if signers else concat([A.open for a in range(n_a) for c in range(2) for A in oh1[a][c]])
    v = yield [concat([e17, e18, e21, e22])]
    v = v[0]
    at = 0
    ties17, t18, t21, t22 = cut(e17.n), cut(e18.n), cut(e21.n), cut(e22.n)
    take_less(la21, lc21, t21)
    take_powers(t22) if signers else take_onehot(oh1, r1, t22)
    # ---- round 6
    xs = []
    for b in range(nb):
        la, ra = bys[b]
        root_inv = cx.inv_root(la)
        xb = (cx.ct(la).scale(t18[11264 * b:11264 * (b + 1)]) + cx.pair(la, ra)).scale(root_inv)
        xs.append(xb)
    xnon = [xs[a // 4].take(2816 * (a % 4) + np.arange(2816)) for a in range(n_a)]
    nx = [lin.ntt_blocks(x) for x in xnon]
    e19 = concat([nx[a] - test[a].masks.take(np.arange(2816)) for a in range(n_a)])
    la21, lc21 = less_round()
    oh2 = None if signers else onehot_round(r2)
    e21 = concat([x.open for aa in la21 for x in aa])
    e22 = powers_round() if signers else concat([A.open for a in range(n_a) for c in range(2) for A in oh2[a][c]])
    v = yield [concat([e19, e21, e22])]
    v = v[0]
    at = 0
    ties19, t21, t22 = cut(e19.n), cut(e21.n), cut(e22.n)
    take_less(la21, lc21, t21)
    take_powers(t22) if signers else take_onehot(oh2, r2, t22)
    # ---- round 7: slots of u_m
    g = np.array([ps.g[0]] * 5 + [ps.g[1]] * 6, dtype=np.int64)
    copy_index = {(int(j), int(s_)): n for n, (j, s_) in enumerate(copy_at)}
    e20s, gk = [], np.repeat(g, 256)
    for a in range(n_a):
        l_at = np.array(test[a].row.masks[:2816])
        r_at = np.array([B.copy_of[a, mnum] for mnum in range(2816)])
        tx, tc = ties19[2816 * a:2816 * (a + 1)], ties11[[copy_index[int(j), int(s_)] for j, s_ in r_at]]
        pr = (cx.ct(r_at).scale(tx) + cx.ct(l_at).scale(tc) + cx.pair(l_at, r_at) + mul(tx, tc)).scale(gk)
        us = lin.ssum([pr.take(256 * b + np.arange(256)) for b in range(11)])
        e20s.append(us - test[a].masks.take(2816 + np.arange(256)))
    e20 = concat(e20s)
    la21, lc21 = less_round()
    e21 = concat([x.open for aa in la21 for x in aa])
    v = yield [concat([e20, e21])]
    v = v[0]
    at = 0
    ties20, t21 = cut(e20.n), cut(e21.n)
    take_less(la21, lc21, t21)
    for _ in range(2):
        la21, lc21 = less_round()
        e21 = concat([x.open for aa in la21 for x in aa])
        v = yield [e21]
        take_less(la21, lc21, v[0])
    # ---- round 10: the bits [r < P]
    v = yield [concat([lesses[a][13 + c].result for a in range(n_a) for c in range(2)])]
    below = v[0].reshape(n_a, 2)
    if (below > 1).any():
        raise Abort("C7", "an opened bit is not 0 or 1")
    live = [a for a in range(n_a) if below[a].any()]
    chosen = {a: int(np.argmax(below[a])) for a in live}
    # ---- round 11: E + r, then the cell bits
    w_lt = [pow(2, 31 + i, P) for i in range(11)] + [pow(2, 42, P)] * 2
    e25a, e25b = [], []
    for a in live:
        E = lin.ssum([lesses[a][i].result.scale(w_lt[i]) for i in range(13)] + Vn[a])
        r = number(C[a][chosen[a]])
        e25a.append(E + r - test[a].masks.take([3200]))
    for a in live if signers else ():
        for l in range(2):
            pw = concat([pows[a][chosen[a]][l].p[k] for k in range(1, 8)])
            e25b += [pw - row.masks[2:] for row in lock[a][l]]
    for a in () if signers else live:
        mo = mono[a][chosen[a]]
        monos = concat([Expr.public(np.ones(1, dtype=np.int64))] + [mo[x] for x in range(1, 128)])
        e25b.append(lin.dense_blocks(monos, MOEBIUS) - cell[a].masks)
    f25 = concat(e25a + e25b) if live else Expr.public(np.zeros(0, dtype=np.int64))
    v = yield [f25]
    v = v[0]
    ties25a = {a: v[k] for k, a in enumerate(live)}
    each = 14 * n_l if signers else 120
    ties25b = {a: v[len(live) + each * k:len(live) + each * (k + 1)] for k, a in enumerate(live)}
    return dict(rows=rows, keyrows=keyrows, prod=prod, test=test, cell=cell, digits=sum(digits or [], []), cover=sum(cover or [], []), m=m, m1=m1, m2=m2, phi=phi, lock=lock,
                live=live, ties=dict(k9=ties9, k10=ties10, k17=ties17, t13=ties13, t19=ties19, t20=ties20, e=ties25a, cell=ties25b))


# ---- resharing (moulin-unaided.md 9; Table 6, R)

def reshare_masks(cx_ct, B):
    """M = (m, m', m''): the bare masks of the key rows, the first key of the product row, the plain values."""
    by = {r.name: r for r in B.row_list}
    m = [by["key", j].masks[c] for j in range(982) for c in range(3)]
    return cx_ct(np.array(m + list(by["prod",].keys[0]) + list(B.plain_at["m2"])))


def reshare(cx, cv):
    B = cx.B
    rows = [RowVars(cx, r) for r in B.row_list]
    by = {rv.row.name: rv for rv in rows}
    conv, sdr = [by["conv", g] for g in range(7)], [by["sd", g] for g in range(4)]
    keyrows, prod = [by["key", j] for j in range(982)], by["prod",]
    M, bl = reshare_masks(cx.ct, B), cx.ct(B.plain_at["bl"])
    m, m1, m2 = M[:2946], M[2946:2949], M[2949:]
    c9 = concat([bl.take([i]) + lin.dot(M, cv[i]) for i in range(len(cv))])
    items, e3 = first_key_diffs(cx, rows)
    e6 = concat([m[:1280] - conv[g].masks[:1280] for g in range(7)])
    e9 = concat([m1 - kr.masks[3:6] for kr in keyrows])
    e10 = m - prod.masks
    v = (yield [c9, concat([e3, e6, e9, e10])])[1]
    set_key_diffs(items, v[:e3.n])
    ties6, ties9, ties10 = np.split(v[e3.n:], [e6.n, e6.n + e9.n])
    cs = f_product(prod.key_carried(np.arange(2946), ties10), [3 * np.arange(982) + b for b in range(3)])
    e17 = interleave3(*cs) - m2 - concat([kr.masks[6:9] for kr in keyrows])
    ties17 = (yield [e17])[0]
    return dict(conv=conv, sd=sdr, keyrows=keyrows, prod=prod, M=M, ties=dict(conv=ties6, k9=ties9, k10=ties10, k17=ties17))
