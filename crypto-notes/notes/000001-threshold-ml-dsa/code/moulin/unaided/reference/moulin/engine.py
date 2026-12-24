"""The preprocessing engine of moulin-unaided-engine.md, sections 1 to 4 and 6: upload, joint key, products,
openings and the final check, for one party, with the coordinator's sums and Decode. Programs (section 5)
give the openings as formulas (see program.py)."""
import collections
import numpy as np
from . import ring as r, crs, draws as dr, toss as ts
from .field import P, centred
from .encoding import Abort, pack, unpack

UPS, THETA = 29 * 2**54, 2**40
B_KEY = 27 * 2**38
PB = {1: 17 * 2**127, 2: 5 * 2**39, 3: 3 * 2**42}
B_Z, B_K, B_L = 4600, 27 * 2**45, 19 * 2**151
H_L, M_L = 9 * 2**152, 15 * 2**134
H_K, M_K = 3 * 2**47, 17 * 2**15
PR_BITS = {1: 67, 2: 22, 3: 23}
# The constants that a block changes (moulin-block.md, Table 3). ym1, pm and lg are the arguments of Chain.
Fit = collections.namedtuple("Fit", "ym1 pb pr_bits pm lg m_l")
OTHER = Fit((21, 4 * dr.a_(21)), PB, PR_BITS, (45,), (51,), M_L)
BLOCK = Fit((22, 3 * dr.a_(22) // 5), PB | {1: 2**133}, PR_BITS | {1: 68}, (45, 2 * dr.a_(45)), (51, 3 * dr.a_(51)), 9 * 2**136)
N = r.N


def clog2(x):
    return (x - 1).bit_length()


def bt_of(s):
    return 40 + clog2(15 * s + 1)


def rnd(x, g):
    """floor(x/g) rounded: floor((2x + g)/2g), on Python ints."""
    return (2 * x + g) // (2 * g)


def cmod(x, m):
    x %= m
    return x - m if x > m // 2 else x


def within(x, b):
    x = np.asarray(x, dtype=object)
    return not ((x > b).any() or (x < -b).any())


def inner(x, h, m):
    x = np.asarray(x, dtype=object)
    return not ((x >= h - m).any() or (x < -h + m).any())


_memo = {}


def shared(key, make):
    """Parties in one process share a public result. The key holds the digest of what it is computed on."""
    if key not in _memo:
        for k in [k for k in _memo if k[0] == key[0]][:-1]:
            del _memo[k]
        _memo[key] = make()
    return _memo[key]


# ---- wire encodings

def pack_wide(vals, w):
    """Non-negative integers below 2^w, little-endian at w bits, padded to a byte."""
    vals = np.asarray(vals, dtype=object).ravel()
    if w <= 63:
        return pack_u64(np.array(vals, dtype=np.uint64), w)
    lo = np.array([int(v) & (2**64 - 1) for v in vals], dtype=np.uint64)
    hi = np.array([int(v) >> 64 for v in vals], dtype=np.uint64)
    bl = np.unpackbits(lo.view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")
    bh = np.unpackbits(hi.view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")[:, :w - 64]
    return np.packbits(np.concatenate([bl, bh], axis=1).ravel(), bitorder="little").tobytes()


def pack_u64(v, w):
    v = np.ascontiguousarray(v, dtype=np.uint64)
    b = np.unpackbits(v.view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")[:, :w]
    return np.packbits(b.ravel(), bitorder="little").tobytes()


def unpack_wide(data, n, w, check="C3"):
    if len(data) != (n * w + 7) // 8:
        raise Abort(check, "length")
    if n > N:
        return np.concatenate([unpack_wide(data[at * w // 8:(at + N) * w // 8], min(N, n - at), w, check) for at in range(0, n, N)])
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
    if bits[n * w:].any():
        raise Abort(check, "padding")
    b = bits[:n * w].reshape(n, w)
    if w <= 63:
        return (b.astype(np.int64) @ (np.int64(1) << np.arange(w, dtype=np.int64)))
    lo = b[:, :64]
    hi = b[:, 64:]
    lo_v = np.packbits(lo, axis=1, bitorder="little").view(np.uint64)[:, 0]
    hi_pad = np.zeros((n, 64), dtype=np.uint8)
    hi_pad[:, :w - 64] = hi
    hi_v = np.packbits(hi_pad, axis=1, bitorder="little").view(np.uint64)[:, 0]
    return np.array([int(h) << 64 | int(l) for h, l in zip(hi_v, lo_v)], dtype=object)


def pack_signed(vals, b):
    return pack_wide(np.asarray(vals, dtype=object) + 2**(b - 1), b)


def rns_pack(x):
    """One vector of residues for each prime, in the order of the primes."""
    return b"".join(pack(v.astype(np.int64).ravel(), p) for v, p in zip(x.res, x.primes))


def rns_unpack(data, iota, shape):
    cnt = int(np.prod(shape))
    out, at = [], 0
    for k in r.MODULI[iota]:
        p = r.PRIMES[k]
        size = (cnt * r.BITS[k] + 7) // 8
        out.append(unpack(data[at:at + size], cnt, p).astype(np.uint64).reshape(shape))
        at += size
    if at != len(data):
        raise Abort("C3", "length")
    return r.R(iota, np.stack(out))


# ---- ring helpers

def rsum(x, axis):
    """Sum of residues along an axis of the elements."""
    out = []
    for v, p in zip(x.res, x.primes):
        out.append((v.astype(object).sum(axis=axis) % p).astype(np.uint64))
    return r.R(x.iota, np.stack(out))


def mat_vec(M, v):
    """M (rows, cols, len) times v (cols, len) over the subring of that length: (rows, len)."""
    prod = r.R(M.iota, np.stack([r.polymul_mod(m, np.broadcast_to(x[None], m.shape), p)
                                 for m, x, p in zip(M.res, v.res, M.primes)]))
    return rsum(prod, axis=1)


def parts_O(x):
    """(…, n) -> (…, 128 parts, 128)."""
    return ts.parts_O(x)


def low_R(x):
    """Parts 0 to 41 of an element of O, as an R of shape (42, 128)."""
    return r.R(x.iota, np.stack([parts_O(v)[..., :42, :] for v in x.res]))


def part0(x):
    """x^[0] of elements of O: the coefficients at multiples of 128, as elements of O_0."""
    return r.R(x.iota, x.res[..., ::128])


def emb_O0_in_O(ch):
    return r.spread(ch, 128)


def emb_O0_in_Oe(ch):
    out = np.zeros(np.shape(ch)[:-1] + (1024,), dtype=np.int64)
    out[..., ::8] = ch
    return out


def times_ch(ch, x):
    """ch in O_0 (integers) times an R of elements of O, O_e or O_0 (last axis n, 1024 or 128)."""
    ln = x.res.shape[-1]
    c = emb_O0_in_O(ch) if ln == N else emb_O0_in_Oe(ch) if ln == 1024 else ch
    return x * r.R.of(x.iota, np.broadcast_to(c, x.shape))


def int_times_ch(ch, x):
    """ch times integer elements (…, len), exactly."""
    x = np.asarray(x)
    ln = x.shape[-1]
    c = emb_O0_in_O(ch) if ln == N else emb_O0_in_Oe(ch) if ln == 1024 else np.asarray(ch)
    flat = x.reshape(-1, ln)
    return np.stack([r.exact_product(c, np.asarray(v, dtype=np.int64)) for v in flat]).reshape(x.shape)


def digits45(v):
    """v = sum_(k<8) 45^k d_k with d_k in [-22, 22], low digit first, by centred remainders."""
    v = np.asarray(v, dtype=np.int64).copy()
    out = np.zeros((8,) + v.shape, dtype=np.int8)
    for k in range(8):
        d = ((v + 22) % 45) - 22
        out[k] = d
        v = (v - d) // 45
    assert not v.any(), "a weight does not fit eight digits"
    return out


class Layout:
    """nc ciphertexts, the list of pairs, and for each pair a boolean mask of its opened slots."""

    def __init__(self, nc, pairs, opened):
        self.nc, self.pairs, self.opened = nc, list(pairs), opened

    @property
    def np(self):
        return len(self.pairs)


def pair_terms(pub, lay):
    """For each pair, ct_j A_j' + ct_j' A_j and A_j A_j'."""
    if "BC" not in pub:
        ct, A = pub["ct"], crs.A
        pub["BC"] = [(ct[j] * A(j2) + ct[j2] * A(j), A(j) * A(j2)) for j, j2 in lay.pairs]
    return pub["BC"]


def dp_terms(pub, lay):
    if "dp" not in pub:
        ms = r.R.of(1, pub["ms"])
        pub["dp"] = [pub["ct"][j] * pub["ct"][j2] + C * ms for (j, j2), (_, C) in zip(lay.pairs, pair_terms(pub, lay))]
    return pub["dp"]


class Party:
    """One party's engine. rank is its place in S; n_s is |S|; index is its index i (for V_i)."""

    def __init__(self, rank, indices, layout, seed, keys, fit=OTHER):
        self.rank, self.indices, self.lay, self.seed = rank, list(indices), layout, seed
        self.index, self.n_s = self.indices[rank], len(self.indices)
        self.keys, self.fit = keys, fit
        self.bt = bt_of(self.n_s)

    def dk(self, step):
        return self.keys(step)

    def need(self, ok, check, why=""):
        if not ok:
            raise Abort(check, why)

    # ---- 4.1 Upload
    def upload(self):
        dk, nc = self.dk(1), self.lay.nc
        sm = lambda name, n: dr.small(dk, name, 0, n)
        self.sk, self.uk, self.ck = sm("sk", N), sm("uk", N), sm("ck", N)
        self.e0, self.e1, self.e4 = sm("e0", N), sm("e1", N), sm("e4", N)
        self.rk, self.e2 = sm("rk", 6 * 1024).reshape(6, 1024), sm("e2", 6 * 1024).reshape(6, 1024)
        self.e3 = sm("e3", 32 * 1024).reshape(32, 1024)
        self.cn, self.e5 = sm("cn", 42 * 128).reshape(42, 128), sm("e5", 42 * 128).reshape(42, 128)
        a = dr.a_
        self.ym = [dr.chain(dk, "ym", 0, 256, *self.fit.ym1), dr.chain(dk, "ym", 1, 256, 5, 3 * a(5)), dr.chain(dk, "ym", 2, 256, 6)]
        gm = dr.uniform_rns(dk, "gm", 0, 36 * 128, 1)
        self.gm = r.R(1, gm.res.reshape(len(gm.res), 36, 128).copy())
        self.iv = dr.interval(dk, "lane-interval", 0, 24, H_L)
        self.lg = dr.chain(dk, "lane", 0, 24, *self.fit.lg)
        # step 2
        self.gm.res[:, :12, 0] = 0
        lm = [[int(self.iv[8 * l + k]) + int(self.lg[8 * l + k]) for k in range(8)] for l in range(3)]
        for l in range(3):
            lm[l][0] = lm[l][0] + cmod(-sum(45**k * lm[l][k] for k in range(1, 8)) - lm[l][0], P)
        self.lm = lm
        for l in range(3):
            for k in range(8):
                for t, p in enumerate(self.gm.primes):
                    self.gm.res[t, 12 + 8 * l + k, 0] = lm[l][k] % p
        # step 3
        skR = r.R.of(1, self.sk)
        self.ph, ctq = [], []
        inv0 = {k: pow(r.PRIMES[0], -1, r.PRIMES[k]) for k in (1, 2, 3)}
        for j in range(nc):
            nz = dr.chain(dk, "nz", j, N, 16, 3 * a(16))
            sa = crs.A(j) * skR + r.R.of(1, nz)
            res0 = sa.res[0].astype(np.int64)
            res = np.where(res0 > r.PRIMES[0] // 2, res0 - r.PRIMES[0], res0)
            self.ph.append(nz - res)
            q = [((sa.res[t].astype(object) - res) * inv0[k]) % r.PRIMES[k] for t, k in ((1, 1), (2, 2), (3, 3))]
            ctq.append(r.R(4, np.stack([np.array(v, dtype=np.uint64) for v in q])))
        self.ph = np.array(self.ph)
        # fields
        C = crs.consts()
        fields = {}
        rk3 = r.R.of(3, self.rk)
        fields["Ua"] = mat_vec(crs.U(), rk3) + self.e2
        for j in range(nc):
            fields["ct%d" % j] = ctq[j]
        sk2, uk2 = r.R.of(2, self.sk), r.R.of(2, self.uk)
        fields["Ka"] = C["ka"] * sk2 + self.e0
        fields["Kb"] = sk2.scale(UPS) - C["ka"] * uk2 + self.e1
        fields["Ub"] = mat_vec(crs.V(self.index, self.seed), rk3) + r.R.of(3, r.pack_comp(self.sk, self.uk)).scale(THETA) + self.e3
        ck3 = r.R.of(3, self.ck)
        fields["Ca"] = C["ca"] * ck3 + self.e4
        fields["Cb"] = low_R(C["cb"] * ck3) + r.R.of(3, self.cn).scale(THETA) + self.e5
        cmck = low_R(C["cm"] * r.R.of(1, self.ck)) + r.R.of(1, self.cn)
        err = r.R(1, np.concatenate([r.R.of(1, np.concatenate(self.ym).reshape(6, 128)).res, self.gm.res], axis=1))
        fields["Cm"] = cmck + err
        return [rns_pack(fields[k]) for k in self.upload_order()]

    def upload_order(self):
        return ["Ua"] + ["ct%d" % j for j in range(self.lay.nc)] + ["Ka", "Kb", "Ub", "Ca", "Cb", "Cm"]

    def slot_shares(self):
        """Shares of the random values: the slots of the phases."""
        return r.slots(self.ph % P)

    # reply of round 1: the common values
    def read_upload(self, pub):
        self.pub = pub

    # ---- 4.2 JointKey
    def jointkey(self, pad):
        dk = self.dk(2)
        a = dr.a_
        self.os = r.exact_product(self.sk, self.sk)
        self.on = r.exact_product(self.e1, self.sk) + r.exact_product(self.e0, self.uk)
        kd, kd2 = dr.chain(dk, "lk", 0, N, 13, 3 * a(13)), dr.chain(dk, "fk", 0, N, 13, 3 * a(13))
        self.lk = np.asarray(kd, dtype=object) - self.os
        self.fk = np.asarray(kd2, dtype=object) - self.on
        ko = self.pub["Kb"] * r.R.of(2, self.sk) + self.pub["Ka"] * r.R.of(2, self.uk) + r.R.of(2, self.lk).scale(UPS) + r.R.of(2, self.fk)
        x = (ko + pad).ints()
        return pack_wide([rnd(int(v), 2**41) for v in x], 77)

    # ---- 4.3 Multiply
    def ds(self, pi, x, y):
        B, C = pair_terms(self.pub, self.lay)[pi]
        return -(B * x) - C * y

    def dp(self, pi):
        return dp_terms(self.pub, self.lay)[pi]

    def pl(self, iota):
        """The own projected list, as a flat integer vector."""
        if iota == 1:
            return np.asarray(self.ph, dtype=np.int64).ravel()
        if iota == 2:
            return np.concatenate([self.sk, self.uk, self.e0, self.e1]).astype(np.int64)
        sl = np.zeros((self.n_s, 12, 1024), dtype=np.int64)
        sl[self.rank] = np.concatenate([self.rk, self.e2])
        return np.concatenate([sl.ravel(), self.e3.ravel()])

    def project(self, Pis):
        """Step 2 of Multiply: the fields of the projections."""
        self.pr = {}
        for iota in (1, 2, 3):
            v = self.pl(iota)
            self.pr[iota] = np.asarray(self.ym[iota - 1], dtype=object) + matvec_pm(Pis[iota], v)
            self.need(sum(int(x) ** 2 for x in self.pr[iota]) <= self.fit.pb[iota], "E2", "own projection %d" % iota)
        return [pack_signed(self.pr[k], self.fit.pr_bits[k]) for k in (1, 2, 3)]

    def multiply(self, Pis):
        projections, dk = self.project(Pis), self.dk(3)
        skR, lkR = r.R.of(1, self.sk), r.R.of(1, self.lk)
        self.hw, out = [], []
        pinv = pow(P, -1, r.Q1)
        for pi, (j, j2) in enumerate(self.lay.pairs):
            ow = r.exact_product(self.ph[j], self.ph[j2])
            hw = dr.uniform(dk, "hm", pi, N, P)
            hw[self.lay.opened[pi]] = 0
            hm = r.unslot(hw)
            pm = dr.chain(dk, "pm", pi, N, *self.fit.pm)
            d = ((ow + hm - pm) % P).astype(np.int64)
            near = pm + np.where(d > P // 2, d - P, d)
            pf = self.ds(pi, skR, lkR) + r.R.of(1, near - ow)
            if self.rank == 0:
                pf = pf + self.dp(pi)
            x = (pf.ints() * pinv) % r.Q1
            out.append(pack_wide(rnd(x * 2**self.bt, r.Q1) % 2**self.bt, self.bt))
            self.hw.append(hw)
        return [b"".join(out)] + projections

    def read_multiply(self, pr_sums, mine):
        """mine maps a pair to the hidden slots handed to this party (values in slot order)."""
        for k in (1, 2, 3):
            if sum(int(x) ** 2 for x in pr_sums[k]) > self.n_s**2 * self.fit.pb[k]:
                raise Abort("E2", "summed projection %d" % k)
        self.pr_sum = pr_sums
        sh = []
        for pi in range(self.lay.np):
            s = (-(self.hw[pi] * N)) % P
            if pi in mine:
                hid = ~self.lay.opened[pi]
                s[hid] = (s[hid] + mine[pi]) % P
            sh.append(s)
        self.pair_shares = np.array(sh)

    def shares(self):
        """All variables: ciphertext slots, then pair slots."""
        return np.concatenate([self.slot_shares(), self.pair_shares])


def matvec_pm(Pm, v):
    """Pm times an integer vector v of values below 2^62, exactly."""
    v = np.asarray(v, dtype=np.int64)
    limbs = np.stack([v & (2**31 - 1), v >> 31], axis=1).astype(np.float64)
    out = sum((blk @ limbs[at]).astype(np.int64) for at, blk in Pm.blocks())
    return out[:, 0] + out[:, 1].astype(object) * 2**31


# ---- Decode (coordinator)

def decode(sm, lay, bt):
    """sm (np, n) sums modulo 2^bt. Returns the decoded slot values (np, n)."""
    out = []
    for pi in range(lay.np):
        y = rnd(np.asarray(sm[pi], dtype=object) * P, 2**bt)
        out.append(r.slots(((-r.Q1 % P) * y % P).astype(np.int64)))
    return np.array(out)


def hand_out(dec, lay, n_s):
    """The opened slots by pair and slot, and for each rank the hidden slots of its pairs."""
    opened = np.concatenate([dec[pi][lay.opened[pi]] for pi in range(lay.np)])
    mine = {k: {pi: dec[pi][~lay.opened[pi]] for pi in range(lay.np) if pi % n_s == k} for k in range(n_s)}
    return opened, mine


# ---- 6 the final check: public parts

class Public:
    """What every party computes from public values: claims' public sides, weights and the checks."""

    def __init__(self, lay, indices, seed, pub, sid, total1, total2, log, Pis=None):
        """log: (Expr, values) of every value opened from round 3 on, in the order of opening. Variables
        count ciphertext slots first (j n + s), then pair slots ((nc + pi) n + s)."""
        from . import lin
        self.lay, self.indices, self.seed, self.pub = lay, list(indices), seed, pub
        self.n_s, self.sid, self.t1, self.t2 = len(indices), sid, total1, total2
        nc, npairs = lay.nc, lay.np
        self.n_open = sum(len(v) for _, v in log)
        self.lens = {1: nc * N, 2: 4 * N, 3: self.n_s * 12 * 1024 + 32 * 1024}
        self.Pis = Pis or {k: ts.Pi(sid, total1, k, self.lens[k]) for k in (1, 2, 3)}
        om = np.stack([ts.lane_weights(sid, total2, l, self.n_open) for l in range(3)])
        weighted, at, self.tot = [], 0, [0, 0, 0]
        for ex, v in log:
            w = om[:, at:at + len(v)]
            weighted.append((ex, w))
            val = (np.asarray(v, dtype=np.int64) - ex.const) % P
            for l in range(3):
                self.tot[l] = (self.tot[l] + int(r._mulmod(w[l].astype(np.uint64), val.astype(np.uint64), P).astype(object).sum())) % P
            at += len(v)
        W = lin.adjoint(weighted, (nc + npairs) * N, 3)
        W = W.reshape(3, nc + npairs, N)
        self.lnw_ct = [r.unslot(W[l, :nc]) for l in range(3)]
        self.di = [digits45(r.unslot(W[l, nc:])) for l in range(3)]          # (8, np, n)
        self.bw = [ts.bw(sid, total2, c) for c in range(12)]
        self._bwpi = {}
        self._lane = {}

    # linking weights bw_c Pi_iota on the coefficients of pl_iota, as plain residues; lifts() conjugates and transforms their parts
    def bwpi(self, c):
        iota = 1 + c // 4
        if iota not in self._bwpi:
            Pm, cs = self.Pis[iota], range(4 * iota - 4, 4 * iota)
            w = np.stack([self.bw[x].res for x in cs])                      # (4, primes, 256)
            limbs = np.stack([w & np.uint64(2**25 - 1), w >> np.uint64(25)]).reshape(-1, 256).astype(np.float64)
            out, primes = np.empty(w.shape[:2] + (Pm.length,), dtype=np.uint64), np.array(self.bw[cs[0]].primes)[:, None]
            for at, blk in Pm.blocks():
                a = (limbs @ blk).astype(np.int64).reshape((2,) + w.shape[:2] + (-1,))
                out[..., at] = (a[0] + (a[1] << 25)) % primes              # below 2^59
            self._bwpi[iota] = out
        return r.R(iota, self._bwpi[iota][c % 4])

    def list_parts(self, iota, flat):
        """flat (…, L) coefficients of pl_iota -> (…, parts, 128)."""
        if iota in (1, 2):
            x = flat.reshape(flat.shape[:-1] + (-1, N))
            return ts.parts_O(x).reshape(flat.shape[:-1] + (-1, 128))
        x = flat.reshape(flat.shape[:-1] + (-1, 1024))
        return ts.parts_Oe(x).reshape(flat.shape[:-1] + (-1, 128))

    def lifts(self, iota, x):
        """lift(bw_c Pi, x) for the four claims on pl_iota; x is an R or integers over its coefficients."""
        xr = x if isinstance(x, r.R) else r.R.of(iota, x)
        out = np.zeros((4, len(xr.res), 128), dtype=np.uint64)
        for t, p in enumerate(xr.primes):
            X = r.fwd(self.list_parts(iota, xr.res[t]))
            for k in range(4):
                W = self.list_parts(iota, self.bwpi(4 * iota - 4 + k).res[t])
                out[k, t] = r.dot(r.fwd(centred(ts.wbar_res(W, p).astype(np.int64), p)), X, p)      # the sum stays below 2^123
        return [r.R(iota, o) for o in out]

    def lift_ym(self, c, y):
        """lift(bw_c, y) for y in Z^256 as two parts (R or integers)."""
        iota = 1 + c // 4
        W = r.R(iota, self.bw[c].res.reshape(-1, 2, 128))
        yr = y if isinstance(y, r.R) else r.R.of(iota, np.asarray(y).reshape(2, 128))
        out = []
        for wr, yv, p in zip(W.res, yr.res, W.primes):
            prod = r.polymul_mod(ts.wbar_res(wr, p), yv.reshape(2, 128), p)
            out.append((prod.astype(object).sum(axis=0) % p).astype(np.uint64))
        return r.R(iota, np.stack(out))

    def lanes(self):
        """For each (l, k): DB, DC, DP with Lane(ds(x, y), -A x) = -(DB x + DC y)^[0] and Lane(dp, ct) = DP^[0]."""
        if not self._lane:
            BC, dp, nc = pair_terms(self.pub, self.lay), dp_terms(self.pub, self.lay), self.lay.nc
            out = np.zeros((3, 8, 3, 4, N), dtype=np.uint64)
            for weights, lists in ((self.di, {0: [x for x, _ in BC], 1: [x for _, x in BC], 2: dp}),
                                   ([w[None] for w in self.lnw_ct], {0: [crs.A(j) for j in range(nc)], 2: self.pub["ct"]})):
                for at in range(0, weights[0].shape[1], 64):
                    D = {(l, k): r.fwd(w[at:at + 64]) for l in range(3) for k, w in enumerate(weights[l])}
                    for t, p in enumerate(r.PRIMES):
                        for z, xs in lists.items():
                            F = r.fwd(np.stack([x.res[t] for x in xs[at:at + 64]]))
                            for (l, k), d in D.items():
                                out[l, k, z, t] = (out[l, k, z, t] + r.dot(d, F, p)) % np.uint64(p)
            BC.clear(), dp.clear()                                           # their last use
            self._lane = {(l, k): [r.R(1, out[l, k, z]) for z in range(3)] for l in range(3) for k in range(8)}
        return self._lane

    def opening_maps(self, sk, lk):
        sk, lk, ln = r.R.of(1, sk), r.R.of(1, lk), self.lanes()
        return [-part0(ln[l, k][0] * sk + ln[l, k][1] * lk) for l in range(3) for k in range(8)]

    def sec(self, v):
        """The 36 secret sides on values v = (rk of each party, sk, uk, ck, cn, lk)."""
        cm = low_R(crs.consts()["cm"] * r.R.of(1, v["ck"])) + r.R.of(1, v["cn"])         # (42, 128)
        out = []
        for iota in (1, 2, 3):
            for k, x in enumerate(self.lifts(iota, self.sec_list(iota, v))):
                c = 4 * iota - 4 + k
                out.append(x - self.lift_ym(c, cm[2 * iota - 2:2 * iota].to(iota)) - cm[6 + c].to(iota))
        return out + [x - cm[18 + k] for k, x in enumerate(self.opening_maps(v["sk"], v["lk"]))]

    def sec_list(self, iota, v):
        """The secret part of pl_iota on values v, as an R over its coefficients."""
        C = crs.consts()
        if iota == 1:
            skR = r.R.of(1, v["sk"])
            return r.R(1, np.concatenate([(-(crs.A(j) * skR)).res for j in range(self.lay.nc)], axis=1))
        if iota == 2:
            sk, uk = r.R.of(2, v["sk"]), r.R.of(2, v["uk"])
            parts = [sk, uk, -(C["ka"] * sk), C["ka"] * uk - sk.scale(UPS)]
            return r.R(2, np.concatenate([x.res for x in parts], axis=1))
        segs = []
        tot = r.R.zeros(3, (32, 1024))
        for t, i in enumerate(self.indices):
            rk = r.R.of(3, v["rk"][t])
            segs += [rk.res.reshape(2, -1), (-mat_vec(crs.U(), rk)).res.reshape(2, -1)]
            tot = tot + mat_vec(crs.V(i, self.seed), rk)
        tot = tot + r.R.of(3, r.pack_comp(v["sk"], v["uk"])).scale(THETA)
        segs.append((-tot).res.reshape(2, -1))
        return r.R(3, np.concatenate(segs, axis=1))

    def pub_sides(self):
        Cm, z = self.pub["Cm"], np.zeros((3, N), dtype=np.uint64)
        segs = []
        for t in range(self.n_s):
            segs += [np.zeros((2, 6 * 1024), dtype=np.uint64), self.pub["Ua"][t].res.reshape(2, -1)]
        lists = {1: [x.res for x in self.pub["ct"]], 2: [z, z, self.pub["Ka"].res, self.pub["Kb"].res],
                 3: segs + [self.pub["Ub"].res.reshape(2, -1)]}
        out = []
        for iota in (1, 2, 3):
            for k, x in enumerate(self.lifts(iota, r.R(iota, np.concatenate(lists[iota], axis=1)))):
                c = 4 * iota - 4 + k
                out.append(x + self.lift_ym(c, Cm[2 * iota - 2:2 * iota].to(iota)) + Cm[6 + c].to(iota))
        return out + [Cm[18 + k] for k in range(24)]

    def mp_own(self, p):
        """The 36 maps on a party's own values."""
        out, maps = [], self.opening_maps(p.sk, p.lk)
        for iota in (1, 2, 3):
            out += [x + self.lift_ym(4 * iota - 4 + k, p.ym[iota - 1]) for k, x in enumerate(self.lifts(iota, p.pl(iota)))]
        return out + maps


def modulus_of(c):
    return 1 + c // 4 if c < 12 else 1


def own_digit_terms(di, ow):
    """od_(l,k) = const(sum of di ow) over the integers, with ow cut into limbs of 30 bits."""
    od = [[0] * 8 for _ in range(3)]
    for pi, b in enumerate(ow):
        rb = np.concatenate([b[:1], -b[:0:-1]])
        limbs = [((rb >> (30 * z)) & (2**30 - 1)).astype(np.int64) for z in range(3)] + [(rb >> 90).astype(np.int64)]
        for l in range(3):
            for z, x in enumerate(limbs):
                for k, y in enumerate(di[l][:, pi] @ x):
                    od[l][k] += int(y) << (30 * z)
    return od


def unpack_comp(x):
    """Inverse of pack: (32, 1024) -> sk, uk (n each)."""
    x = np.asarray(x)
    return x[:16].swapaxes(0, 1).reshape(N), x[16:].swapaxes(0, 1).reshape(N)


def commit(party, Pb):
    """Section 6.3 at one party. Returns the fields in the order of the message."""
    p = party
    # E3
    od = own_digit_terms(Pb.di, (r.exact_product(p.ph[j], p.ph[j2]) for j, j2 in p.lay.pairs))
    p.need(inner([int(p.iv[8 * l + k]) + od[l][k] for l in range(3) for k in range(8)], H_L, p.fit.m_l), "E3")
    p.cl = [x + p.gm[c].to(modulus_of(c)) for c, x in enumerate(Pb.mp_own(p))]
    # masks
    dk = p.dk("commit")
    a = dr.a_
    m = {}
    for name, n in (("rk", 6 * 1024), ("sk", N), ("uk", N), ("ck", N), ("cn", 42 * 128), ("e2", 6 * 1024), ("e3", 32 * 1024), ("e4", N), ("e5", 42 * 128)):
        m[name] = dr.chain(dk, name, 1, n, 3)
    m["rk"], m["e2"], m["e3"] = m["rk"].reshape(6, 1024), m["e2"].reshape(6, 1024), m["e3"].reshape(32, 1024)
    m["cn"], m["e5"] = m["cn"].reshape(42, 128), m["e5"].reshape(42, 128)
    p.iv_lk, p.iv_fk = dr.interval(dk, "lk", 1, N, H_K), dr.interval(dk, "fk", 1, N, H_K)
    dr_lk, dr_fk = dr.chain(dk, "lk", 2, N, 15, 2 * a(15)), dr.chain(dk, "fk", 2, N, 15, 2 * a(15))
    p.masks, p.Pb = m, Pb
    m["lk"] = np.asarray(p.iv_lk, dtype=np.int64) + dr_lk
    m["fk"] = np.asarray(p.iv_fk, dtype=np.int64) + dr_fk
    p.masks = m
    C = crs.consts()
    rk3 = r.R.of(3, m["rk"])
    fm = {}
    fm["Ua"] = mat_vec(crs.U(), rk3) + m["e2"]
    fm["Ub"] = mat_vec(crs.V(p.index, p.seed), rk3) + r.R.of(3, r.pack_comp(m["sk"], m["uk"])).scale(THETA) + m["e3"]
    ck3 = r.R.of(3, m["ck"])
    fm["Ca"] = C["ca"] * ck3 + m["e4"]
    fm["Cb"] = low_R(C["cb"] * ck3) + r.R.of(3, m["cn"]).scale(THETA) + m["e5"]
    ko = p.pub["Kb"] * r.R.of(2, m["sk"]) + p.pub["Ka"] * r.R.of(2, m["uk"]) + r.R.of(2, m["lk"]).scale(UPS) + r.R.of(2, m["fk"])
    fm["Ko"] = ko
    rks = np.zeros((p.n_s, 6, 1024), dtype=np.int64)
    rks[p.rank] = m["rk"]
    v = dict(rk=rks, sk=m["sk"], uk=m["uk"], ck=m["ck"], cn=m["cn"], lk=m["lk"])
    p.fm_claims = Pb.sec(v)
    p.fm = fm
    return ([rns_pack(x) for x in p.cl] + [rns_pack(fm[k]) for k in ("Ua", "Ub", "Ca", "Cb")]
            + [pack_wide([rnd(int(x), 2**47) for x in ko.ints()], 71)] + [rns_pack(x) for x in p.fm_claims])


def respond(party, ch):
    p, m = party, party.masks
    p.need(inner(np.asarray(p.iv_lk, dtype=object) - int_times_ch(ch, p.os), H_K, M_K)
           and inner(np.asarray(p.iv_fk, dtype=object) - int_times_ch(ch, p.on), H_K, M_K), "E4")
    own = dict(rk=p.rk, sk=p.sk, uk=p.uk, ck=p.ck, cn=p.cn, e2=p.e2, e3=p.e3, e4=p.e4, e5=p.e5)
    an = {k: np.asarray(m[k], dtype=object) + int_times_ch(ch, own[k]) for k in own}
    for k, x in an.items():
        p.need(within(x, B_Z), "E5", "own response " + k)
    p.an = an
    return [pack_signed(an["rk"].ravel(), 14), pack_signed(an["ck"], 14)]


def check(Pb, ch, cl, fm_claims, fm, an_rk, an_ck):
    """Section 6.5 on public values. cl and fm_claims are the 36 summed claims and first moves, fm the
    summed first moves of the relations (Ua as a list), an_rk the listed responses, an_ck their sum."""
    pub, s = Pb.pub, Pb.n_s
    C = crs.consts()
    # E5, relations in the order of Table 7
    for t, i in enumerate(Pb.indices):
        if not within(an_rk[t], B_Z):
            raise Abort("E5", "response rk of %d" % i)
        X = (fm["Ua"][t] + times_ch(ch, pub["Ua"][t]) - mat_vec(crs.U(), r.R.of(3, an_rk[t]))).centred()
        if not within(X, B_Z):
            raise Abort("E5", "error of Ua %d" % i)
    rk_sum = r.R.zeros(3, (32, 1024))
    for t, i in enumerate(Pb.indices):
        rk_sum = rk_sum + mat_vec(crs.V(i, Pb.seed), r.R.of(3, an_rk[t]))
    X = (fm["Ub"] + times_ch(ch, pub["Ub"]) - rk_sum).centred()
    pk = rnd(X, THETA)
    err = X - pk * THETA
    if not (within(pk, s * B_Z) and within(err, s * B_Z)):
        raise Abort("E5", "Ub")
    an_sk, an_uk = unpack_comp(pk)
    if not within(an_ck, s * B_Z):
        raise Abort("E5", "response ck")
    X = (fm["Ca"] + times_ch(ch, pub["Ca"]) - C["ca"] * r.R.of(3, an_ck)).centred()
    if not within(X, s * B_Z):
        raise Abort("E5", "Ca")
    X = (fm["Cb"] + times_ch(ch, pub["Cb"]) - low_R(C["cb"] * r.R.of(3, an_ck))).centred()
    an_cn = rnd(X, THETA)
    if not (within(an_cn, s * B_Z) and within(X - an_cn * THETA, s * B_Z)):
        raise Abort("E5", "Cb")
    X = (fm["Ko"] + times_ch(ch, pub["Ko"]) - pub["Kb"] * r.R.of(2, an_sk.astype(np.int64)) - pub["Ka"] * r.R.of(2, an_uk.astype(np.int64))).centred()
    an_lk = rnd(X, UPS)
    if not (within(an_lk, s * B_K) and within(X - an_lk * UPS, s * B_K)):
        raise Abort("E5", "Ko")
    v = dict(rk=np.asarray(an_rk, dtype=np.int64), sk=an_sk.astype(np.int64), uk=an_uk.astype(np.int64),
             ck=np.asarray(an_ck, dtype=np.int64), cn=an_cn.astype(np.int64), lk=an_lk)
    fails = []
    for c, (pb, sc) in enumerate(zip(Pb.pub_sides(), Pb.sec(v))):
        if not fm_claims[c] + times_ch(ch, cl[c] - pb) == sc:
            fails.append(("E5", "claim %d" % c))
    for c in range(12):
        iota = 1 + c // 4
        if int(cl[c].ints()[0]) != int((Pb.bw[c].ints() * pub["pr"][iota]).sum()) % r.QOF[iota]:
            fails.append(("E6", "claim %d" % c))
    for l in range(3):
        ls = [cmod(int((cl[12 + 8 * l + k] + part0(Pb.lanes()[l, k][2])).ints()[0]), r.Q1) for k in range(8)]
        if not within(ls, s * B_L):
            fails.append(("E7", "bound in lane %d" % l))
        elif sum(45**k * ls[k] for k in range(8)) % P != Pb.tot[l]:
            fails.append(("E7", "lane %d" % l))
    if fails:                   # the first failure names the check
        raise Abort(fails[0][0], "; ".join("%s %s" % f for f in fails))
    return True
