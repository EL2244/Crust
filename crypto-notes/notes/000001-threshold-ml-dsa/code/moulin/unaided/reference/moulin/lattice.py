"""The engine of moulin-unaided-engine.md in the rounds of a session: its fields, sums and checks."""
import functools
import numpy as np
from . import engine as E, ring as r, toss as ts
from .channel import Field
from .encoding import PRF
from .field import P
from .plain import Engine, Products, N


def residues(kind, name, S, iota, shape, value):
    """A field modulo a product of primes: one vector for each prime."""
    f = Field(kind, name, S, None, value)
    f.read = lambda x: E.rns_unpack(x, iota, shape)
    f.combine = lambda xs: E.rns_pack(functools.reduce(lambda a, b: a + b, map(f.read, xs)))
    return f


def integers(kind, name, S, n, bits, value, signed=False):
    """A field of integers. A sum travels with ceil(log2 |S|) more bits."""
    f, terms = Field(kind, name, S, None, value), len(S) if kind == "sum" else 1
    wide, off = bits + E.clog2(terms), terms * 2**(bits - 1) if signed else 0
    f.read = lambda x: E.unpack_wide(x, n, wide) - off
    f.combine = lambda xs: E.pack_wide(sum(np.asarray(E.unpack_wide(x, n, bits), dtype=object) for x in xs), wide)
    return f


class Lattice(Engine):
    Party = E.Party

    def __init__(self, run, kind, n_a=0, lopsided=False, signers=0, seed=None):
        super().__init__(run, kind, n_a, lopsided, signers)
        self.last, self.seed, S = {"key": 17, "batch": 11, "block": 11, "reshare": 5}[kind], seed, run.S
        self.fit = E.BLOCK if kind == "block" else E.OTHER
        keys = lambda step: run.engine_key(self.last + 2 if step == "commit" else step)
        self.p = self.Party(S.index(run.idx), S, self.B.layout, seed, keys, self.fit) if run.computes else None

    def upload(self):
        S, nc = self.run.S, self.B.nc
        vals = [None] * (nc + 7)
        if self.p:
            vals = self.p.upload()
            self.ct = self.p.slot_shares().ravel()
        form = ([("list", "Ua", 3, (6, 1024))] + [("sum", "ct%d" % j, 4, (N,)) for j in range(nc)]
                + [("sum", "Ka", 2, (N,)), ("sum", "Kb", 2, (N,)), ("sum", "Ub", 3, (32, 1024)), ("sum", "Ca", 3, (N,)),
                   ("sum", "Cb", 3, (42, 128)), ("sum", "Cm", 1, (42, 128))])
        return [residues(k, name, S, iota, shape, v) for (k, name, iota, shape), v in zip(form, vals)]

    def uploaded(self, got):
        if not self.p:
            return

        def make():
            pub = {k: got[k] for k in ("Ua", "Ka", "Kb", "Ub", "Ca", "Cb", "Cm")}
            times_p0 = lambda x: np.concatenate([np.zeros((1, N), dtype=np.uint64), x.scale(r.PRIMES[0]).res])
            pub["ct"] = [r.R(1, times_p0(got["ct%d" % j])) for j in range(self.B.nc)]
            return pub
        self.p.read_upload(E.shared(("upload", self.run.dg), make))

    def key_step(self):
        run, val = self.run, None
        if self.p:
            pad = r.R.zeros(2, (N,))
            for j in run.S:
                if j != run.idx:
                    s = PRF(run.keys[j], "prep", min(run.idx, j), max(run.idx, j), 2, run.dg)
                    z = r.R(2, np.stack([s.uniform(N, p).astype(np.uint64) for p in pad.primes]))
                    pad = pad + z if j > run.idx else pad - z
            val = self.p.jointkey(pad)
        return [integers("sum", "Ko", run.S, N, 77, val)]

    def products(self, got, total1):
        run, lay, S = self.run, self.B.layout, self.run.S
        vals = [None] * 4
        if self.p:
            def make():
                pub = dict(self.p.pub, Ko=r.R.of(2, got["Ko"] * 2**41 % r.Q2))
                x = pub["Ko"].centred()
                ms = E.rnd(x, E.UPS)
                if not (E.within(ms, len(S) * E.B_KEY) and E.within(x - E.UPS * ms, len(S) * E.B_KEY)):
                    return None
                pub["ms"] = ms.astype(np.int64)
                return pub
            pub = E.shared(("key", run.dg), make)
            run.need(pub is not None, "E1")
            self.p.pub, self.total1 = pub, total1
            lens = {1: lay.nc * N, 2: 4 * N, 3: (12 * len(S) + 32) * 1024}
            self.Pis = {k: ts.Pi(run.sid, total1, k, lens[k]) for k in (1, 2, 3)}
            vals = self.p.multiply(self.Pis)
        return [self.product_field(vals[0])] + [integers("sum", "pr%d" % k, S, 256, self.fit.pr_bits[k], vals[k], True) for k in (1, 2, 3)]

    def product_field(self, value):
        """The field of the products. The negative of mask is the party's share before the reply."""
        lay, bt = self.B.layout, E.bt_of(len(self.run.S))
        f = self.field = Products(self.run.S, self.B, value)
        f.decode = lambda xs: E.decode((sum(E.unpack_wide(x, lay.np * N, bt) for x in xs) % 2**bt).reshape(lay.np, N), lay, bt).ravel()
        self.mask = np.concatenate(self.p.hw) * N % P if self.p else np.zeros(lay.np * N, dtype=np.int64)
        return f

    def multiplied(self, got):
        if self.p:
            self.pr = {k: np.asarray(got["pr%d" % k], dtype=object) for k in (1, 2, 3)}
            for k in (1, 2, 3):
                self.run.need(int((self.pr[k] ** 2).sum()) <= len(self.run.S) ** 2 * self.fit.pb[k], "E2", "summed projection %d" % k)

    def commit(self, total2):
        run, S, vals = self.run, self.run.S, [None] * 77
        if self.p:
            self.Pb = E.shared(("public", run.dg), lambda: E.Public(self.B.layout, S, self.seed, dict(self.p.pub, pr=self.pr), run.sid,
                                                                    self.total1, total2, self.log, self.Pis))
            vals = E.commit(self.p, self.Pb)
        claims = lambda what, vs: [residues("sum", "%s%d" % (what, c), S, E.modulus_of(c), (128,), v) for c, v in enumerate(vs)]
        form = [("list", "Ua", (6, 1024)), ("sum", "Ub", (32, 1024)), ("sum", "Ca", (N,)), ("sum", "Cb", (42, 128))]
        return (claims("cl", vals[:36]) + [residues(k, "fm-" + name, S, 3, shape, v) for (k, name, shape), v in zip(form, vals[36:40])]
                + [integers("sum", "fm-Ko", S, N, 71, vals[40])] + claims("fm", vals[41:]))

    def respond(self, got, total3):
        run, vals = self.run, [None, None]
        if self.p:
            self.moves, self.ch = got, ts.challenge(run.sid, total3)
            vals = E.respond(self.p, self.ch)
        return [integers("list", "an-rk", run.S, 6144, 14, vals[0], True), integers("sum", "an-ck", run.S, N, 14, vals[1], True)]

    def check(self, got):
        if self.p:
            m = self.moves
            fm = {k: m["fm-" + k] for k in ("Ua", "Ub", "Ca", "Cb")} | {"Ko": r.R.of(2, m["fm-Ko"] * 2**47 % r.Q2)}
            E.shared(("check", self.run.dg), lambda: E.check(self.Pb, self.ch, [m["cl%d" % c] for c in range(36)], [m["fm%d" % c] for c in range(36)],
                                                             fm, [x.reshape(6, 1024) for x in got["an-rk"]], got["an-ck"]))
            self.p = self.Pb = self.moves = self.Pis = None
