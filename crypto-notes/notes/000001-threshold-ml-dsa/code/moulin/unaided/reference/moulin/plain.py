"""The plain engine of vectors/README.md in the rounds of moulin-unaided-engine.md. It hides nothing."""
import functools
import numpy as np
from . import block, layout, lin, party, program
from .channel import Field, RAW, parse
from .encoding import Abort, G, pack
from .field import P, mul
from .rows import Rows

N = 16384
build = functools.lru_cache(maxsize=8)(layout.build)


class Products(Field):
    """The field of round 3. The coordinator opens some slots and hands out the others."""

    def __init__(self, S, B, value):
        super().__init__("decode", "products", S, [(P, len(B.pairs) * N)], value)
        self.opened = np.concatenate(B.opened)
        rank = np.repeat(np.arange(len(B.pairs)) % len(S), N)
        self.hidden = {j: ~self.opened & (rank == r) for r, j in enumerate(S)}

    def decode(self, came):
        return sum(parse(v, self.fmt) for v in came) % P

    def answer(self, slots, to):
        """The common part and the private part for this reader."""
        return pack(slots[self.opened], P), pack(slots[self.hidden[to]], P) if to in self.hidden else b""

    def take(self, x, idx):
        """The opened slots, and what this reader adds to its shares of hidden slots."""
        return parse(x[0], [(P, int(self.opened.sum()))]), parse(x[1], [(P, int(np.sum(self.hidden.get(idx, 0))))])


class _Trace:
    """The public course of a program. Parties of one process that saw the same replies share it."""
    cache = {}

    def __init__(self, B, make, opened):
        self.args, self.steps, self.inputs = (B, make, opened), [], []
        self.cx = program.Ctx(B, opened)
        self.gen = make(self.cx)

    @classmethod
    def at(cls, key, B, make, opened):
        if key not in cls.cache:
            if len(cls.cache) > 3:
                cls.cache.clear()
            cls.cache[key] = cls(B, make, opened)
        return cls.cache[key]

    def step(self, k, history):
        """The fields of step k after these opened values, or the outputs. Returns (trace, result)."""
        same = all(all(np.array_equal(a, b) for a, b in zip(x, y)) for x, y in zip(history, self.inputs))
        if not same:
            t = _Trace(*self.args)
            for n in range(k):
                t.step(n, history[:n])
            return t.step(k, history)
        if k == len(self.steps):
            if k:
                self.inputs.append(history[-1])
            try:
                self.steps.append(self.gen.send(history[-1] if k else None))
            except StopIteration as stop:
                self.steps.append(stop.value)
            except Abort as e:
                self.steps.append(e)
        if isinstance(self.steps[k], Abort):
            raise self.steps[k]
        return self, self.steps[k]


class Engine:
    """One party's view of the engine. The coordinator holds shares of zero, and a new party holds none."""

    def __init__(self, run, kind, n_a=0, lopsided=False, signers=0, seed=None):
        self.run, self.B = run, block.build() if kind == "block" else build(kind, n_a, lopsided, signers)
        self.ct = np.zeros(self.B.nc * N, dtype=np.int64)

    def upload(self):
        run, val = self.run, None
        if run.computes:
            self.ct = G("draw", run.engine_key(1), "upload", 0).uniform(self.ct.size, P)
            val = pack(self.ct, P)
        return [Field("sum", "upload", run.S, [(P, self.ct.size)], val)]

    def uploaded(self, got):
        self.summed = got.get("upload")

    def key_step(self):
        return []

    def multiplied(self, got):
        pass

    def commit(self, total2):
        return []

    def respond(self, got, total3):
        return []

    def check(self, got):
        pass

    def at(self, places):
        """Own shares of these slots of ciphertexts."""
        places = np.asarray(places)
        return self.ct[places[:, 0] * N + places[:, 1]]

    def products(self, got, total1):
        summed, run, f = self.summed, self.run, Products(self.run.S, self.B, None)
        self.mask = np.zeros(f.opened.size, dtype=np.int64)
        if run.computes:
            s, hid = G("draw", run.engine_key(3), "products", 0), ~f.opened
            self.mask[hid] = s.uniform(int(hid.sum()), P)
            x = summed.reshape(-1, N)
            prod = np.concatenate([mul(x[j], x[k]) for j, k in self.B.pairs]) if run.lead else 0
            f.value = pack((prod + self.mask) % P, P)
        self.field = f
        return [f]

    def program(self, make, got, last, deal=None):
        """Rounds 4 to last. got is the reply of round 3. Step 4 of Deal travels in round 4."""
        run = self.run
        if run.new:
            for rno in range(4, last + 1):
                fields = [Field("sum", "open", run.S, None)]
                if deal:
                    fields[:0] = [Field("sum", "c9/open", run.S, [(P, layout.C9)], for_new=True), deal.listed]
                got = yield from run.round(*fields)
                if deal:
                    deal.check(got)
                deal = None
            return None
        self.multiplied(got)
        opened, hidden = got["products"]
        pairs = -self.mask % P
        if run.computes:
            pairs[self.field.hidden[run.idx]] += hidden
        self.shares, self.memo = np.concatenate([self.ct, pairs % P]), {}
        trace, history = _Trace.at(run.dg, self.B, make, opened), []
        self.log = trace.cx.log[:1]                 # each value opened from round 3 on, with its formula
        for rno in range(4, last + 1):
            trace, exprs = trace.step(rno - 4, history)
            vals = lin.evaluate(exprs, self.shares, run.lead, self.memo)
            names = ["c9/open", "open"][-len(vals):]
            fields = run.padded_sums([(n, v, n != "open") for n, v in zip(names, vals)], "prep", run.rno, run.dg)
            if deal:
                fields.insert(1, deal.listed)
            got = yield from run.round(*fields)
            history.append([got[n] for n in names])
            self.log += zip(exprs, history[-1])
            if deal:
                deal.check(got)
            deal = None
        self.memo = {}
        return trace.step(last - 3, history)[1]

    def value(self, e):
        return lin.evaluate([e], self.shares, False, self.memo)[0]

    def rows(self, rvs, ties=None):
        """Own shares of rows of one width. ties maps a slice of the masks to opened values."""
        if isinstance(rvs, block.RowSet):
            (n, w), formulas = rvs.shape, rvs.formulas
        else:
            n, w = len(rvs), rvs[0].row.k
            if not hasattr(rvs[0], "_batch") or rvs[0]._batch[0] != n:
                km = [rv.key_mask(np.arange(w)) for rv in rvs]
                rvs[0]._batch = n, [lin.concat([rv.first for rv in rvs]), lin.concat([rv.masks for rv in rvs])] + [lin.concat([k[c] for k in km]) for c in range(3)]
            formulas = rvs[0]._batch[1]
        v = lin.evaluate(formulas, self.shares, False, self.memo)
        r = Rows()
        r.key, r.m, r.prod = v[0].reshape(n, 3), v[1].reshape(n, w), np.stack(v[2:], axis=1).reshape(n, w, 3)
        r.tie = np.zeros((n, w), dtype=np.int64)
        for where, t in ties or ():
            r.tie[where] = np.reshape(t, r.tie[where].shape)
        return r

    def final_check(self, coms, everyone):
        """Five rounds: tosses 2 and 3 open, and an empty echo ends it. Returns the total of toss 2."""
        run, total, moves = self.run, {}, None
        for n in (2, 3):
            got = yield from run.round(run.toss_echo(n, run.S, run.S))
            if not run.new:
                total[n] = run.toss_total(n, run.S, coms[n], got["toss-%d" % n])
            moves = yield from run.round(*(self.commit(total.get(2)) if n == 2 else self.respond(moves, total.get(3))))
        self.check(moves)
        yield from run.round(Field("echo", "final", everyone, [(RAW, 0)], b"", run.S))
        if not run.coord:
            del run.ck["early"]
        return total.get(2)


LATTICE = False           # True: sessions run the engine of the text, False: the plain engine


def make_engine(*args, **kw):
    if LATTICE:
        from .carries import Carried
        from .lattice import Lattice
        return (Lattice if party.FORM == party.DESIGN else Carried)(*args, **kw)
    return Engine(*args, **kw)
