"""Parties for more_room_inputs.py: holders, hosts, capped signers and a coordinator that names cheaters.

An ideal engine stands for the joint computation of Moulin and Graupel. It keeps the key and the ratio of weights at which the key was made. All rows here are narrow rows of the toy.
"""
from math import exp, sqrt

from _inputs_kit import H
from _room_inputs import *
from _room_inputs_rime import holds

JOINT = {0: dict(V1=12000 ** 2, V2=3000 ** 2, lnM=1.2), 2: dict(V1=3000 ** 2, V2=3000 ** 2, lnM=1.5), 4: dict(V1=3000 ** 2, V2=3000 ** 2, lnM=1.5)}
CAPPED = {0: dict(dev=12, cap=40), 4: dict(dev=36, cap=360)}


class Engine:
    def __init__(e, net, fmt): e.net, e.k, e.ratio, e.asked, e.bits = net, Key(net), JOINT[fmt]["V1"] / JOINT[fmt]["V2"], {}, []

    def ask(e, i, S, mu, fmt):
        """Signs once all parties of S have asked for one mu and one format. The term in the square of the shift reads the stored ratio."""
        e.asked.setdefault((S, mu, fmt), set()).add(i)
        if e.asked[S, mu, fmt] != set(S):
            return True
        del e.asked[S, mu, fmt]
        r, f, rng = JOINT[fmt], NAMES[TABLE[fmt]], e.net.rng
        var = np.repeat([r["V1"], r["V2"]], [5, 6])[:, None]
        while True:
            y = np.rint(rng.normal(size=(16, 11, 256)) * np.sqrt(var)).astype(np.int64)
            for x, w1 in zip(y, V.high(image(e.k.A, y), f)):
                ct = V.challenge(mu, w1, f)
                v = mul(F.sample_in_ball(ct), e.k.s)
                e.bits.append(rng.random() < exp(min(0, -(x * v / var).sum() - ((v[:5] ** 2).sum() + e.ratio * (v[5:] ** 2).sum()) / 2 / r["V1"] - r["lnM"])))
                if e.bits[-1]:
                    h = V.make_hint(w1, moved(e.k.pk(f), x[:5] + v[:5], ct, f), f)
                    if h.max() < f.L and (not f.omega or h.sum() <= f.omega):
                        return V.sig_bytes(ct, x[:5] + v[:5], h, f)


def filed(fmt, parts): return bytes([255, fmt]) + shake(64, H(parts))


class Holder(Relier):
    """One place with its host. A description is (committee, order number, byte)."""

    def __init__(s, net, i, engine, desc=None, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.engine, s.desc, s.mark, s.share = i, engine, None, False, False
        if desc:
            s.store(desc)

    def store(s, desc):
        """The share holds the description. A small record beside it holds the key, the order number and the byte."""
        s.desc, s.key, s.pairs, s.mark, s.share = desc, s.engine.k.pk(NAMES[TABLE[desc[2]]]), ((desc[2], TABLE[desc[2]]),), True, True
        s.record = (desc[1], desc[2] if s.keeps("stored byte") else None)

    def damaged(s):
        """A restart after which share and description no longer load. The record beside them does."""
        s.desc, s.mark, s.pairs = None, False, ((s.record[1], TABLE.get(s.record[1])),)

    @step("desc", "fmt?")
    def generate(s, desc, fmt=None):
        """The description comes from the caller. The engine tests and weighs the key at the ratio that the parties give."""
        r = JOINT[desc[2] if s.keeps("byte at key generation") or fmt is None else fmt]
        s.engine.ratio = r["V1"] / r["V2"]
        s.store(desc)
        return True

    def ask(s, S, mp, fmt):
        if s.desc is None:
            raise Refused("no share")
        return s.engine.ask(s.i, S, rep(s.key, mp), fmt)

    @step("old", "new")
    def move(s, old, new):
        """An old party deals, and a new one stores. Both descriptions come from the operators."""
        s.need(one_format=old[2] == new[2])
        if s.desc is None:
            s.store(new)
        return True

    @step("S", "mp")
    def handed(s, S, mp):
        s.need(first_byte=lambda: mp[0] == s.desc[2] or s.mark and mp == filed(s.desc[2], s.desc))
        return s.ask(S, mp, s.desc[2])

    @step("S", "mu")
    def external(s, S, mu):
        """A signer on an external mu serves no key that signs key files."""
        s.need(no_external_mu=False)
        return s.engine.ask(s.i, S, mu, s.desc[2])

    @step("S", "ctx", "msg", "fmt?")
    def forms(s, S, ctx, msg, fmt=None):
        if len(ctx) > 255:
            raise Refused("context, as the base")
        return s.ask(S, framed(s.desc[2] if s.keeps("byte of a holder") or fmt is None else fmt, ctx, msg), s.desc[2])

    @step("parts", "sig", "fmt?", "numbers?")
    def file(s, parts, sig, fmt=None, numbers=None):
        """The host erases its place on a valid file of higher order."""
        if fmt is None or s.keeps("format of a key file"):
            fmt, numbers = s.desc[2] if s.desc else s.record[1], None
            if fmt is None:
                raise Refused("holds no byte")
        else:
            s.pairs = ((fmt, TABLE[fmt]),)
        s.under(filed(fmt, parts), sig, s.formats(fmt, numbers))
        if parts[1] > s.record[0]:
            s.desc, s.share = None, False
        return True


def lid(net, keys, fmt): return H("list", keys, fmt if holds(net, "byte in the list") else None)


class Capped(Party):
    """A signer with no test and a count. The others of its set are corrupt and add nothing."""

    def __init__(s, net, k, keys, fmt):
        super().__init__(net, "capped")
        s.k, s.keys, s.fmt, s.used, s.open = k, keys, fmt, 0, {}

    def byte(s, fmt): return s.fmt if s.keeps("row of a capped key") or fmt is None else fmt

    @step("name", "fmt?")
    def commit(s, name, fmt=None):
        if name != lid(s.net, s.keys, s.fmt):
            raise Refused("list, as the base")
        y, hd = np.rint(s.net.rng.normal(size=(11, 256)) * CAPPED[s.byte(fmt)]["dev"]).astype(np.int64), s.fresh()
        s.open[hd] = y
        return dict(hd=hd, w=image(s.k.A, y))

    @step("hd", "ctx", "msg", "fmt?")
    def answer(s, hd, ctx, msg, fmt=None):
        y, b = s.open.pop(hd, None), s.byte(fmt)
        if y is None or s.used >= CAPPED[b]["cap"]:
            raise Refused("count, as the base")
        s.used += 1
        f = NAMES[TABLE[b]]
        ct = V.challenge(rep(s.k.pk(f), framed(b, ctx, msg)), V.high(image(s.k.A, y), f), f)
        return dict(ct=ct, z=y[:5] + mul(F.sample_in_ball(ct), s.k.s[:5]))


class Namer(Party):
    """An honest coordinator of capped signers. It reads its bounds from its own list, and names the sender of a response that fails them."""

    def run(s, p, keys, fmt, msg):
        first = p.commit(name=lid(s.net, keys, fmt))
        out = first and p.answer(hd=first["hd"], ctx=b"", msg=msg)
        s.out = out and (V.high(first["w"], NAMES[TABLE[fmt]]), out["ct"], out["z"])
        return bool(out) and (out["z"] ** 2).sum(axis=1).max() > 1.7 * 256 * (CAPPED[fmt]["dev"] ** 2 + 49 * 20 / 3)


def mean_key(pairs):
    """Least squares for s1 from pairs of challenge and response."""
    cs, zs = np.fft.fft(np.array([c for c, _ in pairs]) * TWIST), np.fft.fft(np.array([z for _, z in pairs]) * TWIST)
    return np.rint((np.fft.ifft((cs.conj()[:, None] * zs).sum(axis=0) / (np.abs(cs) ** 2).sum(axis=0)) / TWIST).real).astype(np.int64)
