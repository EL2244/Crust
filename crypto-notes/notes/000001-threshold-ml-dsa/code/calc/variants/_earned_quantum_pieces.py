"""Parties of earned_quantum_opening.py on replicated pieces: the eight rounds of rime_capped_any_inputs.py with a padded opening."""
import _capped_any_lead as base
from _capped_any_parties import FORM, Proc, names, ring
from _capped_any_parties import World as Base
from _earned_quantum_runs import ML, Q, faulty, lone, pack, plus, seal, unpack
from _inputs_kit import H, flow, step

PADDED = "any set, padded"


class World(Base):
    def uses(n, rule, x, other=0):
        n.met.add(rule)
        return other if rule in n.drop else x


class Padded(Proc):
    def read(s, d, first):
        named, plain = s.host.named, {**d, "form": FORM}
        s.held(d["form"] == PADDED)
        s.base(H(d) == named)
        s.host.named = H(plain)
        try:
            return super().read(plain, first)
        finally:
            s.host.named = named

    @step("desc", "form?")
    def begin(s, desc, form=None):
        name, entry = Proc.begin.__wrapped__(s, desc)
        s.runs[name]["bare"] = form == "bare" and (s.corrupt or not s.keeps("form of the opening"))
        return name, entry

    def entry(s, g, body, view=None):
        """The bodies of rounds 5 and 7 are those of the padded form."""
        r, n = len(g["views"]), s.net
        if r == 5 and not g["bare"]:
            g["val"], g["sd"] = pack(g["opening"][0]), flow(32, "commit-fresh", n.uses("run in sd", g["draw"]("commit")), n.uses("name in sd", g["views"][4]))
            com, pad = seal(n, (g["did"], g["views"][4]), g["i"], g["sd"], len(g["val"]))
            body = com, plus(g["val"], faulty(n, g["i"], pad))
        elif r == 7 and not g["bare"]:
            body = g["sd"]
        return super().entry(g, body, view)

    def last(s, g, got, skip):
        if g["bare"]:
            return super().last(g, got, skip)
        sds, size, i = {j: x if isinstance(x, bytes) else x[0] for j, x in got.items()}, len(g["val"]), g["i"]
        covs = {j: x[1] if s.keeps("kept list") and not s.corrupt or isinstance(got[j], bytes) else got[j][1] for j, x in g["bound"].items()}
        s.held(all(len(sds[j]) == 32 and len(covs[j]) == size for j in got))
        seals = {j: seal(s.net, (g["did"], g["views"][4]), j, x, size) for j, x in sds.items()}
        s.need(own_opening=seals[i][0] == g["bound"][i][0], openings=all(seals[j][0] == g["bound"][j][0] for j in got if j != i))
        v = {j: unpack(plus(covs[j], seals[j][1])) for j in got}
        s.need(own_value=(v[i] == unpack(g["val"])).all(), values_below_q=all(x.max() < Q for x in v.values()))
        ops = {j: (x % Q, s.net.uses("sd in the record", sds[j], b"")) for j, x in v.items()}
        g["bound"] = {j: flow(64, "contribution", g["did"], g["views"][4], j, x) for j, x in ops.items()}      # the base reads the opened values from here on
        return super().last(g, ops, skip)


class Lead:
    """The coordinator. It relays rounds 1 to 5, and a play decides what goes on."""

    def __init__(g, n, row, C=(1, 2, 3, 4), W=None, tape=False, **more):
        g.n, g.W = n, W or base.world(n, row, C)
        if not W:
            g.W.p = {i: Padded(h) for i, h in g.W.hosts.items()}
            g.W.desc = dict(base.describe(g.W), form=PADDED)
            for i, h in g.W.hosts.items():
                h.named, h.tape = H(g.W.desc), tape and (tape == "all" or i not in C) and n.rng.bytes(32)
        g.desc, g.p, g.C, g.good = g.W.desc, g.W.p, g.W.C, g.W.good
        got = {i: base.ask(p.begin, desc=g.desc, **more) for i, p in g.p.items()}
        g.up = all(got.values())      # false if a party refuses to begin
        if not g.up:
            return
        g.run, g.entries = {i: x[0] for i, x in got.items()}, [x[1] for x in got.values()]
        g.go(4)
        x = g.state(min(g.p))
        g.name, g.R, g.size, g.list = (x["did"], x["views"][4]), ring(x["row"], x["rho"]), 23 * 1536 // 8, {i: e[0] for i, e in zip(g.p, g.entries)}

    def state(g, i): return g.p[i].runs[g.run[i]]

    def go(g, count):
        for _ in range(count):
            g.entries = [base.ask(p.go, run=g.run[i], entries=g.entries) for i, p in g.p.items()]
            if not all(x is not None for x in g.entries):
                return False
        return True

    def send(g, l, body):
        """The cheater l signs another body in this round."""
        g.entries[l - 1] = Proc.entry(g.p[l], g.state(l), body)
        return body

    def seal(g, l, sd): return seal(g.n, g.name, l, sd, g.size)
    def value(g, l, sd): return unpack(plus(g.list[l][1], g.seal(l, sd)[1]))
    def sd(g, l): return g.state(l)["sd"]
    def cover(g, l, v): return plus(pack(v % Q), g.seal(l, g.sd(l))[1])

    def aim(g):
        g.s = g.n.rng.integers(-2, 3, 2816)
        g.target = g.R.image(g.s % Q)
        return g.target

    def plant(g, seen, l=1): g.list[l] = g.send(l, (g.list[l][0], g.cover(l, g.aim() - sum(x for a, x in seen.items() if a != l))))

    def close(g, load=False, to={}):
        """True if the record of an honest party has all signatures. Cheaters sign any record. A party in to gets entries of its own."""
        out = {i: base.ask(g.p[i].go, run=g.run[i], entries=to.get(i, g.entries)) for i in g.good}
        if not all(out.values()):
            return False
        x = out[g.good[0]]
        did, _, kid = names(g.desc, x["record"], x["view"])
        out.update({l: dict(x, cert=g.n.sign(g.W.hosts[l].sk, "entry", did, kid, 8, l, b"")) for l in g.C})
        if not all(g.n.valid(vk, out[j]["cert"], "entry", did, kid, 8, j, b"") for j, (vk, _) in enumerate(g.desc["list"], 1)):
            return False
        g.k = base.made(g.W, g.desc, {i: dict(x, cert=out[i]["cert"]) for i in g.p}, load)
        return True

    def forged(g): return (g.k.t == g.target).all() and ML.stock_verify(ML.SETS[65], g.k.pk, b"", b"aim", lone(ML.SETS[65], g.R.rho, g.k.t, g.s[:1280], b"aim", g.n.rng))
