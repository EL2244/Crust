"""The coordinator of seed_dealt_inputs.py. It adds and forwards messages, and a play may change each of them on the way."""
from functools import reduce

from _dealt_inputs_batch import ZERO
from _dealt_inputs_keys import Dealer, name_of, profile
from _dealt_inputs_plan import Plan
from _dealt_inputs_rounds import Signer, public
from _dealt_inputs_values import P, at
from _inputs_kit import xor


class Scene:
    """N holders, of which those in C are corrupt, with a profile that each caller sets."""

    def __init__(s, net, N=4, f=1, g=2, C=(), forms=True, extra=0, **more):
        net.forms_on, s.net, s.C = forms, net, tuple(C)
        s.all = [Signer(net, "p%d" % j, j in C or j >= N) for j in range(N + extra)]
        s.P, s.good = s.all[:N], [j for j in range(N) if j not in C]
        s.pr = profile([p.pk for p in s.P], f, g, **more)
        s.took = all([p.take(s.pr) for p in s.P])

    def run(s, who=None):
        who = who or s.P
        keys = tuple(p.pk for p in who)
        salts = [p.run_salt(members=keys) for p in who]
        return one([p.run(members=keys, salts=salts) for p in who])

    def setup(s, run, who=None, pr=None, mend=lambda step, j, m: m, origin="own", **told):
        who, pr = who or s.P, pr or s.pr
        for p in who:
            p.named[run] = origin
        req = dict(dict(pr=pr, holders=tuple(p.pk for p in who), f=pr["f"], g=pr["g"], run=run), **told)
        req.setdefault("salts", [p.setup_salt(pr=pr, run=run) for p in who] if "salts" not in told else None)
        s.setup_req = req
        a = [p.setup_join(**mend("join", j, req)) for j, p in enumerate(who)]
        s.echo = b = [p.setup_keys(sent=mend("keys", j, {G: x for m in a if m for (G, v), x in m["sent"].items() if v == j})) for j, p in enumerate(who)]
        s.names = [p.setup_store(macs=mend("macs", j, {l: m[j] for l, m in enumerate(b) if m and j in m})) for j, p in enumerate(who)]
        return one(s.names)

    def supply(s):
        """A run for pair keys and, at g > 2, a set-up of groups."""
        run = s.run()
        return run if s.pr["g"] == 2 or not run else s.setup(run)

    def admit(s, use, name, origin="own", who=None, run=None):
        for p in who or s.all:
            p.admit(use, name, origin, s.pr, run)

    def keygen(s, setup, **k):
        s.admit(name_of(s.pr), setup)
        kid = one(list(s.batch(name_of(s.pr), setup, dict(kind="key"), **k).values()))
        s.admit(kid, setup)
        return kid

    def dealt(s, setup, origin="own"):
        d = Dealer(s.net, "true")
        s.secret, strings = d.key(s.pr, setup, s.C)
        for p, m in zip(s.P, strings):
            p.dealers.append(d.id)
            p.take_key(**m)
        s.admit(s.secret["kid"], setup, origin)
        return s.secret["kid"]

    def ready(s):
        """Keys of the supply and a dealt key, or nothing if a holder has refused."""
        s.name = s.took and s.supply()
        s.kid = s.name and s.dealt(s.name)
        return s.kid

    def value(s, pts): return at(0, {j: pts[j] for j in list(pts)[:s.pr["f"] + 1]})
    def lasting(s, kid, name="s2"): return s.value({j: s.P[j].keys[kid]["points"][name] for j in s.good if kid in s.P[j].keys})
    def item(s, rid, k): return {j: s.P[j].items[rid, k]["point"] for j in s.good if (rid, k) in s.P[j].items}

    def batch(s, kid, setup, prog, preps=None, outs=(), carried=(), g=None, pr=None, salts=None, mend=lambda r, v, m, got: m, said=lambda r, j, m: m, ask=lambda j, q: q, until=99):
        """Gives what each target returns at its pass. mend changes a reply, said a message, and ask a request."""
        pr, preps = pr or s.pr, list(range(len(s.P))) if preps is None else list(preps)
        who = sorted(set(preps + list(outs)))
        req = dict(kid=kid, setup=setup, g=g or pr["g"], preps=preps, outs=list(outs), prog=prog, carried=list(carried))
        if salts is None:
            drawn = {j: s.all[j].salt(kid=kid, setup=setup) for j in who}
            salts = [drawn[j] for j in sorted(preps + list(outs))]
        s.req = req = dict(req, salts=salts)
        s.pl = pl = Plan(s.net, pr, req)
        got = {j: s.all[j].request(**ask(j, req)) for j in who}
        s.rid = {j: s.all[j].batch["rid"] if got[j] else None for j in who}
        s.log, s.b = {}, {j: s.all[j].batch for j in who if got[j]}
        s.held = req, pl, s.rid, s.b, who, got
        return s.rounds(s.held, mend, said, until)

    def rounds(s, held, mend=lambda r, v, m, got: m, said=lambda r, j, m: m, until=99):
        """The rounds of a batch whose request has been answered. With until = 0 it waits, and s.held takes it up later."""
        s.req, s.pl, s.rid, s.b, who, got = held
        pl = s.pl
        for r in range(1, min(pl.last + 2, until) + 1):
            s.log[r] = got = {j: said(r, j, m) for j, m in got.items() if m}
            if all(s.all[j].corrupt for j in got):
                return {}
            got = {v: s.send(r, v, mend(r, v, s.reply(pl, r, v, got), got)) for v in who}
        return {j: x for j, x in got.items() if x}

    def send(s, r, v, m):
        if m is None:
            return None
        for name, x in m.pop("private", {}).items():
            s.all[v].private(rid=s.rid[v], name=name, value=x)
        return s.all[v].reply(rid=s.rid[v], r=r, **m)

    def reply(s, pl, r, v, got):
        total = lambda name: sum(m["sums"].get(name, 0) for m in got.values()) % P
        lists = {k: x for m in got.values() for k, x in m["pub"].items()}
        m = dict(pub={k: lists[k] if k in lists else () if k[:4] == "skip" else total(k) for k in public(pl, r)} if r <= pl.last else {}, mac=reduce(xor, (x["mac"][v] for x in got.values() if v in x["mac"]), ZERO))
        m["private"] = {x["name"]: total(x["name"]) for x in pl.places.get(r, ()) if x["to"] == v}
        points = {j: x["points"] for j, x in got.items() if "points" in x}
        if "y" in m["pub"]:
            m["pub"]["y"] = points
        if r == pl.last + 2:
            m["points"] = points
        if r == 1:
            cut = lambda src: sum(a * (w := pl.wedge(p, t, src[2] is None)).cut(v, w.polys[c], got[p]["lists"][src[1], t]) for p, t, c, a in src[3] if p != v and p in got) % P
            m["slices"] = {x[0]: cut(x) for x in pl.sources() if pl.reads(v, x)}
            m["seed"] = got.get(pl.maker, {}).get("seeds", {}).get(v) if pl.uses_set else None
        return m

    def sign(s, a, message, who=None, rid=None, shift=0, mend=lambda step, v, m: m):
        """One opening after the message. Gives the values that signers take as true."""
        who, rid = who or s.req["preps"], rid or s.rid
        got = {j: m for j in who if (m := s.all[j].open(rid=rid[j], a=a, message=mend("message", j, message)))}
        s.psi = sum(m["psi"] for m in got.values()) % P
        got = {v: m for v in got if (m := s.all[v].told(rid=rid[v], a=a, psi=mend("psi", v, (s.psi + shift) % P), tag=mend("tag", v, sum(x["tags"].get(v, 0) for x in got.values()) % P)))}
        if any("true" in m for m in got.values()):
            return {v: m["true"] for v, m in got.items()}
        got = {v: m for v in got if (m := s.all[v].bare(rid=rid[v], a=a, macs=mend("view", v, {j: x[v] for j, x in got.items() if j != v})))}
        pts = {j: m["point"] for j, m in got.items()}
        got = {v: s.all[v].check(rid=rid[v], a=a, **mend("points", v, dict(points=pts, macs={j: x["macs"][v] for j, x in got.items() if j != v}))) for v in got if set(pts) == set(who)}
        return {v: m["true"] for v, m in got.items() if m}


def one(xs): return xs[0] if xs and all(x == xs[0] for x in xs) else None
