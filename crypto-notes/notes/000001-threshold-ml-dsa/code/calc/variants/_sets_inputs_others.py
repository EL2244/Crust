"""Groups, the coordinator, and the roles of rows 40 and 42 for sets_machinery_inputs.py."""
import numpy as np

from _sets_inputs_holder import *

KID, Q = b"kid", 8380417


class Group:
    """N holders, then further parties. All are given the form F. hand names the ciphertexts that the attacker breaks."""

    def __init__(g, net, N, C, F, hand=None, further=0, lack=()):
        g.net, g.F, g.f, g.all, g.holders, g.C = net, F, (N - 1) // 2 if N < 7 else 2, tuple(range(N + further)), tuple(range(N)), set(C) | set(range(N, N + further))
        net.hand = hand or net.hand
        g.p = {j: Holder(net, j, j in g.C) for j in g.all}
        g.good = [j for j in g.all if j not in g.C]
        g.ent, g.ct = {j: p.take(four=F, link=p.link) for j, p in g.p.items()}, {}
        g.ok = None not in g.ent.values()
        for j in g.all if g.ok and F[2][1] == "lasting" else ():
            g.make(j, g.ent)
        for a, b in combinations(g.all, 2) if g.ok else ():
            if {a, b} & set(F[2][3]) and (a, b) not in lack:
                g.hand_over(a, b)

    def make(g, j, ent, p=None):
        for (x, l), c in g.net.show((p or g.p[j]).lasting(keys={(x, l): ent[l]["ek"][x] for x in schemes(g.F[2]) for l in ent if l != j})).items():
            g.ct[H("ct", c)] = c
            ent[j]["cd"][x, l] = H("ct", c)

    def hand_over(g, a, b):
        x = g.p[a].draw(other=b, entry=g.ent[b])
        g.p[b].carry(other=a, entry=g.ent[a], string=x)
        if {a, b} & g.C:
            g.net.tell(x)

    def copy(g): return {j: dict(e, ek=dict(e["ek"]), cd=dict(e["cd"])) for j, e in g.ent.items()}
    def terms(g, kind="setup", lst=None, F=None, ent=None, **more):
        lst = lst or g.holders
        return dict(kind=kind, list=lst, f=g.f, four=F or g.F, digest=g.net.digest(lst, ent or g.ent), **more)

    def deal(g, kind="setup"):
        """An honest dealer of a set-up, or of pair keys alone (row 30)."""
        t, new = g.terms(kind), lambda: g.net.rng.bytes(COL[g.F[1]][0])
        k, seeds, salt = {p: new() for p in combinations(g.holders, 2)}, {U: new() for U in combinations(g.holders, g.f) if kind == "setup"}, new()
        g.net.tell(*[x for U, x in seeds.items() if g.C - set(U)], *[x for p, x in k.items() if g.C & set(p)])
        return {j: g.p[j].dealt(terms=t, salt=salt, k={sum(p) - j: x for p, x in k.items() if j in p}, seeds={U: x for U, x in seeds.items() if j not in U}, own=t, ent=g.ent)
                for j in g.holders}

    def cast(g, *real): return {j: p if j in real or j in g.C else Puppet(p) for j, p in g.p.items()}

    def drive(g, t, cast=None, ent=None, hook=lambda stage, v, m: m, upto="store"):
        """The coordinator passes all messages, and goes on with those that answer. It gives the names that were stored."""
        cast, lst, ent = cast or g.p, t["list"], {j: (ent or g.ent)[j] for j in t["list"]}
        send = lambda stage, msgs: {v: o for v, m in msgs.items() for o in [g.net.show(getattr(cast[v], stage)(**hook(stage, v, m)))] if o is not None}
        toward = lambda v: {(x, l): g.ct[d] for l in lst if l != v for (x, w), d in ent[l]["cd"].items() if w == v}
        out = send("join", {v: dict(terms=t, ent=ent) for v in lst}) if t["kind"] == "joined" else send("start", {v: dict(terms=t, ent=ent, cts=toward(v)) for v in lst})
        out = send("named", {v: dict(salts={j: out.get(j, b"") for j in lst}) for v in out})
        if t["kind"] != "joined":
            out = send("one", {v: dict(cts={(x, j): c for j in out for (x, w), c in out[j]["cts"].items() if w == v}, digs={j: out[j]["digs"] for j in out if j != v},
                                       sigs={j: out[j]["sig"] for j in out if j != v}) for v in out})
        for stage in ["two"] * (t["four"][2][0] and t["kind"] != "joined") + ["echo"] * (t["kind"] != "pairs") + ["store"]:
            if stage == upto != "store":
                return {}
            out = send(stage, {v: dict(parts={j: out[j][v] for j in out if j != v}) for v in out})
        return out

    def key(g, names, F=None, lists=(), numbers=4):
        """Each holder that stored takes a profile that names F, and asks to admit the set-up for this key."""
        take = lambda j: g.p[j].profile(kid=KID, four=F or g.F, numbers=numbers, digests={g.net.digest(l, g.ent) for l in lists or [g.holders]})
        return {j for j, name in names.items() if take(j) and g.p[j].admit(kid=KID, name=name)}

    def ends(g, F=None):
        """The pair keys that show at an honest end toward an honest holder, formed in a run of the form that the holders were given, or else of the form F."""
        known = g.net.close()
        return {k for s, l, k, run in g.net.formed if not s.corrupt and l in g.good and run == (F or g.F) and k in known}

    def kept(g, keys):
        """One of these keys lies in the store of an honest holder, so its run passed the echo there."""
        return any(k in keys for j in g.good for su in getattr(g.p[j], "old", g.p[j].disk)["stored"].values() for k in su["k"].values())

    def falls(g):
        """All seeds of an honest holder show, in a set-up that it admitted. With f stores this gives the key. On ML-DSA-87 a search gives each key under 32 bytes."""
        stores = [D["stored"][name]["seeds"].values() for j in g.good for D in [getattr(g.p[j], "old", g.p[j].disk)] for _, name in D["admitted"]]
        g.net.tell(*[k for s in stores for k in s if g.F[0] == 87 and len(k) < 32])
        return any(set(s) <= g.net.close() for s in stores)


CAP = 8


class Claimer(Party):
    """One process on the disk of a holder (row 40). With crash set it dies once the claim has left."""

    def __init__(s, net, disk, crash=False):
        super().__init__(net, "claimer")
        if not disk:
            disk |= dict(sk=s.fresh(), count=0)                                  # row 3
        s.disk, s.crash, s.at = disk if s.keeps("count on disk") else dict(count=0, sk=disk["sk"]), crash, disk.get("count")

    @step("question")
    def claim(s, question):
        count = s.disk.get("count") if s.keeps("count read in the act") else s.at
        s.need(count_held=count is not None, cap=(count or 0) < CAP)
        if s.keeps("count raised first") or not s.crash:
            s.disk["count"] = s.at = (count or 0) + 1
        return s.net.sign(s.disk["sk"], "frazil/claim", question)


KEPT = ("yedoma/claim", "serac/claim", "frazil/claim", "seed-engine/", "frazil-robust/", "pingo", "gyre", "rime/keygen", "flurry/", "nilas")


class Approver(Party):
    """Row 42. Its application approves each opaque string, and the group then signs under its key."""

    def __init__(s, net, kept=KEPT):
        super().__init__(net, "approver")
        (s.sk, s.vk), s.kept = net.pair("sig"), s.profile(kept=kept)

    @step("kept")
    def profile(s, kept):                                                        # rows 1 and 2
        s.need(list_of_the_profile=set(KEPT) <= set(kept))
        return kept

    def free(s, context): return not any(context.startswith(p) if s.keeps("prefixes") else context == p for p in s.kept)

    @step("context", "message")
    def pair(s, context, message):
        if s.kept is None:
            raise Refused("no profile")
        s.need(context=lambda: s.free(context))
        return s.net.sign(s.sk, context, *message)

    @step("whole")
    def formatted(s, whole):
        if s.keeps("context read from M'"):
            s.need(context=lambda: s.free(whole[0]))
        return s.net.sign(s.sk, *whole)
