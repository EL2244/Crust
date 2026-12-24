"""Machines for second_nunatak_inputs.py: the machines of the refresh toy with words, gate keys and the tests at a store (Table 10a of proofs/second-committees.md)."""
from _nunatak_refresh import *

COUNTED = {"word list", "word sid", "word number", "own memory", "gate fresh", "gate apart", "job", "own pair", "own gate", "gate in digest", "stored source", "gate formed", "newcomer mute",
           "gate names h", "gate number", "gate old", "gate other", "gate not v", "gate keys stored", "gate new", "source hash", "gate both", "gate goes stored",
           "gate goes waiting", "empty goes", "n birth", "n store", "n alone", "n trigger", "none noted", "keep clears", "gate signs"}
gates = lambda d: tuple(g for _, g in d["pairs"]) if d["kind"] == "list" else d["gates"]
links = lambda d: tuple(k for k, _ in d["pairs"]) if d["kind"] == "list" else d["keys"]
dsc = lambda d: H("description", d)


class Land(World):
    """The log serves the judge alone. With spec set, the keys of a list last, and a generation or import makes no test of (n) or on noted orders.
    With duty set, a generation or import keeps no second share under the hash of one public key. The specification asks this of a caller, but for handings of the same owner, which no play uses.
    With lasting set, the judge counts a place for as long as its gate key is left on the machine."""

    duty = lasting = False

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.spec, n.drawn, n.seen, n.descs, n.approved, n.stores, n.joins, n.words, n.keys = False, {}, {}, {}, [], [], [], [], []


class Gate(Host):
    def keeps(s, rule): return super().keeps(rule) if rule in COUNTED else not s.corrupt
    def forms(s, rule): return super().forms(rule) if rule in COUNTED else True
    def under(s, tr, but=None): return [p for p in s.disk["places"].values() if p is not but and s.keyof(p) == tr]

    def read(s):
        for p in s.disk["places"].values():
            if p.get("sk") or p.get("gk") or p.get("share"):
                s.net.seen.setdefault(p["vk"], not p.get("share"))
        for vk, gvk in s.net.drawn.items():
            if s.net.lasting and s.net.sks.get(gvk) in s.disk["left"]:
                s.net.seen.setdefault(vk, False)
        s.bare()
        x = Gate(s.net, s.name, True, s.id)
        x.disk, x.mem = copy.deepcopy(s.disk), copy.deepcopy(s.mem)
        return x

    def erase(s, at):
        p = s.disk["places"][at]
        if not s.keeps("gate goes stored" if p.get("share") else "gate goes waiting"):
            s.disk["left"].append(p["gk"])
        super().erase(at)

    def draw(s):
        """The two keys of a new place."""
        n, sk = s.net, s.fresh()
        gk = s.fresh() if s.corrupt or s.keeps("gate fresh") else n.F(s.id, "gate", n.keyed("sig", sk))
        if not s.corrupt and not s.keeps("gate apart"):
            sk = n.F(gk, "link")
        k = dict(sk=sk, vk=n.keyed("sig", sk), gk=gk, gvk=n.keyed("sig", gk))
        n.drawn[k["vk"]] = None if s.corrupt else k["gvk"]
        return k

    # A first committee. The rounds after the run digest are ideal.
    @act("job")
    def born(s, job):
        k = s.draw()
        s.disk["places"][k["vk"]] = dict(k, at=k["vk"], job=job, tr=None, order=0, srcorder=-1, deadline=None, desc=None)
        s.out(kind="key", vk=k["vk"], gvk=k["gvk"])

    @act("at", "pairs")
    def lists(s, at, pairs):
        p, ks = s.place(at), [k for k, _ in pairs]
        if p["desc"] or len(pairs) != 3 or ks.count(p["vk"]) != 1:
            raise Refused("base")
        s.need(own_pair=pairs[ks.index(p["vk"])][1] == p["gvk"])
        p.update(num=ks.index(p["vk"]), desc=dict(kind="list", job=p["job"], pairs=tuple(pairs)))
        p["dh"] = dsc(p["desc"])
        s.net.descs[p["dh"]] = p["desc"]

    @act("at", "job")
    def hello(s, at, job):
        p = s.place(at)
        if not p["desc"] or not p["sk"] or p.get("share"):
            raise Refused("base")
        s.need(job=job == p["job"])
        x = H(s.fresh())
        s.ram(at).setdefault("gen", {})[x] = dict(job=job)
        s.out(kind="string", x=x)

    def digest(s, d, job, strings): return H("run", job == "generation", d["pairs"] if s.forms("gate in digest") else links(d), strings)

    @act("at", "strings")
    def bind(s, at, strings):
        p = s.place(at)
        r = s.ram(at).get("gen", {}).get(strings[p["num"]])
        if not r or "rd" in r:
            raise Refused("base")
        r["rd"] = s.digest(p["desc"], r["job"], strings)
        s.out(kind="bound", sig=s.net.sign(p["sk"], "bound", p["num"], r["rd"]))

    @act("at", "strings", "sigs", "share")
    def finish(s, at, strings, sigs, share):
        p = s.place(at)
        r, i, tr = s.ram(at).get("gen", {}).get(strings[p["num"]]), p["num"], H("tr", share["pk"])
        if not r or "rd" not in r or share["num"] != i or not s.corrupt and not all(s.net.valid(links(p["desc"])[j], sigs[j], "bound", j, r["rd"]) for j in others(i)):
            raise Refused("base")
        sid = H("sid", r["job"] == "generation", strings)
        beside = [q for q in s.under(tr) if not q.get("lost")]
        if s.net.duty and not s.corrupt and any(q.get("share") for q in beside):
            raise Refused("second share")
        if s.net.spec:
            del s.ram(at)["gen"][strings[i]]
            p = dict(p)
        else:
            s.need(n_alone=not beside, n_trigger=all(t != tr for t, _, _ in s.disk["trig"]))
            r["job"] == "generation" and s.need(none_noted=tr not in s.disk.get("noted", {}))
            s.disk["places"].pop(at), s.mem.pop(at)
            s.disk.setdefault("noted", {}).setdefault(tr, 0)
        new = sid if sid not in s.disk["places"] else (sid, at)
        if s.keeps("keep clears"):
            s.mem.pop(new, None)
            [s.erase(q["at"]) for q in list(s.disk["places"].values()) if q.get("old") == new]
        s.disk["places"][new] = dict(p, at=new, tr=tr, sid=sid, share=share, ack=True, sk=None)
        s.corrupt or s.net.stores.append((p["vk"], p["dh"], sid))
        s.out(kind="kept", at=new, sid=sid)

    # A move.
    @act(*DATA)
    def birth(s, **d):
        tr, num, old = d["tr"], d["machines"].index(s.name), None
        s.need(list_shape=d["machines"].count(s.name) == 1 and d["v"] in (None, 0, 1, 2), order_above=d["order"] > s.disk.get("noted", {}).get(tr, -1), source_below_trigger=all(t != tr or d["srcorder"] >= o for t, o, _ in s.disk["trig"]))
        if num != d["v"]:
            old = next((p for p in s.disk["places"].values() if p.get("share") and (p["sid"], p["num"]) == (d["src"], num)), None)
            if not old:
                raise Refused("no such share")
            s.need(own_tr=tr == H("tr", old["share"]["pk"]), source_order=d["srcorder"] == old["order"])
        else:
            s.need(n_birth=not any(p.get("share") for p in s.under(tr)))
        s.note(tr, d["order"])
        for p in s.under(tr):
            if not s.stored(p) and not s.corrupt:
                s.erase(p["at"])
        k = s.draw()
        s.disk["places"][k["vk"]] = dict(d, **k, at=k["vk"], num=num, old=old and old["at"], desc=None)
        if old and d["v"] is not None:
            bars = s.disk.setdefault("bars", {})
            bars[old["at"]] = bars.get(old["at"], ()) + (d["v"],)
        s.point("birth")
        s.out(kind="key", vk=k["vk"], gvk=k["gvk"])

    def said(s, h, num): return ("gate", h if s.forms("gate names h") else 0, num if s.forms("gate number") else 0)

    @act("at", "desc")
    def take(s, at, desc):
        p = s.place(at)
        i, old = p["num"], p["old"] and s.place(p["old"])
        s.need(one_description=p["desc"] is None, own_key=desc["keys"][i] == p["vk"], birth_data=desc["kind"] == "move" and all(desc[k] == p[k] for k in DATA), distinct_keys=len(set(desc["keys"])) == 3,
               own_gate=desc["gates"][i] == p["gvk"])
        old and s.need(stored_source=desc["source"] == old["dh"])
        p.update(desc=desc, dh=dsc(desc))
        s.net.descs[p["dh"]] = desc
        if old and not s.corrupt:
            s.net.approved.append((old["vk"], old["sid"], p["dh"]))
        signer = old or not s.keeps("newcomer mute") and s.named(p["src"])
        if signer:
            said = s.said(p["dh"], signer["num"])
            p["approval"] = (signer["num"], s.net.sign(signer["gk"], *said) if s.forms("gate signs") else {J: H("tag", k, said) for J, k in signer["share"]["K"].items()})
        s.point("take")
        s.tell(p)

    def tell(s, p): p.get("approval") and s.out(kind="approval", dh=p["dh"], frm=p["approval"][0], sig=p["approval"][1])

    @act("at", "h?")
    def give(s, at, h=None):
        p = s.place(at)
        if h and not s.keeps("gate formed") and p.get("share"):
            return s.out(kind="approval", dh=h, frm=p["num"], sig=s.net.sign(p["gk"], *s.said(h, p["num"])))
        s.tell(p)

    @act("at", "run", "sigs", "src?")
    def start(s, at, run, sigs, src=None):
        p, n = s.place(at), s.net
        if not p["desc"] or not p["sk"]:
            raise Refused("no link key")
        i, v, good = p["num"], p["v"], lambda ks: all(j in range(3) and n.valid(ks[j], x, *s.said(p["dh"], j)) for j, x in sigs)
        if s.corrupt:
            pass
        elif p["old"]:
            ks = gates(s.place(p["old"])["desc"])
            if not s.keeps("gate keys stored"):
                if src and dsc(src) != p["desc"]["source"]:
                    raise Refused("source hash")
                ks = gates(src or p["desc"])
            if len(sigs) != 1:
                raise Refused("fields")
            if not s.forms("gate signs"):      # a tag under the pair key of the source in place of the signature; a newcomer has no such key and makes no test of the gate
                K = s.place(p["old"])["share"]["K"]
                good = lambda _: all(isinstance(x, dict) and 3 - i - j in K and x.get(3 - i - j) == H("tag", K[3 - i - j], s.said(p["dh"], j)) for j, x in sigs)
            s.need(gate_other=sigs[0][0] != i, gate_not_v=sigs[0][0] != v, gate_old=good(ks))
        elif s.forms("gate signs"):
            if not src:
                raise Refused("fields")
            s.need(source_hash=dsc(src) == p["desc"]["source"], gate_both=sorted(j for j, _ in sigs) == others(v), gate_new=good(gates(src)))
        Host.start.__wrapped__.__wrapped__(s, at, run)
        s.corrupt or n.joins.append((p["dh"], [K.agreed(p["dh"]) for K in n.keys]))

    def store(s, p, r, h):
        p["old"] or s.need(n_store=not s.under(p["tr"], p))
        try:
            super().store(p, r, h)
        finally:
            if p.get("share") and not s.corrupt:
                s.net.stores.append((p["vk"], p["dh"], p["sid"]))

    # Words.
    @act("msg", "tr", "dh", "sid", "num")
    def word(s, msg, tr, dh, sid, num):
        """A host that drops both list and name finds the share by the hash of the public key."""
        s.corrupt or s.net.words.append((msg, dh, sid, num))
        by = [(k, x) for rule, k, x in (("word list", "dh", dh), ("word sid", "sid", sid), ("word number", "num", num)) if s.forms(rule)]
        ps = [p for p in s.disk["places"].values() if p.get("share") and all(p[k] == x for k, x in by) and ({"dh", "sid"} & dict(by).keys() or s.keyof(p) == tr)]
        if not ps:
            raise Refused("word list")
        for p in ps:
            s.ram(p["at"])["words"].append(msg)
            s.ram(p["at"])["approvals"].append(dict(p["share"]["K"]))

    def consent(s, sid, msg):
        """For honest runs: a caller whose record of the share is true."""
        p = s.named(sid)
        return p and s.word(msg=msg, tr=s.keyof(p), dh=p["dh"], sid=sid, num=p["num"])
