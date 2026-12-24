"""Hosts of Graupel for second_hosts_inputs.py. They take words and messages and make the tests of Table 4a in proofs/second-committees.md."""
from _second_parts import *

kid_of = lambda gk: H("key", gk)      # gk = (handle, T, N, pk, table)
com_of = lambda c: H("committee", c)      # c = dict(T, order, keys)
lohi = lambda a, b: (min(a, b), max(a, b))


class Host(Machine):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk.update(places={}, records={}, approvals={}, files=[], links={}, spent=[])
        s.far, s.voice = net.pair("sig")      # the channel of the operators, whose key lies off the machine
        s.keeps("voice apart") or s.disk["left"].append(s.far)
        s.restart()

    def restart(s):
        s.mem = {"batches": {}, "runs": {}, "links": {}, "holders": {}}
        if not s.keeps("approvals stay"):
            every = [(k[0], a) for k, v in s.disk["approvals"].items() for a in v]
            s.disk["approvals"] = {k: [a for kid, a in every if kid == k[0]] for k in s.disk["records"]}
        s.settle()

    @act("kind", "order", "key")
    def draw(s, kind, order, key):
        """Kind, order and, for a resharing, the key are written as the binding of the place."""
        s.base(not key or s.above(*key, order))
        dk = s.fresh() if s.keeps("fresh place keys") else s.net.F(s.disk["id"], "kem", len(s.net.box))
        ek = s.net.keyed("kem", dk)
        s.disk["places"][ek] = dict(dk=dk, ek=ek, com=None, told=None, order=order, kind=kind if s.keeps("kind at draw") else None, key=key if s.keeps("key at draw") else None)
        s.out(ek=ek)

    @act("com", "number")
    def accept(s, com, number):
        ek = com["keys"][number - 1] if 1 <= number <= len(com["keys"]) else None
        s.base(ek in s.disk["places"] and len(set(com["keys"])) == len(com["keys"]))
        p = s.disk["places"][ek]
        s.base(com["order"] == p["order"])
        s.need(one_list=p["com"] in (None, com))
        if p["com"] not in (None, com):
            p = s.disk["places"][ek, com_of(com)] = dict(p, told=None)
        p.update(com=com, number=number)

    def place(s, com, number): return next((p for p in s.disk["places"].values() if p["com"] and (com_of(p["com"]), p["number"]) == (com, number)), None)

    def link(s, dealer, com, number):
        """An ideal exchange with an authentic dealer gives both ends a key. It names committee and number. With lasting set, the key lies on disk and serves one record."""
        p = com and s.place(com, number)
        if com and not p and s.keeps("link needs place") or p and p["kind"] not in (None, "dealing") and not s.corrupt:
            return
        if p and p.get("dealer") != dealer.name and s.keeps("named dealer"):      # the operator opens a link at a place only to the dealer that it named for the committee
            return
        links, at = (s.disk if s.net.lasting else s.mem)["links"], (dealer.name, com, number) if s.net.lasting else dealer.name
        if at in links and not s.net.lasting:
            old = links.pop(at)
            s.keeps("old link ends") or s.disk["spent"].append(old)
        key = links.setdefault(at, dict(key=s.net.rng.bytes(32), at=(com, number)))["key"]
        (s.corrupt or dealer.corrupt) and s.net.tell(key)
        return key

    def drawn(s, com, number):
        """The public half of a key that the host drew for links at this place. It goes with the place."""
        p = s.place(com, number)
        return p and H(p.setdefault("link", s.fresh()))

    def lapse(s):
        """The set time of each link has come. It ends keys in memory, and keys on disk on which no record stands."""
        if s.keeps("set time"):
            s.mem["links"], s.disk["spent"] = {}, []
            s.disk["links"] = {d: x for d, x in s.disk["links"].items() if "stored" in x and any(k[1:] == x["at"][::-1] for k in s.disk["records"])}

    def above(s, pk, table, order): return all((f["gk"][3:], f["order"] <= order) != ((pk, table), False) for f in s.disk["files"])

    def write(s, gk, number, share, pairs, com, order, holders):
        """A record stands under its name, number and committee, with its approvals and batches. A write over a standing record removes it. With filed_by_place set, each record at the place is such a record."""
        at, records = (kid_of(gk), number, com), s.disk["records"]
        s.base(s.above(gk[3], gk[4], order))
        s.need(one_share=not com or all(k[1:] != at[1:] for k in records), one_record=all(k[:2] != at[:2] for k in records))
        [s.remove(k) for k in list(records) if k == at or s.net.filed_by_place and com and k[1:] == at[1:]]
        if s.keeps("write clears"):
            left = {at, *s.disk["approvals"], *(k[0] for k in s.mem["batches"]), *((x["req"][0], k[1], x["req"][1]) for k, x in s.mem["runs"].items())}
            [s.clear(k, lambda rule: True) for k in left if k[:2] == at[:2] and k not in records]
        if com and s.keeps("place clears"):
            s.mem["runs"] = {k: x for k, x in s.mem["runs"].items() if k[1] > 128 or x["p"] is not s.place(com, number)}
        if s.net.sweeps:      # a host whose write also ends the link key that a lost record has left on disk at this place
            s.disk["links"] = {d: x for d, x in s.disk["links"].items() if x["at"] != (com, number) or "stored" not in x}
        s.disk["records"][at] = dict(gk=gk, number=number, share=share, pairs=pairs, com=com, order=order)
        (s.disk["records"][at] if s.keeps("holders stored") else s.mem["holders"].setdefault(at, {}))["holders"] = holders

    @act("dealer", "gk", "number", "com", "order", "names", "cells", "tag")
    def take(s, dealer, gk, number, com, order, names, cells, tag):
        link = s.disk["links"].get((dealer, com, number)) if s.net.lasting else s.mem["links"].pop(dealer, None)
        if link and not s.net.lasting and not s.keeps("link key goes"):
            s.disk["spent"].append(link)
        key = link and link["key"]
        s.base(key and tag == H(key, gk, number, com, order, names, cells) and len(cells) == gk[2] + 1 and link["at"] == (com, number))
        if s.net.lasting and link.get("stored") == tag and (kid_of(gk), number, com) in s.disk["records"]:
            return s.out(stored=kid_of(gk))      # an equal record changes nothing
        s.net.lasting and s.disk["links"].pop((dealer, com, number))      # a refusal ends the key, and a store keeps it
        p = com and s.place(com, number)
        s.base((p or not com) and (com or 0 < number <= len(names)) and (not p or p["kind"] in (None, "dealing")))
        s.need(dealt_form=gk[0] == gk[4] and order == 0, not_told=not (p and p["told"]), sizes=not p or gk[1:3] + (order,) == (p["com"]["T"], len(p["com"]["keys"]), p["com"]["order"]),
               own_name=com or names[number - 1] == s.name, bound=not p or p.get("bound") in (None, gk[3:]))
        p and p.update(bound=gk[3:])
        body = s.net.pad(key, cells, gk, number, off=True)
        s.write(gk, number, body[0], dict(enumerate(body[1:], 1)), com, order, dict(com=com) if com else dict(com=None, dealer=dealer, names=names))
        s.net.lasting and s.disk["links"].update({(dealer, com, number): dict(link, stored=tag)})
        s.out(stored=kid_of(gk))

    @act("kid", "number", "holders", "S", "msg")
    def approve(s, kid, number, holders, S, msg):
        s.corrupt or s.net.words.append(("approve", s.name, holders, msg))
        fit, why, want = [], ["base"], dict(holders, number=number)
        for at, r in s.disk["records"].items():
            own = dict(s.holders(at) or holders, number=at[1])      # the holders of the word serve only if the refusal below is dropped
            bad = ["approval " + f for f in ("number", "com", "dealer", "names") if own.get(f) != want.get(f) and s.keeps("approval " + f)]
            bad += ["holders held"] * (not s.holders(at) and s.keeps("holders held"))
            if at[0] == kid:
                why += bad
                bad or fit.append(at)
        if not fit:
            raise Refused(why[-1])
        for at in fit:
            s.disk["approvals"].setdefault(at, []).append((S, msg))

    def holders(s, at):
        """The hash of a committee stands in the record itself."""
        r = s.record(at)
        return r.get("holders") or s.mem["holders"].get(at, {}).get("holders") or r["com"] and dict(com=r["com"])

    def record(s, at):
        if at not in s.disk["records"]:
            raise Refused("base")
        return s.disk["records"][at]

    @act("at", "kid", "S")
    def prepare(s, at, kid, S):
        r = s.record(at)
        s.base(kid == at[0] and rising(S) and len(S) >= r["gk"][1] and r["number"] in S)
        s.base(s.holders(at) or not s.keeps("holders stored"))      # a load tests the checksum on stored holders
        s.mem["coin"] = (at, S, H(s.fresh()))
        s.out(cm=s.mem["coin"][2])

    @act("at", "cms")
    def close(s, at, cms):
        got, S, cm = s.mem.pop("coin", (None,) * 3)
        s.base(got == at and cms[S.index(s.record(at)["number"])] == cm)
        s.mem["batches"][at if s.keeps("batch record") else at[0], H(at[0], S, cms)] = (S, at[1])

    @act("at", "bid", "msg")
    def open(s, at, bid, msg):
        """The first round of a session, which tests the approval."""
        r, batches = s.record(at), s.mem["batches"]
        key = (at if s.keeps("batch record") else at[0], bid)
        s.base(key in batches and r["number"] in batches[key][0])
        s.base(msg == ("file", r["order"], r["com"], r["gk"]) if msg[0] == "file" else (batches[key][0], msg) in s.disk["approvals"].get(at, []))
        batches[key + ("open",)] = (*batches.pop(key), msg)

    @act("at", "bid")
    def sign(s, at, bid):
        """The other two rounds. The commitments of a batch name the number under which it was made, and C9 tests them at the number that answers."""
        r, n = s.record(at), s.net
        S, made, msg = s.mem["batches"].pop((at if s.keeps("batch record") else at[0], bid, "open"), ((), None, None))
        s.base(r["number"] in S and r["number"] == made)
        i, view = r["number"], H(bid, msg)
        pads = sum((n.stream(r["pairs"][j], 1, "pad", lohi(i, j), view)[0] * (1 if i < j else -1) for j in S if j != i), Lin())
        n.parts.setdefault((msg, bid), []).append(r["share"] * lag(S, i) + pads)
        s.out(sent=i)

    @act("report")
    def file(s, report):
        _, order, com, gk = report
        s.base(s.net.signs(report))
        s.disk["files"].append(dict(order=order, gk=gk))
        s.settle()

    def settle(s):
        """Step 3 on old shares. A place with no share is of the key in its binding, or of the key that it was told."""
        if s.corrupt:
            return
        places, held = list(s.disk["places"].values()), {(r["com"], r["number"]) for r in s.disk["records"].values()}
        line = lambda p: (com_of(p["com"]), p["number"]) if p["com"] else None
        key = lambda p: p["key"] or p["told"] or p.get("bound")
        old = [at for at, r in s.disk["records"].items() if r["com"] and not s.above(*r["gk"][3:], r["order"])]
        gone = [p for p in places if line(p) in {(s.disk["records"][at]["com"], at[1]) for at in old}]
        if s.keeps("empty places go"):
            gone += [p for p in places if line(p) not in held and key(p) and not s.above(*key(p), p["order"])]
        if s.keeps("no copy stays"):
            gone += [p for p in places if p["ek"] in {x["ek"] for x in gone}]
        left = lambda p: all(p is not x for x in gone)
        [s.remove(at) for at in old]
        s.disk["places"] = {k: p for k, p in s.disk["places"].items() if left(p)}
        s.mem["runs"] = {k: x for k, x in s.mem["runs"].items() if left(x["p"])}
        if s.keeps("link ends with place"):
            ended = {line(p) for p in gone}
            for where in (s.mem, s.disk):
                where["links"] = {d: x for d, x in where["links"].items() if x["at"] not in ended}
            s.disk["spent"] = [x for x in s.disk["spent"] if x["at"] not in ended]

    def remove(s, at):
        r = s.disk["records"].pop(at)
        if s.keeps("link ends with share"):
            s.disk["links"] = {d: x for d, x in s.disk["links"].items() if x["at"] != (r["com"], at[1]) or "stored" not in x}
        s.clear(at, s.keeps)

    def clear(s, at, keeps):
        keeps("approval goes") and s.disk["approvals"].pop(at, None)
        if keeps("batch goes"):
            s.mem["batches"] = {k: x for k, x in s.mem["batches"].items() if k[0] not in (at, at[0])}
            s.mem.pop("coin", None)
        if keeps("run goes"):
            s.mem["runs"] = {k: x for k, x in s.mem["runs"].items() if (x["req"][0], k[1], x["req"][1]) != at}

    @act("kid", "number", "holders")
    def destroy(s, kid, number, holders):
        """The operators give a key up as a whole."""
        at = s.find(kid, number, holders["com"])
        s.need(holders_held=bool(s.holders(at)), remove_holders=(s.holders(at) or holders) == holders)
        s.remove(at)

    def find(s, kid, number, com):
        """A record by name and number. If several stand, the committee decides."""
        found = [k for k in s.disk["records"] if k[:2] == (kid, number)]
        return found[0] if len(found) == 1 else (kid, number, com)

    def source(s, r, me):
        """The record that an old run reads: that of its request, or with this rule dropped one by name and number. With by_place set, the host finds it by the place of the run."""
        at = [k for k, x in s.disk["records"].items() if s.net.by_place and not s.corrupt and s.place(x["com"], x["number"]) is r["p"]]
        return s.record(at[0] if at else (r["req"][0], me, r["req"][1]) if s.keeps("run record") else s.find(r["req"][0], me, r["req"][1]))

    # A move. Old party j has the number j, and new party i the number 128 + i.
    @act("req", "gk", "old", "new", "side", "number")
    def tell(s, req, gk, old, new, side, number):
        s.corrupt or s.net.words.append(("tell", s.name, req, side, number))
        todo = [(side, number)]
        if not s.keeps("word side"):
            todo += [("old", j) for j in req[3] if (req[0], j, req[1]) in s.disk["records"] and ("old", j) not in todo]
        for side, number in todo:
            s.admit(req, gk, old, new, side, number)

    def admit(s, req, gk, old, new, side, number):
        kid, a, b, S = req
        s.base((kid, a, b) == (kid_of(gk), com_of(old), com_of(new)) and (gk[1], gk[2]) == (old["T"], len(old["keys"])) and rising(S) and len(S) >= gk[1] and all(1 <= j <= len(old["keys"]) for j in S) and new["order"] > old["order"]
               and len(set(old["keys"] + new["keys"])) == len(old["keys"] + new["keys"]) and s.above(gk[3], gk[4], old["order"]))
        p = s.place(a if side == "old" else b, number)
        if not p:
            raise Refused("base")
        if side == "old":
            s.base(number in S and s.record(s.find(kid, number, a))["com"] == a)
        else:
            s.base(p["kind"] in (None, "resharing") and p["key"] in (None, gk[3:]) and p["told"] in (None, gk[3:]) and all(r["com"] != b or r["number"] != number for r in s.disk["records"].values()))
            p["told"] = gk[3:]
        me, tid, n = number + 128 * (side == "new"), H("task", req), s.net
        keys = {j: old["keys"][j - 1] for j in S if side == "new"} | {128 + i: k for i, k in enumerate(new["keys"], 1) if 128 + i != me}
        sent = {j: n.encaps(k, s.fresh()) for j, k in keys.items()}
        s.mem["runs"][tid, me] = dict(p=p, req=req, gk=gk, new=new, sent=sent, nonce=H(s.fresh()), stage=1)
        s.out(kind=1, tid=tid, frm=me, nonce=s.mem["runs"][tid, me]["nonce"], cts={j: c for j, (c, _) in sent.items()})

    def said(s, req, number): return ("admitted", H("task", req if s.forms("report names S") else req[:3]), number if s.forms("report number") else 0)

    @act("req", "number")
    def report(s, req, number):
        tid, old = H("task", req), s.keeps("report old side")
        runs = [me for t, me in s.mem["runs"] if t == tid and (me == number or me > 128 and not old)]
        s.need(report_after_admission=bool(runs))
        s.out(number=number, req=req, vk=s.voice, sig=s.net.sign(s.far, *s.said(req, number)))

    def run(s, tid, me, stage):
        r = s.mem["runs"].get((tid, me))
        if not r or r["stage"] != stage:
            raise Refused("base")
        r["stage"] += 1
        return r

    def tag(s, r, me, j, name, frm): return s.net.F(r["k"][j], "echo", r["rid"], lohi(me, j), name, frm)

    @act("tid", "me", "nonces", "cts")
    def joined(s, tid, me, nonces, cts):
        r, n = s.run(tid, me, 1), s.net
        s.base(nonces[me] == r["nonce"] and cts.keys() == r["sent"].keys())
        r["rid"], r["k"], S = H("id", tid, nonces), {}, r["req"][3]
        for j, (ct, ss) in r["sent"].items():
            two = (ct, cts[j]) if me < j else (cts[j], ct)
            r["k"][j] = n.both(n.F(ss, "pair", me, j, tid, two), n.F(n.decaps(r["p"]["dk"], cts[j]), "pair", j, me, tid, two))
        if me < 128:
            r["k"].update({j: s.source(r, me)["pairs"][j] for j in S if j != me})
        s.out(kind=2, frm=me, tags={j: s.tag(r, me, j, "joined", me) for j in S if j != me})

    @act("tid", "me", "tags")
    def deal(s, tid, me, tags):
        r, n = s.run(tid, me, 2), s.net
        s.base(me < 128 and all(tags.get(j) == s.tag(r, me, j, "joined", j) for j in r["k"]))
        rec, T = s.source(r, me), r["new"]["T"]
        at = lambda i, name: n.stream(r["k"][128 + i], 1, name, r["rid"], me, i)[0]
        fix = {0: rec["share"] * lag(r["req"][3], me)} | {i: at(i, "point") for i in range(1, T)}
        s.corrupt or n.events.append(("dealt", tid, rec["share"]))
        s.out(kind=3, frm=me, tags={i: s.tag(r, me, 128 + i, "dealt", me) for i in range(1, len(r["new"]["keys"]) + 1)},
              points={i: through(fix, i) + at(i, "pad") for i in range(T, len(r["new"]["keys"]) + 1)})
        del s.mem["runs"][tid, me]

    @act("tid", "me", "tags", "points")
    def store(s, tid, me, tags, points):
        r, n, i = s.run(tid, me, 2), s.net, me - 128
        S, new, gk = r["req"][3], r["new"], r["gk"]
        s.base(me > 128 and (not n.tagged or all(tags.get(j) == s.tag(r, me, j, "dealt", j) for j in S)))
        at = lambda j, name: n.stream(r["k"][j], 1, name, r["rid"], j, i)[0]
        share = sum((at(j, "point") if i < new["T"] else points[j] - at(j, "pad") for j in S), Lin())
        pairs = {j - 128: n.F(k, "stored", r["rid"]) for j, k in r["k"].items() if j > 128}
        s.write((H("handle", r["rid"]), new["T"], len(new["keys"])) + gk[3:], i, share, pairs, com_of(new), new["order"], dict(com=com_of(new)))
        s.corrupt or n.events.append(("stored", r["req"]))
        del s.mem["runs"][tid, me]
        s.out(handle=H("handle", r["rid"]))


class Operator(Machine):
    """The operator of a new place under (c), with its own record of the hosts of the old committee."""

    def __init__(s, net, host, voices):
        super().__init__(net, "operator of " + host.name)
        s.host, s.voices = host, voices

    @act("req", "gk", "old", "new", "number", "reports", "tags?")
    def tell(s, req, gk, old, new, number, reports, tags=None):
        if tags and not s.keeps("form fixed"):
            return s.host.tell(req=req, gk=gk, old=old, new=new, side="new", number=number)
        good = set()
        for x in reports:
            vk = s.voices[x["number"]] if s.keeps("report host") else x["vk"]
            told = req if s.keeps("report task") else x["req"]
            s.need(report_channel=s.net.valid(vk, x["sig"], *s.host.said(told, x["number"])))
            good.add(x["number"])
        s.need(all_of_S=good == set(req[3]))
        s.host.tell(req=req, gk=gk, old=old, new=new, side="new", number=number)
