"""The parties of lasting_key_moves.py: the resharing of section 2, step 4, with the tests of Table C and of the rows on epochs in Table A."""
from _lasting_key import *

FEW = 2      # keys that a newcomer acknowledges for one dealer and epoch


class Coins(World):
    """Coins that become known show the witness of their proof."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.used, n.schedule = [], {}      # schedule is the chain's own rule: the committee of each number

    def prove(n, rel, statement, witness, coins=None):
        n.used += [(coins, wire(witness))] * (coins is not None)
        return super().prove(rel, statement, witness, coins)

    def settle(n):
        while True:
            super().settle()
            more = [x for x in n.used if x[0] in n.known]
            if not more:
                return
            n.used = [x for x in n.used if x[0] not in n.known]
            n.show([w for _, w in more])


def cover(n, vals):
    """The digest of the values that fix a share."""
    if "shift" in vals:
        return H("values", vals if n.on("first digest") else "")
    part = {k: v for k, v in vals.items() if n.on(dict(dealers="digest positions", coms="digest commitments", offsets="digest offsets")[k])}
    return H("values", part)


def mask(n, key, *names):
    """The mask, opening and commitment that a pair key gives."""
    names = names if n.on("labels") else ()
    val, opening = n.stream(key, 1, "mask", names), n.F(key, "open", names)
    return val, opening, n.commit(val, opening)


def dealt(n, st, w):
    """Masks plus offsets lie on one polynomial of this degree, whose value at 0 is the committed share."""
    (com, shift, coms, offsets, degree), (point, opening, masks) = st, w
    pts = {j: m[0] + o for j, (m, o) in enumerate(zip(masks, offsets), 1)}
    return len(masks) == len(coms) == len(offsets) and n.opens(com, point, opening) and all(n.opens(c, *m) for c, m in zip(coms, masks)) and fits({0: point + shift, **pts}, degree)


class Node(Machine):
    def __init__(s, *a):
        super().__init__(*a)
        s.tip, s.lie, s.voting = None, {}, False

    def see(s, *blocks):
        """The word of the own node. On a tree the adversary picks it."""
        for b in blocks:
            s.blocks[digest(b)], s.tip = wire(b), digest(b)

    def listed(s, K):
        L = list(s.net.schedule.values()) if s.voting else s.list
        return K in L if s.net.on("order") else set(K) in map(set, L)

    def equal(s, K, L): return K == L if s.net.on("order") else set(K) == set(L)

    def names(s, name, given=()):
        """The row "name an epoch": number, committee, newcomers and the hash in force."""
        if not s.keeps("own blocks"):
            s.blocks.update({digest(b): b for b in given})
        s.need(own_blocks=lambda: name in s.path(s.tip))
        if name not in s.blocks or not s.blocks[name]["names"] or s.blocks[name]["height"] and (s.blocks[name]["height"] + 1) % LEN:
            raise Refused("held")
        b = s.blocks[name]
        s.need(listed=lambda: s.listed(b["names"][0]) and s.listed(b["names"][1]))
        return (epoch(b["height"] + 1),) + tuple(b["names"])

    def held(s, x):
        if x is None:
            raise Refused("held")
        return x

    def keystring(s, name, holder, dealer, ek): return name if s.net.on("key epoch") else "", holder, dealer if s.net.on("key dealer") else "", ek
    def ackstring(s, name, dealer, com): return tuple(x if s.net.on(r) else "" for x, r in ((name, "ack epoch"), (dealer, "ack dealer"), (com, "ack digest")))

    @step("name", "dealer", "blocks?")
    def key(s, name, dealer, blocks=()):
        s.held(s.vk in s.names(name, blocks)[2] or None)
        s.need(key_after_drop=lambda: not s.dropped(name), dealer_listed=lambda: any(dealer in K for K in s.list))
        if not s.keeps("key again") and not s.corrupt and ("dk", name, dealer) in s.pairs():
            raise Refused("twice")
        dk, ek = s.pairs().setdefault(("dk", name, dealer if s.net.on("key apart") else ""), s.net.pair("kem"))
        if s.corrupt:
            s.net.tell(dk)
        return dict(ek=ek, sig=s.sign("enc", *s.keystring(name, s.vk, dealer, ek)))

    @step("name", "output?", "blocks?")
    def deal(s, name, output=None, blocks=()):
        _, _, new, force = s.names(name, blocks)
        o = s.held(s.store.get("outputs", {}).get(force if s.keeps("deal in force") or not output else output))
        if (m := s.kept().get(name)) and not s.corrupt:
            return m
        src = s.fresh() if s.net.on("fresh dealing") else s.net.F(s.seed, "deal", name)
        share = s.held(o.get("share")) + s.lie.get("shift", 0)
        coef = [share] + [s.net.stream(src, 1, "coef", k) for k in range(quorum(new) - 1 + s.lie.get("long", 0))]
        keys = s.lie.get("keys") or [s.net.F(src, "pair", j) for j in range(len(new))]
        s.mem["deal", name] = dict(new=new, o=o, coef=coef, keys=keys, masks=s.lie.get("masks") or [mask(s.net, k, name, s.vk, vk) for k, vk in zip(keys, new)], sent=set())
        return True

    def pairs(s): return s.mem if s.net.on("key in memory") else s.store.setdefault("pairs", {})      # key pairs for encryption
    def formed(s): return (s.store if s.net.on("formed in store") else s.mem).setdefault("formed", {})
    def marks(s): return s.store if s.net.on("store drop") else s.mem
    def drops(s): return s.marks().setdefault("drops", set())
    def dropped(s, name): return name in s.drops() or epoch(s.blocks[name]["height"] + 1) < s.marks().get("below", 0)
    def kept(s): return (s.store if s.net.on("store message") else s.mem).setdefault("messages", {})

    @step("name", "to", "ek", "sig")
    def send(s, name, to, ek, sig):
        d = s.held(s.mem.get(("deal", name)))
        j = s.held(d["new"].index(to) + 1 if to in d["new"] else None) - 1
        s.need(key_signed=lambda: s.valid(to, sig, "enc", *s.keystring(name, to, s.vk, ek)), key_once=lambda: (to, ek) not in d["sent"])
        if not s.keeps("send again") and not s.corrupt and any(x == to for x, _ in d["sent"]):
            raise Refused("twice")
        d["sent"].add((to, ek))
        ct, com = s.lie.get("ct") or s.net.seal(ek, s.fresh(), s.lie.get("junk") or d["keys"][j]), d["masks"][j][2]
        return s.net.show(dict(dealer=s.vk, ct=ct[:32], box=ct[32:], com=com, sig=s.sign("box", ek, name, to, ct, com)))

    @step("name", "dealer", "ct", "box", "com", "sig")
    def ack(s, name, dealer, ct, box, com, sig):
        dk, ek = s.held(s.pairs().get(("dk", name, dealer if s.net.on("key apart") else "")))
        keys = (s.store if s.net.on("store key") else s.mem).setdefault("keys", {})
        s.need(box_signed=lambda: s.valid(dealer, sig, "box", ek, name, s.vk, ct + box, com), ack_after_drop=lambda: not s.dropped(name))
        again = (name, dealer, com) in keys
        if again and not s.keeps("ack again") and not s.corrupt:
            raise Refused("twice")
        s.need(few=lambda: again or sum(k[:2] == (name, dealer) for k in keys) < FEW)
        key = s.net.unseal(dk, ct + box)
        s.need(key_gives=lambda: mask(s.net, key, name, dealer, s.vk)[2] == com)
        keys[name, dealer, com if s.net.on("keep each") else ""] = key
        return s.sign("ack", *s.ackstring(name, dealer, com))

    @step("name", "acks")
    def message(s, name, acks):
        d = s.held(s.mem.get(("deal", name)))
        new, o, masks = d["new"], d["o"], d["masks"]
        good = [(j, vk, sig) for j, vk, sig in acks if s.corrupt or 1 <= j <= len(new) and (vk == new[j - 1] or not s.keeps("ack own place") and vk in new) and any(s.valid(vk, sig, "ack", *s.ackstring(name, s.vk, m[2])) for m in (masks[j - 1:j] if s.keeps("ack own digest") else masks))]
        s.need(acks=lambda: len({j for j, _, _ in good} if s.keeps("distinct acks") else good) >= quorum(new), one_message=lambda: name not in s.kept(), polynomial_once=lambda: "signed" not in d)
        first, got = o["out"]["first"], {j: (vk, sig) for j, vk, sig in good}
        post = s.lie.get("post") or o["post"]
        point, opening = s.lie.get("opened") or (o["share"] - post["vals"]["shift"] if first else o["share"], o["opening"])
        coms, offsets = [m[2] for m in masks], [value(d["coef"], j) - m[0] + s.lie.get("offset", 0) for j, m in enumerate(masks, 1)]
        st = post["com"], post["vals"].get("shift", 0), coms, offsets, len(d["coef"]) - 1
        body = dict(name=name, out=s.lie.get("out") or o["out"], post=post, coms=coms, offsets=offsets, proof=s.net.prove(dealt, st, (point, opening, [m[:2] for m in masks])),
                    each=[("ack",) + got[j] if j in got else ("key", s.lie.get("shown") or d["keys"][j - 1]) for j in range(1, len(new) + 1)])
        m = dict(body=body, signer=s.vk, sig=s.sign("message", body), degree=st[4], place=s.lie.get("place"))
        if not s.net.on("each epoch"):      # a store with one slot
            s.kept().clear()
        s.kept()[name] = d["signed"] = m
        return s.net.show(m)

    def take(s, out, at, post):
        """The rows on values and commitments of a share, at the index at of the output."""
        s.need(post_digest=lambda: cover(s.net, post["vals"]) == out["digests"][at] and ("shift" in post["vals"]) == out["first"],
               post_proof=lambda: post["com"] in (post["vals"]["com"], post["vals"]["second"]) if out["first"] else s.net.holds(follows, (post["com"], post["vals"]), post["proof"]),
               first_commitment=lambda: not out["first"] or post["com"] != post["vals"]["second"])

    def test(s, name, new, force, m):
        """One message of a dealer. It gives the place of the signer and the count of messages."""
        b, vk = m["body"], m["signer"]
        out, P = b["out"], b["out"]["parties"]
        s.need(message_epoch=b["name"] == name, in_force=H("output", out) == force)
        first = out["first"] if s.keeps("says first") else not s.listed(P)
        if first:
            s.need(first_set=lambda: len(P) == quorum(s.list[0]) and set(P) <= set(s.list[0]) and rising([place(s.list[0], x) for x in P]))
        else:
            s.need(parties_listed=lambda: s.listed(P))
        K = s.list[0] if first and set(P) <= set(s.list[0]) else P
        s.need(signer_party=vk in P, message_signed=lambda: s.valid(vk, m["sig"], "message", b))
        at = P.index(vk) if vk in P else m["place"] - 1
        s.take(out | dict(first=first), at, b["post"])
        degree = quorum(new) - 1 if s.keeps("degree") else m["degree"]
        if not len(b["coms"]) == len(b["offsets"]) == len(b["each"]) == len(new):
            raise Refused("fields")
        s.need(dealing_proof=lambda: s.net.holds(dealt, (b["post"]["com"], b["post"]["vals"].get("shift", 0), b["coms"], b["offsets"], degree), b["proof"]))
        for x, com, e in zip(new, b["coms"], b["each"]):
            if e[0] == "ack":
                s.held(e[1] in new or None)
                s.need(ack_place=e[1] == x, ack_signed=lambda: s.valid(e[1], e[2], "ack", *s.ackstring(b["name"], vk, com)))
            else:
                s.need(key_shown=lambda: mask(s.net, e[1], b["name"], vk, x)[2] == com)
        return place(K, P[at]), faults(s.list[0]) + 1 if first else quorum(P)

    @step("name", "tip?", "start?", "count?", "blocks?")
    def read(s, name, tip=None, start=0, count=None, blocks=()):
        """Reads an epoch from its first block on. It gives the hash of the output that it forms. Cheaters read as honest machines do, in each epoch."""
        was, s.corrupt = s.corrupt, False
        try:
            return s.form(name, tip, start, count, blocks, anyone=was)
        finally:
            s.corrupt = was

    def reads(s, new, out):
        """The roles that read a message, voters apart: newcomers, dealers and each party that stores a share or a pair key."""
        return s.vk in new or s.vk in out["parties"] or s.keeps("holders read") and bool(s.store.get("outputs")) or s.keeps("holders of keys read") and bool(s.store.get("keys"))

    def form(s, name, tip, start, count, blocks, keep=True, anyone=True):
        number_, _, new, force = s.names(name, blocks)
        if not s.keeps("own messages"):
            s.blocks.update({digest(b): b for b in blocks})
        if not s.keeps("force of the name"):
            force = s.blocks[s.name_of(s.tip)]["names"][2]
        mine = [s.blocks[d] for d in reversed(s.path(tip if tip and not s.keeps("own messages") else s.tip)) if s.name_of(d) == name]
        got, seen = {}, 0
        for m in (m for b in mine if s.keeps("first block") or b["height"] >= start for m in b["messages"]):
            try:
                j, need = s.test(name, new, force, m)
                s.held(anyone or s.reads(new, m["body"]["out"]) or None)
            except Refused as e:
                s.net.refused.append((s.name, "test", e.args[0]))
                continue
            seen += j not in got or not s.keeps("distinct dealers")
            got.setdefault(j, m)
            if seen == (need if s.keeps("count") or not count else count):
                vals = [dict(dealers=list(got), coms=[x["body"]["coms"][i] for x in got.values()], offsets=[x["body"]["offsets"][i] for x in got.values()]) for i in range(len(new))]
                old = next(iter(got.values()))["body"]["out"]
                out = dict(first=False, rho=old["rho"], t=old["t"], parties=new, digests=[cover(s.net, v) for v in vals])
                if keep:
                    s.formed()[H("output", out)] = dict(number=number_, out=out, vals=vals, got=got)
                return H("output", out)
        if keep and mine and mine[-1]["height"] % LEN == LEN - 1:
            s.forget(name)

    def forget(s, name):
        """Pair keys go, and with them the decryption keys under which they came. The drop is stored."""
        s.drops().add(name)
        if s.net.on("keys go"):
            for box in (s.store, s.mem):
                box["keys"] = {k: v for k, v in box.get("keys", {}).items() if k[0] != name}
        if s.net.on("decryption keys go"):
            [s.pairs().pop(k) for k in list(s.pairs()) if k[:2] == ("dk", name)]

    @step("name")
    def drop(s, name):
        """A word from outside to drop pair keys, which the table does not list."""
        s.need(drop_keys=False)
        s.forget(name)

    @step("output", "pause?")
    def post(s, output, pause=False):
        """Takes the share and posts. If post and drop are two writes, pause stops the process between them."""
        f = s.held(s.formed().get(output))
        i, keys = s.held(f["out"]["parties"].index(s.vk) + 1 if s.vk in f["out"]["parties"] else None) - 1, {**s.store.get("keys", {}), **s.mem.get("keys", {})}
        s.need(one_post=lambda: output not in s.store.get("outputs", {}))
        masks = []
        for m in f["got"].values():
            b, e = m["body"], m["body"]["each"][i]
            key = e[1] if e[0] == "key" else s.held(keys.get((b["name"], m["signer"], b["coms"][i] if s.net.on("keep each") else "")))
            masks.append(mask(s.net, key, b["name"], m["signer"], s.vk)[:2])
        vals, opening = f["vals"][i], s.fresh()
        share = sum((m[0] + o) * x for m, o, x in zip(masks, vals["offsets"], weights(vals["dealers"]).values()))
        st = s.net.commit(share, opening), vals
        proof = s.net.prove(follows, st, (share, opening, masks), s.fresh() if s.net.on("fresh coins") else s.net.F(s.store.setdefault("seeds", {}).setdefault(output, s.fresh()), "coins", output, st if s.net.on("statement in coins") else ""))
        s.held(s.net.holds(follows, st, proof) or None)
        s.store.setdefault("outputs", {})[output] = dict(out=f["out"], number=f["number"], share=share, opening=opening, post=dict(vals=vals, com=st[0], proof=proof, sig=s.sign("post", output, st, proof)), masks=masks if s.corrupt else None,
                                                         gave=[(m["body"]["name"], m["signer"]) for m in f["got"].values()])
        if not pause or s.keeps("drop with post"):
            [s.forget(m["body"]["name"]) for m in f["got"].values()]
        return s.net.show(s.store["outputs"][output]["post"])

    @step("last")
    def vote(s, last):
        """The row "vote" of Table A, on a last block whose parent is the tip of the own node."""
        s.held(last["parent"] == s.tip and (last["height"] + 1) % LEN == 0 or None)
        s.voting = s.keeps("vote reads no list")
        try:
            return s.judge(last)
        finally:
            s.voting = False

    def judge(s, last):
        name = s.name_of(s.tip)
        number_, _, new, force = s.names(name)
        K, after, h = last["names"]
        s.need(vote_committee=lambda: s.equal(K, new), vote_newcomers=lambda: s.equal(after, s.net.schedule[number_ + 2]), vote_output=lambda: h == s.newest(name, force))
        return s.held(s.voting or s.listed(after) or None)

    def newest(s, name, force):
        """The newest output that the blocks below complete. What a voter forms counts for no other step."""
        while not (h := s.form(name, None, 0, None, (), not s.keeps("vote apart"))) and s.blocks[name]["height"] and s.keeps("vote older epochs"):
            name = s.name_of(name)
        return h or force

    @step("last", "blocks?")
    def erase(s, last, blocks=()):
        force = s.names(last, blocks)[3]
        f = s.formed().get(force) or s.store.get("outputs", {}).get(force)
        s.need(erase_formed=f is not None)
        if f and s.keeps("drop on a later output") and s.keeps("drop with no key"):
            s.marks()["below"] = max(s.marks().get("below", 0), f["number"])
        for name in {k[0] for k in s.store.get("keys", {})} | {k[1] for k in s.pairs() if k[0] == "dk"}:
            if f and epoch(s.blocks[name]["height"] + 1) < f["number"] and s.keeps("drop on a later output"):
                s.forget(name)
        for h, o in list(s.store.get("outputs", {}).items()):
            if h != force and (not s.net.on("erase later") or not f or o["number"] < f["number"]):
                s.formed().setdefault(h, dict(number=o["number"], out=o["out"]))
                del s.store["outputs"][h]
                if s.net.on("keys erased"):
                    s.store["keys"] = {k: v for k, v in s.store.get("keys", {}).items() if k[:2] not in o.get("gave", ())}
                if s.net.on("decryption keys erased"):
                    [s.pairs().pop(k) for k in list(s.pairs()) if k[0] == "dk" and k[1:] in o.get("gave", ())]
                if s.net.on("seed erased"):
                    s.store.get("seeds", {}).pop(h, None)
                s.mem = {k: v for k, v in s.mem.items() if not (k[0] == "deal" and v["o"] is o)}

    @step("name")
    def use(s, name):
        """A stand-in for the key step of section 3: the share less the point of a mask M of degree T - 1."""
        _, K, _, force = s.names(name)
        o = s.held(s.store.get("outputs", {}).get(force))
        s.held(not o["out"]["first"] and s.equal(o["out"]["parties"], K) or None)
        point = value([s.net.stream(s.net.M, 1, name, k) for k in range(quorum(K))], place(K, s.vk))
        return s.net.show([o["share"] - point] + [point] * s.corrupt)
