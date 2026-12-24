"""Hosts of Gyre with a coordinator for gyre_links_inputs.py. They take words and messages and make the tests of Tables A and B in proofs/gyre-links.md.

A test by need(), keeps() or part() has a name and a row. A test by base() has no name and is never dropped.
Steps, words, notes, stores, erasures and the inputs of hashes follow the tables. KEM, signatures and hashes are ideal. A label is a plain number, a caller notes the sharing for which a label holds its bytes, and there is no clock.
A dealer deals one row and one mask. Products and their check are left out, so a member locks at the first echo.
The key is the first value of the tape of a key generation. A release on a message is a member's share of the next tape value plus a challenge times the key.
"""
import copy
import itertools

from _inputs_kit import *

ZERO = bytes(32)
purpose = lambda c: H("purpose", c["label"], c["origin"], c["parent"], c["f"], c["T"], c["vks"])
named = lambda c: H("record", purpose(c), c["eks"])
digest = lambda t: H("task", t["kind"], named(t["record"]), t["name"], t["key"], t["next"] and named(t["next"]))
number = lambda *a: int.from_bytes(H(*a), "big") % (PRIME - 1) + 1
approval = lambda c, key, msg: H("approval", named(c), key, msg)


def through(pts, x):
    out = Lin()
    for i, y in pts.items():
        w = 1
        for j in pts:
            w = w if j == i else w * (x - j) * pow(i - j, -1, PRIME) % PRIME
        out = out + y * w
    return out


def valid(n, t, signed=True):
    fit = lambda c: 1 <= c["f"] and 2 * c["f"] < c["T"] <= len(set(c["vks"])) == len(set(c["eks"])) == len(c["vks"]) and all(not signed or n.valid(v, x, "link", H(purpose(c), e)) for v, e, x in zip(c["vks"], c["eks"], c["sigs"], strict=True))
    c, d = t["record"], t["next"]
    return fit(c) and (t["kind"] != "make" or c["origin"] == c["parent"] == ZERO) and (t["kind"] != "move" or fit(d) and (d["origin"], d["parent"]) == (t["name"], named(c)))


class Links(Net):
    """A receiver learns the coins of a ciphertext. The net counts links and stored seeds, and keeps the true values for the judge."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.keep, n.honest, n.links, n.stored, n.zero, n.words, n.echoed = False, set(), set(), 0, {}, set(), {}

    def keyed(n, kind, sk): n.sks[flow(32, kind, sk)] = sk; return flow(32, kind, sk)

    def encaps(n, ek, coins, honest=False):
        ct, ss = super().encaps(ek, coins)
        ek in n.sks and n.rule((n.sks[ek], ct), coins)
        honest and ek in n.honest and n.links.add((ek, ct))
        return ct, ss

    def cover(n, mask, k): n.rule((mask,), k); n.rule((k,), mask); return xor(mask, k)

    def shows(n, target):
        """Whether the view fixes this form."""
        known, pivots = n.close(), {}
        hidden = {v for (k, _, _), v in n.var.items() if k not in known}
        def cut(form):
            r = {k: v for k, v in form.c.items() if k in hidden}
            while r and max(r) in pivots:
                t, p = r[max(r)], pivots[max(r)]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return r
        for form in n.forms:
            r = cut(form)
            if r:
                inv = pow(r[max(r)], -1, PRIME)
                pivots[max(r)] = {k: v * inv % PRIME for k, v in r.items()}
        return not cut(target)


class Host(Party):
    """A machine with its caller. source is "fresh", "open" (the adversary sees each draw but that of a master seed), "again" (draws repeat after a start) or "stuck" (one value for link seeds)."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk, s.source, s.crash, s.garble, s.gen = dict(labels={}, drew=set(), notes={}, noted={}, words=set(), purposes=set(), left=[], saved={}, boots=0, lasting=None), "fresh", False, False, net.rng.bytes(32)
        s.start()

    def base(s, ok):
        if not (ok or s.corrupt):
            raise Refused("base")

    def part(s, rule, x): return x if rule not in s.net.drop and (s.net.met.add(rule) or True) else None
    def out(s, **m): return s.net.show(m)

    def draw(s, use):
        s.draws += 1
        x = flow(64, s.gen, s.draws) if s.source == "again" else flow(64, s.gen) if (s.source, use) == ("stuck", "link") else s.net.rng.bytes(64)
        (s.corrupt or s.source == "open" and use != "master") and s.net.tell(x)
        return x

    def start(s):
        s.dials, s.link, s.under = {}, None, None
        s.mem, s.draws, s.disk["boots"] = ({} if s.keeps("memory only") else copy.deepcopy(s.disk["saved"])), 0, s.disk["boots"] + 1
        for p in s.mem.values():
            p["e"] = s.entry(p["task"]["record"], p["point"])

    def read(s, memory=False):
        """What a fall shows."""
        es = [e for x in s.disk["labels"].values() for e in x["seeds"]]
        s.net.show([x["master"] for x in s.disk["labels"].values()] + [s.disk["lasting"], s.disk["left"], [(e["link"], [h["value"] for h in e["shares"]]) for e in es]])
        memory and s.net.show([[v for k, v in p.items() if k != "e"] + [p["e"]["link"]] for p in s.mem.values()] + [d["sk"] for d in s.dials.values()])

    # Table A. Words of the caller.
    @step("label", "origin", "parent", "N", "T", "f", "new")
    def note(s, label, new, **counts): s.disk["notes"][label], s.disk["noted"][label] = counts, dict(new=new)

    @step("label", "origin", "parent", "new")
    def drew(s, label, origin, parent, new):
        """The caller has drawn bytes for the sharing with this source and these callers, and the label holds them."""
        s.disk["drew"].add((label, origin, parent, new))

    @step("label", "origin", "parent", "f", "T", "point", "new", "old", "old_f")
    def label(s, label, **noted):
        s.need(label_once=label not in s.disk["labels"], own_bytes=(label, noted["origin"], noted["parent"], noted["new"]) in s.disk["drew"])
        master = s.disk["lasting"] or s.draw("master")
        s.disk["lasting"] = master if s.net.keep else None
        s.disk["labels"][label] = dict(noted, master=master, vk=s.net.keyed("sig", s.net.F(master, "first half")), seeds=[])
        s.note(label=label, N=len(noted["new"]), **{k: noted[k] for k in ("origin", "parent", "T", "f", "new")})
        return s.out(vk=s.disk["labels"][label]["vk"])

    @step("label", "point", "vk", "frm")
    def learn(s, label, point, vk, frm):
        """frm is the caller at the other end of the authentic channel."""
        s.need(caller_of_point=s.disk["noted"][label]["new"][point - 1] == frm)
        s.disk["noted"][label].setdefault(point, vk)

    def sign(s, x, context, text): return s.net.sign(x.get("sk") or s.net.F(x["master"], "first half"), context, text)

    @step("label", "handed?")
    def seed(s, label, handed=None):
        x, n = s.disk["labels"].get(label), s.net
        vks = [s.disk["noted"][label].get(j) for j in range(1, len(x.get("new", ())) + 1)]
        s.base(x["master"] and all(vks) and vks[x["point"] - 1] == x["vk"])
        if x["seeds"] and s.part("one seed", True):
            return s.out(ek=x["seeds"][0]["ek"], sig=x["seeds"][0]["sig"])
        p = handed if handed and not s.keeps("purpose formed") else purpose(dict(x, label=label, vks=vks))
        fresh, half = s.draw("link"), s.part("master in seed", n.F(x["master"], "second half"))
        link = flow(64, "link seed", half, s.part("key in seed", x["vk"]), s.part("purpose in seed", p), fresh)
        n.rule([y for y in (half, fresh) if y], link)
        s.keeps("bytes wiped") or s.disk["left"].append(fresh)
        ek = n.keyed("kem", n.F(link, "kem"))
        e = dict(link=link, ek=ek, sig=s.sign(x, "link", H(p, ek)), shares=[], damaged=False, x=x)
        s.corrupt or n.honest.add(ek)
        if not s.crash or s.keeps("store first"):
            x["seeds"].append(e)
            n.stored += not s.corrupt
        if s.crash:  # it falls between the write and the message, whichever comes first
            s.start()
        return None if s.crash and x["seeds"] else s.out(ek=ek, sig=e["sig"])

    @step("kind", "task")
    def word(s, kind, task):
        s.base(valid(s.net, task))
        c = task["next"] or task["record"]
        if task["kind"] != "sign":
            note = s.disk["notes"].get(c["label"], {})
            s.base(all(note.get(k) == c[k] for k in ("origin", "parent")))
            s.need(noted_counts=[note.get(k) for k in ("N", "T", "f")] == [len(c["vks"]), c["T"], c["f"]],
                   noted_keys=all(s.disk["noted"].get(c["label"], {}).get(j) == v for j, v in enumerate(c["vks"], 1)))
            s.disk["purposes"].add(purpose(c))
        s.disk["words"].add((kind, digest(task)))

    @step("kind", "task")
    def withdraw(s, kind, task): s.corrupt or s.disk["words"].discard((kind, digest(task)))

    @step("purpose")
    def vouch(s, purpose):
        """The word of an old caller for an erasure by Rule B. It names the caller and the purpose."""
        s.need(purpose_noted=purpose in s.disk["purposes"])
        return s.name, purpose

    @step("record", "key", "msg")
    def approve(s, record, key, msg):
        s.corrupt or s.net.words.add((s.name, msg))
        s.disk["words"].add(("message", named(record), key, msg))

    @step("record", "point", "key", "msg")
    def endorse(s, record, point, key, msg):
        s.base(("message", named(record), key, msg) in s.disk["words"])
        return s.out(sig=s.sign(s.entry(record, point)["x"], "approval", approval(record, key, msg)))

    @step("label", "callers")
    def give_up(s, label, callers):
        """callers names those whose word came."""
        x = s.disk["labels"][label]
        s.base(x["master"])
        among = lambda k: len(set(callers) & set(x[k]) if s.keeps("callers noted") else set(callers))
        s.base(among("new") or among("old"))
        s.need(more_than_f=among("new") > x["f"] or among("old") > x["old_f" if s.keeps("own f") else "f"], no_name=not any(e["shares"] or e["damaged"] for e in x["seeds"]))
        s.corrupt or s.erase(x, s.keeps("giving up erases"))

    # Table A. Messages.
    def entry(s, c, point):
        x = s.disk["labels"].get(c["label"])
        es = [e for e in x["seeds"] if (x["vk"], e["ek"]) == (c["vks"][point - 1], c["eks"][point - 1])] if x else []
        if not es:
            raise Refused("base")
        return es[0]

    @step("record", "point", "peer")
    def dial(s, record, point, peer):
        """A word of the caller. half stands for the host's part of the exchange that keys the link. An opening under way holds the identity key."""
        nonce, half, x = s.draw("dial"), s.draw("dial"), s.entry(record, point)["x"]
        s.dials[nonce] = dict(sk=s.net.F(x["master"], "first half"), vk=x["vk"], peer=peer, half=half)
        return s.out(nonce=nonce, half=half, vk=x["vk"])

    @step("nonce", "challenge", "half", "proof", "context?")
    def open(s, nonce, challenge, half, proof, context=None):
        s.base(nonce in s.dials)
        d = s.dials.pop(nonce)
        exchange = d["half"], half
        s.need(proof_of_peer=s.net.valid(d["peer"], proof, "peer link", H("opening", nonce, s.part("exchange in proof", exchange), s.part("key in proof", d["vk"]))))
        s.link, s.under = (d["peer"], exchange), d["vk"]
        text = H("opening", challenge, s.part("peer in text", d["peer"]), s.part("exchange in text", exchange)) if s.keeps("text hashed") else challenge
        return s.out(sig=s.sign(d, context if context and not s.keeps("own context") else "host link", text))

    def keep(s, todo):
        """todo holds a seed, a share, a context and a text for each process that ends now."""
        out, free = [], [not (e["shares"] or e["damaged"]) for e, *_ in todo]
        for ok, (e, share, context, text) in zip(free, todo):
            if (not (e["shares"] or e["damaged"]) if s.keeps("one act") else ok) or s.corrupt:
                e["shares"].append(share)
                out.append((share["name"], s.sign(e["x"], context, text)))
                s.keeps("digest stays") or s.out(check=H("stored", e["link"], e["x"]["master"], share))
        return s.out(signed=out)

    @step("ats")
    def store(s, ats):
        ps = [s.at(a, "made") for a in ats]
        out = s.keep([(p["e"], p["made"], "certificate", H(digest(p["task"]), p["made"]["key"], p["made"]["name"])) for p in ps])
        s.mem = {a: p for a, p in s.mem.items() if s.corrupt or not (p["task"]["kind"] == "make" and p["e"]["shares"])}
        return out

    @step("record", "point", "name", "key", "value")
    def handed(s, record, point, name, key, value):
        """A share from another hand, which the host would write under its own seed."""
        s.need(own_output=False)
        s.keep([(s.entry(record, point), dict(record=named(record), name=name, key=key, value=value), "none", b"")])

    def erase(s, x, go=True):
        if not go:
            return
        s.keeps("link seed goes") or s.disk["left"].extend(e["link"] for e in x["seeds"])
        s.keeps("master goes") or s.disk["left"].append(x["master"])
        if s.keeps("processes end"):
            s.mem = {a: p for a, p in s.mem.items() if p["e"]["x"] is not x}
            s.dials = {a: d for a, d in s.dials.items() if s.net.keep or d["vk"] != x["vk"]}
        s.link = s.link if s.net.keep or s.under != x["vk"] else None
        s.disk["labels"] = {k: y if y is not x else dict(master=None, vk=None, seeds=[]) for k, y in s.disk["labels"].items()}

    def gave(s, t, sid, V, i, sums, sig): return 1 <= i <= len(t["record"]["vks"]) and s.net.valid(t["record"]["vks"][i - 1], sig, "given", H(digest(t), sid, V, sums))

    def proved(s, task, sid, V, givers, receipts):
        n, c, d = s.net, task["record"], task["next"]
        s.need(link_keys_in_proof=valid(n, task))
        s.base(valid(n, task, False) and len(givers) == c["f"] + 1 and all(s.gave(task, sid, V, i, *x) for i, x in givers.items())
               and all(n.valid(v, receipts.get(j), "stored", H(H("name", sid, V, task["key"]), named(d))) for j, v in enumerate(d["vks"], 1)))

    @step("label", "callers", "proof")
    def abandon(s, label, callers, proof):
        """Rule B, which takes a whole share. callers holds the words that came, and None for a caller that gave none."""
        s.proved(**proof)
        x, d, bound = s.disk["labels"][label], proof["task"]["next"], s.keeps("purpose in word")
        said = {who for who, p in filter(None, callers) if p == purpose(d) or not bound}
        s.need(word_to_erase=purpose(d) in s.disk["purposes"] or len(said & set(x["old"])) > x["old_f" if s.keeps("old f") else "f"])
        s.base((x["origin"], x["parent"]) == (d["origin"], d["parent"]) and label < d["label"] and any(e["shares"] and not e["damaged"] for e in x["seeds"]))
        s.corrupt or s.erase(x)

    @step("task", "sid", "V", "givers", "receipts")
    def proof(s, task, **rest):
        s.proved(task, **rest)
        c = task["record"]
        x = s.disk["labels"].get(c["label"])
        for e in x["seeds"] if x and not s.corrupt and x["vk"] in c["vks"] else ():
            if e["ek"] in c["eks"] and not e["damaged"] and (e["shares"][0]["name"] == task["name"] if e["shares"] else s.keeps("nameless goes")):
                s.erase(x)

    # Table B.
    @step("task", "point")
    def join(s, task, point):
        n, e = s.net, s.entry(task["record"], point)
        held = [h for h in e["shares"] if (h["name"], h["record"], h["key"]) == (task["name"], named(task["record"]), task["key"])]
        s.need(word_to_join=("join", digest(task)) in s.disk["words"])
        s.base(valid(n, task) and not e["damaged"] and (not e["shares"] if task["kind"] == "make" else held))
        v = s.draw("v")
        if s.keeps("v never repeats") and s.source == "again":
            v = flow(64, v, s.disk["boots"])
        link, t = s.part("link in batch seed", e["link"]), s.part("task in batch seed", digest(task))
        batch, nonce, spare = flow(64, "batch", link, v, t), flow(64, "nonce", e["link"], v, digest(task)), flow(64, "spare", s.part("link in spare", e["link"]), v, digest(task))
        n.rule([y for y in (link, v) if y], batch), n.rule([y for y in (s.part("link in spare", e["link"]), v) if y], spare)
        hello = (nonce, n.keyed("kem", spare))
        s.mem[nonce] = dict(e=e, task=task, point=point, batch=batch, spare=spare, hello=hello, share=held[0]["value"] if held else Lin(), stage="hello", said=[], next=0)
        return s.out(hello=hello, sig=s.sign(e["x"], "hello", H(digest(task), point, hello)))

    def at(s, at, *stages):
        p = s.mem.get(at)
        if not p or p["stage"] not in stages:
            raise Refused("base")
        return p

    def objected(s, p, objections):
        c = p["task"]["record"]
        s.base(all(l != i and {l, i} <= set(p["M"]) and s.net.valid(c["vks"][l - 1], x, "objection", H(c["eks"][l - 1], c["vks"][i - 1])) for (l, i), x in objections.items()))

    def mask(s, K, ct, sid, i, l, name, spare):
        return s.net.F(K, "spare mask" if spare else "mask", s.part("ct in mask", ct), s.part("sid in mask", sid), s.part("dealer in mask", i), s.part("member in mask", l), s.part("name in mask", name))

    def coins(s, p, ek):
        return s.net.F(p["e"]["link"], "coins", s.part("key in coins", ek)) if s.part("coins from link seed", True) else s.net.F(p["batch"], "coins", ek)

    def sealed(s, p, l, spare):
        n, i, k = s.net, p["point"], p["made k"][l]
        ek = p["hellos"][l][1] if spare else p["task"]["record"]["eks"][l - 1]
        ct, K = n.encaps(ek, n.F(p["sigma"], "spare coins", p["sid"], i, s.part("member in spare coins", l)) if spare else s.coins(p, ek), not (spare or s.corrupt))
        return ct, n.cover(s.mask(K, ct, p["sid"], i, l, H("name of key", k, p["sid"], i, l), spare), k)

    def seeded(s, p, i): M = p["M"]; return sorted(M[(M.index(i) + k) % len(M)] for k in range(1, p["task"]["record"]["f"] + 2))

    @step("at", "hellos", "objections")
    def listed(s, at, hellos, objections):
        p, n = s.at(at, "hello"), s.net
        t, i = p["task"], p["point"]
        c, M = t["record"], sorted(hellos)
        if len(M) < c["f"] + 2:
            raise Refused("base")
        s.base(c["T"] <= len(M) <= c["T"] + c["f"] and i in M and hellos[i][0] == p["hello"] and all(1 <= j <= len(c["vks"]) and n.valid(c["vks"][j - 1], x, "hello", H(digest(t), j, h)) for j, (h, x) in hellos.items()))
        s.objected(dict(p, M=M), objections)
        sid = H("sid", digest(t), M, s.part("hellos in sid", [hellos[j][0] for j in M]), sorted(objections))
        p.update(M=M, sid=sid, hellos={j: h for j, (h, _) in hellos.items()}, against=set(objections), sigma=n.F(p["batch"], "sigma", sid, i), stage="dealt")
        p["made k"] = {l: n.F(p["sigma"], "k", sid, i, l) for l in M if l != i}
        flows = {l: n.stream(k, 2, "points", sid, i, l) for l, k in p["made k"].items()}
        at_ = lambda x: [through({l: flows[l][r] for l in s.seeded(p, i)}, x) for r in (0, 1)]
        parcels = {l: s.sealed(p, l, (l, i) in objections) + (H("name of key", k, sid, i, l), [a - b for a, b in zip(at_(l), flows[l])]) for l, k in p["made k"].items()}
        if s.garble:
            parcels = {l: (x[0], bytes(32)) + x[2:] for l, x in parcels.items()}
        sums = {l: H("parcel", x) for l, x in parcels.items()}
        p["header"], p["own"] = (sums, {l: flows[l][1] + flows[l][0] * number(sid, i, sums) for l in s.seeded(p, i)}), at_(i)
        n.zero[H(sid, i, p["header"])] = at_(0)[0]
        return s.out(header=p["header"], sig=s.sign(p["e"]["x"], "header", H(sid, i, p["header"])), parcels=parcels)

    def unsealed(s, p, i, ct, c, name, spare):
        n, sid, l = s.net, p["sid"], p["point"]
        k = xor(c, s.mask(n.decaps(p["spare"] if spare else n.F(p["e"]["link"], "kem"), ct), ct, sid, i, l, name, spare))
        return k if H("name of key", k, sid, i, l) == name else None

    @step("at", "headers", "parcels")
    def test(s, at, headers, parcels):
        p, n = s.at(at, "dealt"), s.net
        c, l, P = p["task"]["record"], p["point"], sorted(headers)
        s.base(l in P and set(P) <= set(p["M"]) and len(P) >= c["T"] and headers[l][0] == p["header"] and sorted(parcels) == [i for i in P if i != l]
               and all(n.valid(c["vks"][i - 1], x, "header", H(p["sid"], i, h)) and (i == l or h[0][l] == H("parcel", parcels[i])) for i, (h, x) in headers.items()))
        p.update(P=P, headers={i: h for i, (h, _) in headers.items()}, parcels=parcels, got={i: s.unsealed(p, i, *x[:3], (l, i) in p["against"]) for i, x in parcels.items()})
        p["missing"] = [i for i, k in p["got"].items() if not k and (l, i) not in p["against"]]
        if not p["missing"]:
            return s.points(p)
        p["stage"] = "objected"
        return s.out(objections={(l, i): s.sign(p["e"]["x"], "objection", H(c["eks"][l - 1], c["vks"][i - 1])) for i in p["missing"]})

    @step("at", "objections")
    def answer(s, at, objections):
        p = s.at(at, "objected", "complained", "echoed")
        s.objected(p, objections)
        return s.out(answers={l: s.sealed(p, l, True) for l, i in objections if i == p["point"]})

    @step("at", "answers")
    def answered(s, at, answers):
        p = s.at(at, "objected")
        s.base(sorted(answers) == p["missing"])
        p["got"].update({i: s.unsealed(p, i, *x, p["parcels"][i][2], True) for i, x in answers.items()})
        return s.points(p, s.keeps("points after answers"))

    def points(s, p, tested=True):
        n, l, sid, f = s.net, p["point"], p["sid"], p["task"]["record"]["f"]
        pts = {i: [a + b for a, b in zip(n.stream(k, 2, "points", sid, i, l), p["parcels"][i][3])] for i, k in p["got"].items() if k}
        p["V"], p["stage"] = H("V", sid, p["P"], p["headers"], p["task"]["key"]), "complained"
        p["tag to"], p["tag from"] = {i: n.F(k or ZERO, "tag", sid, i, l) for i, k in p["got"].items()}, {i: n.F(p["made k"][i], "tag", sid, l, i) for i in p["got"]}
        if len(pts) < len(p["got"]) or tested and any(y[1] + y[0] * number(sid, i, p["headers"][i][0]) != through(p["headers"][i][1], l) for i, y in pts.items()):
            return s.out(complaint=True)
        pts[l] = p["own"]
        p["tape"] = [sum((pts[i][0] * pow(i, g, PRIME) for i in p["P"]), Lin()) for g in range(len(p["P"]) - f)]
        n.zero[p["V"]] = [sum((n.zero[H(sid, i, p["headers"][i])] * pow(i, g, PRIME) for i in p["P"]), Lin()) for g in range(len(p["tape"]))]
        return s.echo(p, "view", "echoed")

    def said(s, p, kind): return H("statement", kind, p["sid"], None if kind == "vote" else p["V"])
    def echo(s, p, kind, stage): p["stage"], p["said"] = stage, p["said"][-1:] + [s.said(p, kind)]; return s.out(tags={i: flow(32, k, s.said(p, kind)) for i, k in p["tag to"].items()})

    def quorum(s, p, kind, tags):
        c, x = p["task"]["record"], s.said(p, kind)
        s.base(1 + sum(i in p["tag from"] and (y == flow(32, p["tag from"][i], x) or s.net.valid(c["vks"][i - 1], y, "statement", x)) for i, y in tags.items()) >= c["T"])
        p["V"] = H(p["V"], "closed")

    @step("at", "statement")
    def attest(s, at, statement):
        p = s.at(at, "echoed", "voted", "using", "locked")
        s.base(statement in p["said"])
        return s.out(sig=s.sign(p["e"]["x"], "statement", statement))

    @step("at", "tags")
    def echoed(s, at, tags):
        p = s.at(at, "echoed")
        first = p["V"]
        s.quorum(p, "view", tags)
        [p.pop(k) for k in ("batch", "sigma", "spare", "made k", "got", "own") if k != "batch" or s.part("coins from link seed", True)]
        p["stage"], p["first"] = "locked", first
        s.keeps("memory only") or s.disk["saved"].update({at: copy.deepcopy(dict(p, e=None))})
        return s.out(done=True) if p["task"]["kind"] == "sign" else s.echo(p, "use", "using")

    @step("at", "msg", "signed?")
    def ask(s, at, msg, signed=None):
        p = s.at(at, "locked")
        t = p["task"]
        c = t["record"]
        good = [j for j, x in (signed or {}).items() if 1 <= j <= len(c["vks"]) and s.net.valid(c["vks"][j - 1], x, "approval", approval(c, t["key"], msg))]
        s.base(p["next"] < len(p["tape"]) and (("message", named(c), t["key"], msg) in s.disk["words"] or len(good) >= c["T"]))
        p["V"], p["msg"] = H(p["V"], msg), msg
        return s.echo(p, "use", "using")

    def flow_to(s, K, ct, sid, V, i, j):
        return s.net.stream(K, 1, "give", s.part("ct in gift", ct), s.part("batch in gift", sid), s.part("view in gift", V), s.part("giver in gift", i), s.part("newcomer in gift", j))[0]

    @step("at", "tags")
    def use(s, at, tags):
        p, n = s.at(at, "using"), s.net
        s.quorum(p, "use", tags)
        t, i = p["task"], p["point"]
        if t["kind"] == "sign":
            psi, p["next"], p["stage"] = p["tape"][p["next"]] + p["share"] * number(p["V"]), p["next"] + 1, "locked"
            s.corrupt or n.echoed.setdefault(p["msg"], set()).add(s.name)
            return s.out(psi=psi)
        if t["kind"] == "make":
            key = H("key", p["sid"], p["V"])
            n.zero[key] = n.zero[p["first"]][0]
            p.update(stage="made", made=dict(record=named(t["record"]), name=H("name", p["sid"], p["V"], key), key=key, value=p["tape"][0]))
            return s.out(name=p["made"]["name"], key=key)
        gifts = {}
        for j, ek in enumerate(t["next"]["eks"], 1):
            ct, K = n.encaps(ek, s.coins(p, ek), not s.corrupt)
            gifts[j] = ct, p["share"] + sum((p["tape"][k] * j ** (k + 1) for k in range(t["next"]["f"])), Lin()) + s.flow_to(K, ct, p["sid"], p["V"], i, j)
        sums = {j: H("gift", g) for j, g in gifts.items()}
        del s.mem[at]
        return s.out(sid=p["sid"], V=p["V"], sums=sums, gifts=gifts, sig=s.sign(p["e"]["x"], "given", H(digest(t), p["sid"], p["V"], sums)))

    @step("at")
    def vote(s, at): return s.echo(s.at(at, "echoed", "complained"), "vote", "voted")

    @step("at", "tags")
    def voted(s, at, tags):
        p = s.at(at, "voted")
        s.quorum(p, "vote", tags)
        del s.mem[at]
        return s.out(sigma=p["sigma"], coins=[] if s.keeps("no coins shown") else [s.coins(p, p["task"]["record"]["eks"][l - 1]) for l in p["made k"]])

    @step("task", "point", "sid", "V", "gifts")
    def take(s, task, point, sid, V, gifts):
        n, e, f = s.net, s.entry(task["next"], point), task["record"]["f"]
        s.need(word_to_take=("take", digest(task)) in s.disk["words"])
        s.base(valid(n, task) and not (e["shares"] or e["damaged"]))
        got = {i: x - s.flow_to(n.decaps(n.F(e["link"], "kem"), ct), ct, sid, V, i, point) for i, (sums, sig, (ct, x)) in gifts.items() if s.gave(task, sid, V, i, sums, sig) and sums[point] == H("gift", (ct, x))}
        some = next((x for x in map(dict, itertools.combinations(got.items(), f + 1)) if sum(through(x, i) == y for i, y in got.items()) > 2 * f), None)
        if not some:
            raise Refused("base")
        name = H("name", sid, V, task["key"])
        return s.keep([(e, dict(record=named(task["next"]), name=name, key=task["key"], value=through(some, 0)), "stored", H(name, named(task["next"])))])


class Peer(Party):
    """The host of a coordinator at the opening of a link."""

    def __init__(s, net, corrupt=False): super().__init__(net, "peer", corrupt); s.sk, s.lasting, s.link = s.fresh(), s.fresh(64), None; s.vk = net.keyed("sig", s.sk)
    part, base = Host.part, Host.base

    @step("nonce", "half", "vk")
    def answer(s, nonce, half, vk):
        s.challenge, s.exchange, s.named = s.fresh(), (half, s.fresh(64) if s.keeps("fresh part") else s.lasting), vk
        return dict(challenge=s.challenge, half=s.exchange[1], proof=s.net.sign(s.sk, "peer link", H("opening", nonce, s.part("exchange in proof", s.exchange), s.part("key in proof", vk))))

    @step("vk", "sig")
    def takes(s, vk, sig):
        """On the opening that it answered last. link holds the key under which it took the link, and the exchange."""
        s.need(named_key=vk == s.named)
        s.base(s.net.valid(vk, sig, "host link", H("opening", s.challenge, s.part("peer in text", s.vk), s.part("exchange in text", s.exchange)) if s.keeps("text hashed") else s.challenge))
        s.link = vk, s.exchange
        return True
