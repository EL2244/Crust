"""Table A for glaze_counted_toy.py: description, deal, reservation, birth, load and Keys. A count that is missing reads as zero, so the tests are the only guard."""
from _counted_world import *


class Role(Party):
    def pick(s, rule, formed, sent):
        """The formed value, or the copy in the message if the rule is dropped."""
        return formed if s.keeps(rule) or sent is None else sent

    def built(s, rule):
        """A rule on the form of a string, which cheaters follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def rows(s, d):
        """Test (G0) on a description. Gives the numbers of its rows."""
        first = ROWS[d["rows"][0]]
        kind = lambda r: [ROWS[r][x] for x in ("T", "N", "form", "pools", "lanes", "U")]  # what (L2) compares in proofs/glaze-set-counts.md
        s.need(one_row=len(d["rows"]) == 1, one_class=all(kind(r) == kind(d["rows"][0]) for r in d["rows"]), rising_list=rising(d["sets"]), list_size=all(x < 2**first["N"] and x.bit_count() == first["T"] for x in d["sets"]),
               class_digest=d["cd"] == class_digest(d["rows"], d["sets"]))
        return {r: {**ROWS[r], **s.pick("numbers", {}, d.get("numbers"))} for r in d["rows"]}


class Dealer(Role):
    def __init__(s, net, desc, corrupt=False, copy=None):
        super().__init__(net, "dealer", corrupt)
        s.sk, s.vk = net.pair("sig")
        s.desc, s.did, s.halves, s.sealed, r = desc, H(desc), {}, {}, s.rows(desc)[desc["rows"][0]]
        while True:
            key = net.F(s.fresh(64), "deal", s.did)
            draw = lambda *a: net.F(key, *a)
            salt, own = draw("salt"), [draw("own", i) for i in range(r["N"])]
            pk, t, shares = net.ar.make(key, r, (own, salt), corrupt)
            pk, t = copy or (pk, t)
            s.record = dict(did=s.did, lst=0, salt=salt, pk=pk, t=t)
            two = lambda w, i: {j: draw(w, min(i, j), max(i, j)) for j in range(r["N"]) if j != i}
            s.bodies = [dict(number=i, own=own[i], seeds=two("seed", i), pair=two("pair", i), lasting=draw("lasting", i), share=shares[i]) for i in range(r["N"])]
            sets = sorted(served(desc, r))[:None if s.keeps("all rests") else 1]
            if all(net.ar.check(r, salt, i, [j for j in range(r["N"]) if x >> j & 1], s.bodies[i]) for x in sets for i in range(r["N"]) if x >> i & 1):
                break
        s.digest = H("reserve", s.vk, pk)

    def reserve(s, i, digest=None):
        m = dict(name=s.vk, did=s.did, digest=digest or s.digest)
        return dict(m, tag=s.net.sign(s.sk, "reserve", m, s.desc["ids"][i]))

    @step("number", "half", "sig", "vk?")
    def confirm(s, number, half, sig, vk=None):
        s.need(place=0 <= number < len(s.bodies), seal_once=number not in s.halves,
               signed_half=s.net.valid(s.pick("identity key", dict(enumerate(s.desc["ids"])).get(number), vk), sig, *confirmed(s, s.vk, s.did, s.digest, number, half)))
        s.halves[number] = half
        s.sealed.pop(number, None)
        return True

    @step("number")
    def hand(s, number):
        s.need(all_confirmed=len(s.halves) == len(s.desc["ids"]))
        for i in s.halves.keys() - s.sealed.keys():
            m = dict(zip(("ct", "box"), s.net.seal(s.halves[i], s.fresh(), (H(s.record), i), s.bodies[i])), name=s.vk, record=s.record, number=i)
            s.sealed[i] = dict(m, tag=s.net.sign(s.sk, "entry", m))
        return s.sealed.get(number)


def confirmed(s, name, did, digest, i, half):
    return "confirm", name if s.built("names dealer") else (), did, digest if s.built("names digest") else (), i, half


class Holder(Role):
    """One process of a host, on a disk that outlives it."""

    def __init__(s, net, disk):
        super().__init__(net, disk["name"], disk["corrupt"])
        s.disk, s.lie, s.place, s.seen = disk, {}, None, None if s.corrupt else net.seen
        disk["running"].append(s)  # the host's table of processes, which no loss of the disk clears
        s.empty()

    def empty(s): s.key, s.held, s.strings, s.tested, s.tables, s.runs, s.done, s.pools, s.words, s.flags = None, {}, {}, {}, {}, {}, {}, {}, set(), set()

    def hear(s, event, *a): return s.seen and s.key["record"]["pk"] == s.seen.pub[0] and getattr(s.seen, event)(*a)

    @step("name", "did", "digest", "tag")
    def reserve(s, name, did, digest, tag):
        k = s.disk
        s.need(listed_dealer=name in k["dealers"])
        if not s.net.valid(name, tag, "reserve", dict(name=name, did=did, digest=digest), k["id"][1]) or did not in k["descs"] or k["id"][1] not in k["descs"][did]["ids"]:
            raise Refused("reservation")
        s.rows(k["descs"][did])
        i = k["descs"][did]["ids"].index(k["id"][1])
        if (name, digest) not in k["reserved"]:
            k["reserved"][name, digest] = dict(did=did, number=i, pair=s.net.pair("kem"))
            s.net.tell(*k["reserved"][name, digest]["pair"][:s.corrupt])
        half = k["reserved"][name, digest]["pair"][1]
        return dict(number=i, half=half, sig=s.net.sign(k["id"][0], *confirmed(s, name, did, digest, i, half)))

    @step("name", "record", "number", "ct", "box", "tag")
    def take(s, name, record, number, ct, box, tag):
        k, g = s.disk, H("g", record["pk"])
        fits = [x for x in k["reserved"] if x[1] == H("reserve", x[0], record["pk"])]
        s.need(dealer_link=s.net.valid(name, tag, "entry", dict(ct=ct, box=box, name=name, record=record, number=number)), oldest_digest=fits and fits[0][0] == name,
               key_held=not any(x[0] == g for x in k["keys"]), lock_on_g=s.free(g, name))
        at = k["reserved"].get((name, H("reserve", name, record["pk"])))
        if not at or at["pair"][0] is None or record["did"] not in k["descs"] or record["lst"]:
            raise Refused("record")
        s.need(stored_did=record["did"] == at["did"])
        did, i = record["did"], at["number"]
        s.rows(k["descs"][did])
        body = s.net.unseal(at["pair"][0], ct, box, (H(record), i))
        if not body or body["number"] != i:
            raise Refused("seal")
        s.need(no_trace=(g, i) not in k["trace"], no_old_marks=(g, i) not in k["marks"])
        if s.keeps("end at taking"):  # section 11 of specs/glaze.md: a taking ends what a name whose entry is gone has left under g
            [p.end() for p in k["running"] if p.key and p.g == g and (g, p.deal) not in k["keys"]]
        k["keys"][g, name] = dict(did=did, record=record, body=body)
        s.born(g, i, did, body)
        if s.keeps("erase half"):
            at["pair"] = None, at["pair"][1]
        if s.seen:
            s.seen.flag("false entry", g == s.seen.g and body["own"] != s.seen.bodies[i]["own"])
        return True

    def free(s, g, name): return not any(x == g and y != name for x, y, _ in s.disk["shared"])

    def own(s, did, i):
        d = s.disk["descs"][did]
        return {x for x in served(d, ROWS[d["rows"][0]]) if x >> i & 1}

    def born(s, g, i, did, body):
        s.disk["marks"][g, i], s.disk["tag"][g, i] = dict.fromkeys(s.own(did, i), 0), H(body)
        s.disk["trace"].add((g, i))

    def read(s, g, i, key):
        """One reading of the marks from the disk, with its tests."""
        k = s.disk
        s.need(no_marks=(g, i) in k["marks"])
        s.need(whole_marks=set(k["marks"].get((g, i), ())) >= s.own(key["did"], i), marks_of_string=k["tag"][g, i] == H(key["body"]))
        return dict(k["marks"].get((g, i), {}))

    @step("g", "name")
    def load(s, g, name):
        k = s.disk
        if (g, name) not in k["keys"]:
            raise Refused("not held")
        key = k["keys"][g, name]
        i = key["body"]["number"]
        s.need(load_once=(g, i) not in s.held, lock=(g, i) not in k["lock"], lock_on_g=s.free(g, name))
        if (g, i) not in k["marks"] and not s.keeps("no marks"):
            s.born(g, i, key["did"], key["body"])
        marks, desc = s.read(g, i, key), k["descs"][key["did"]]
        row = {r: x | ({} if s.built("numbers") else desc.get("numbers", {})) for r, x in ROWS.items()} if s.corrupt else s.rows(desc)
        k["lock"][g, i], s.held[g, i], s.strings[g, i], s.last = s, marks, key, (g, i)
        k["shared"].append((g, name, s))
        if s.key is None or (s.g, s.i) == (g, i):  # of a second key the process holds the marks, and it takes no step on it here
            s.key, s.g, s.i, s.deal, s.row, s.desc = key, g, i, name, row, desc
        return True

    @step("g", "name")
    def drop_key(s, g, name):
        i = s.disk["keys"].pop((g, name))["body"]["number"]
        holder = s.disk["lock"].get((g, i), s)
        if s.keeps("drop clears"):  # the host ends the process that holds this name
            holder.end()
        elif holder is s:  # only pools, sessions, approvals and tables go
            kept = s.key, s.held, s.strings, s.tested, s.disk["lock"]
            s.end()
            s.key, s.held, s.strings, s.tested, s.disk["lock"] = kept
        if not s.keeps("drop keeps marks"):
            s.disk["marks"].pop((g, i)), s.disk["trace"].discard((g, i))

    def end(s):
        """The process ends. All that lies in memory is gone, and each block counts as dropped."""
        [s.retire(p, b) for p in [*s.pools.values(), *s.done.values()] for b in range(p["B"])]
        s.disk["lock"], s.disk["shared"] = {x: p for x, p in s.disk["lock"].items() if p is not s}, [x for x in s.disk["shared"] if x[2] is not s]
        s.empty()

    @step("row", "S")
    def keys(s, row, S):
        r, n = s.key and s.row.get(row), s.net
        if not r or s.i not in S or max(S) >= r["N"]:
            raise Refused("members")
        s.need(rising_set=rising(S), set_size=len(S) == r["T"], listed_set=not s.desc["sets"] or mask(S) in s.desc["sets"])
        s.need(weights_by_size=len(S) == r["T"])  # the weights of a rest are looked up by the size of S, and the class holds them for T members only
        rec, body = s.key["record"], s.key["body"]
        kappa = n.ar.check(r, rec["salt"], s.i, S, body)
        if kappa is None and not s.corrupt:  # nothing ties the kappa of a cheater to its rest
            s.hear("flag", "verdict")
            raise Refused("check")
        token, pair = H("kappa", body["own"], S), [body["lasting"] if j == s.i else body["pair"][j] for j in S]  # keys by place, the lasting key at the own one
        s.need(keys_differ=len(set(pair)) == len(S))
        n.kappa[token] = kappa
        s.tested[row, tuple(S)] = dict(kappa=kappa, token=token, pub=(rec["pk"], rec["t"]), pair=pair, deal=s.deal, scaled=n.ar.scaled(s.i, S, body["share"], s.built("one modulus")))
        return True

    @step("row", "file")
    def install(s, row, file):
        if s.key is None:
            raise Refused("not held")
        sn = H("steer", row, s.row[row], file)
        s.tables[sn] = row, file
        return sn
