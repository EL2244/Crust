"""Parties of graupel_deals_inputs.py: a dealer, receivers, an operator and a user. They take messages and make the tests of Table A in proofs/graupel.md that Table B names.

The opening key and its shares are linear forms. Signatures, the KEM and the signing engine are ideal, but anyone signs under a public key of zeros. A disk can lose a write, get a hole of zeros, or be cut inside an act.
The table rides on the send, the end takes two writes with a cut between them, a host stays silent at an ask on a record of another dealer, and keys of handshakes have no timeout.
"""
import itertools

from _second_parts import *

ZERO, PARTS = bytes(32), ("key", "polynomial", "pair keys", "coin keys", "table")
STOCK, VARIANT = (5, 25), (4, 26)      # a form names its constants, here the two ends of its window
kid_of = lambda gk: H("key", gk)      # gk = (handle, T, N, pk, hash of the table)
lohi = lambda a, b: (min(a, b), max(a, b))
sealed = lambda x: dict(body=x, sum=H("stored", x))


class Deals(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.clock, n.truth, n.started = 0, {}, 0
        n.tell(ZERO)
        n.sks[ZERO] = ZERO      # anyone signs under a public key of zeros, as in ML-DSA

    def wrap(n, key, kind, ends, cells, plainly=False):
        """A word on a link: its cells under pads, and one tag on kind, both ends, the deal and all bytes."""
        nonce = n.rng.bytes(32)
        cells = tuple(cells) if plainly else n.pad(key, cells, nonce)
        return dict(kind=kind, cells=cells, nonce=nonce, tag=H(key, kind, ends, cells, nonce))

    def shown(n, gk): return n.truth[gk[3]]["sk"] in n.close() or n.spans(n.truth[gk[3]]["ok"])


class Dealer(Machine):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.far, s.vk = net.pair("sig")      # the key of its paths, whose secrecy is a premise
        corrupt and net.tell(s.far)
        s.disk.update(count=sealed(0), used=[], deals={}, strings={}, rest={}, voids=[])
        s.slip, s.cut, s.old = {}, None, {}
        s.live = False      # True for a path to users that authenticates what is read at each show, with no stored signature
        s.restart()

    def restart(s):
        s.mem = dict(shakes={}, links={}, spent={}, left=[], reports={}, ends={}, sent={}, maps={})
        for name in list(s.disk["deals"]):
            if name in s.disk["strings"] and s.keeps("erasure at a start") or name in s.disk["voids"] and s.keeps("listed voids go at a start"):
                s.erase(name)
            elif s.disk["deals"][name].get("beside") and s.keeps("two versions void"):
                s.void(name)

    def backup(s): return copy.deepcopy(dict(s.disk, deals={}) if s.keeps("no open deal in a backup") else s.disk)

    def restore(s, disk):
        """A backup takes the place of the store. Under the note it hands no old bytes and counts no report."""
        s.disk = copy.deepcopy(disk)
        if s.keeps("note on a backup"):
            s.disk["deals"] = {}
        s.disk["note"] = True
        s.restart()

    @act("count", "used", "voids")
    def refill(s, count, used, voids):
        """The word that gives count and lists again. An entry of voids is a name, with the reply of this dealer if the ledger holds one."""
        x = s.disk["count"]
        s.need(no_lower_count=x["sum"] != H("stored", x["body"]) or count >= x["body"])
        s.disk["voids"] += [name for name, sig in voids if s.net.valid(s.vk, sig, "state", s.name, name, "void") or not s.keeps("voids from replies")]
        s.disk.update(count=sealed(count), used=list(used), note=False)

    def stop(s, at):
        if s.cut == at:
            s.cut = None
            s.restart()
            raise Refused("cut")

    def values(s, d):
        """All that a stored deal gives: key, table, group key and records."""
        n, x = s.net, d["seeds"]
        sk, ok = n.F(x["key"], "sk"), n.stream(n.F(x["key"], "ok"), 1)[0]
        pk = n.keyed("sig", sk)
        n.truth.setdefault(pk, dict(sk=sk, ok=ok, form=d["form"]))
        table = ("rows", H(x["table"]), pk, H(ok))
        gk = (H(table), d["T"], d["N"], pk, H(table))
        co, far = n.stream(x["polynomial"], d["T"] - 1), d["further"]
        pair = lambda i, j: ZERO if i == j else n.F(x["pair keys"], lohi(i, j))
        def record(i):
            head = dict(gk=gk, number=i, com=d["com"] and H(d["com"]), peers=tuple(range(1, d["N"] + 1)) + far)
            share = ok + sum((c * pow(i, k + 1, PRIME) for k, c in enumerate(co)), Lin()) if 1 <= i <= d["N"] or not s.keeps("no share outside") else Lin()
            own = n.F(x["coin keys"], i) if i not in far or s.keeps("a secret of its own") else ZERO
            return dict(head=head, cells=(share, own) + tuple(ZERO if i in far and j in far else pair(i, j) for j in head["peers"]))
        return gk, table, record

    def holders(s, d): return H(d["com"]) if d["com"] else d["names"]

    @act("form", "T", "N", "receivers", "com", "time", "cap")
    def start(s, form, T, N, receivers, com, time, cap):
        own, far = [r["number"] for r in receivers if r["party"]], [r["number"] for r in receivers if not r["party"]]
        s.need(no_start_under_the_note=not s.disk.get("note"), count_loads=s.disk["count"]["sum"] == H("stored", s.disk["count"]["body"]))
        count = s.disk["count"]["body"] if s.keeps("count apart") else len(s.disk["deals"]) + len(s.disk["strings"])
        s.need(sizes=2 <= T <= N <= 128, each_number=sorted(own) == list(range(1, N + 1)), own_numbers=not any(1 <= j <= N for j in far), distinct_numbers=len(set(far)) == len(far),
               committee_sizes=not com or (com["T"], len(com["keys"]), com["order"]) == (T, N, 0), new_committee=not com or H(com) not in s.disk["used"], cap=count < cap)
        s.disk["count"] = sealed(s.disk["count"]["body"] + s.keeps("count first"))
        com and s.disk["used"].append(H(com))
        s.net.started += 1
        seed = s.fresh() if s.keeps("fresh seed") else s.net.F(s.disk["id"], "seed", s.net.started)
        seed = s.old["seed"] = seed if s.keeps("seed once") else s.old.get("seed", seed)
        seeds = {k: s.net.F(seed, k) for k in PARTS}
        seeds.update({k: s.old[k] for k in PARTS[:4] if not s.keeps("new " + k) and k in s.old})
        s.old.update(seeds)      # read only where a rule is dropped
        names = tuple(next((r["host"] for r in receivers if r["party"] and r["number"] == i), None) for i in range(1, N + 1))
        d = dict(form=form, T=T, N=N, com=com, names=names, seeds=seeds, time=time, further=tuple(j for j in far if not 1 <= j <= N), sent={})
        name, (far, vk) = kid_of(s.values(d)[0]), s.net.pair("sig") if s.keeps("own key for the links") else (None, s.vk)
        d.update(far=far)
        d.update(map=receivers if s.keeps("map stored") else None, end=s.net.clock + time if s.keeps("end stored") else None)
        s.mem["maps"][name], s.mem["ends"][name] = receivers, s.net.clock + time
        s.write(name, d)
        s.out(name=name, vk=vk)

    def covered(s, d): return d if s.keeps("checksum covers the map") else dict(d, map=None)
    def write(s, name, d):
        if name in s.disk["deals"] and not s.keeps("old versions go"):
            s.disk["left"].append(copy.deepcopy(s.disk["deals"][name]))
        s.disk["deals"][name] = dict(body=d, sum=H("stored", s.covered(d)))

    def whole(s, name):
        s.base(name in s.disk["deals"] and name not in s.disk["strings"])
        x = s.disk["deals"][name]
        if s.keeps("checksum") and x["sum"] != H("stored", s.covered(x["body"])):
            s.void(name)
            raise Refused("checksum")
        return x["body"]

    def read(s, name):
        d = s.whole(name)
        s.base(d["map"] or name in s.mem["maps"])
        return dict(d, map=d["map"] or s.mem["maps"][name])

    def erase(s, name):
        d = s.disk["deals"].pop(name)["body"]
        s.keeps("secrets go") or s.disk["left"].append(list(d["seeds"].values()))
        keys = [s.mem[w].pop(k) for w in ("links", "spent", "shakes") for k in list(s.mem[w]) if k[0] == name]
        s.mem["maps"].pop(name, None)
        if not s.keeps("keys of links go"):
            s.mem["left"].append(keys)      # these keys of handshakes stay in memory
            s.disk["left"].append([d["far"], [r["key"] for r in d["map"] or ()]])

    def void(s, name):
        if not s.keeps("a void ends all"):
            d = s.disk["deals"][name]["body"]
            gk, table, record = s.values(d)
            s.disk["rest"][name] = dict(d=dict(d, seeds=None), want={r["host"]: (H("stored", record(r["number"])), H(table)) for r in d["map"]}, string=s.string(d, gk), links=dict(s.mem["links"]))
        s.disk["voids"].append(name)
        s.stop("listed")
        s.erase(name)

    @act("name", "receivers")
    def remap(s, name, receivers):
        """A word that changes the map, or that gives it again after a restart where the store holds none by rule."""
        d, stored = s.whole(name), s.keeps("map stored")
        own, far = ([r["number"] for r in receivers if r["party"] == p] for p in (True, False))
        s.need(map_stays=not stored and name not in s.mem["maps"], each_number=sorted(own) == list(range(1, d["N"] + 1)), own_numbers=not any(1 <= j <= d["N"] for j in far), distinct_numbers=len(set(far)) == len(far))
        s.mem["maps"][name] = receivers
        s.write(name, dict(d, map=receivers if stored else None, names=tuple(r["host"] for r in receivers if r["party"])))

    def entry(s, d, to):
        r = next((r for r in d["map"] if r["host"] == to[0] and r["number"] == to[1]), None)
        s.base(r)
        return r

    @act("name", "to")
    def open(s, name, to):
        d = s.read(name)
        s.entry(d, to)
        dk, ek = s.net.pair("kem")
        s.mem["shakes"][name, to] = dk
        s.out(dealer=s.name, name=name, holders=s.holders(d), number=to[1], ek=ek, sig=s.net.sign(d["far"] or s.far, "open", name, s.holders(d), to, ek))

    @act("name", "to", "ct", "sig")
    def accept(s, name, to, ct, sig):
        d, dk = s.read(name), s.mem["shakes"].get((name, to))
        s.base(dk)
        fits = lambda r: s.net.valid(r["vk"], sig, "accept", s.name, name, flow(32, "kem", dk), ct)
        s.need(other_end=fits(s.entry(d, to)) if s.keeps("key of the number") else any(map(fits, d["map"])))
        s.mem["spent"].setdefault((name, to), []).append(s.mem["links"].get((name, to)))      # Table A ends such a key at the word stored, the erasure or a start, and not at a later handshake
        s.mem["links"][name, to] = s.net.decaps(s.mem["shakes"].pop((name, to)), ct)

    def key(s, d, name, to):
        key = s.entry(d, to)["key"] or s.mem["links"].get((name, to))
        s.base(key)
        return key

    def string(s, d, gk, label="published"):
        fields = dict(form=d["form"] if s.forms("form in the string") else None, gk=gk, holders=s.holders(d) if s.forms("holders in the string") else None)
        return s.signed(fields, label)

    def signed(s, fields, label="published"): return dict(fields, sig=s.net.sign(s.far, label if s.forms("label") else "signed", fields))

    @act("name", "to")
    def send(s, name, to):
        d = s.read(name)
        key, sent = s.key(d, name, to), d["sent"] if s.keeps("mark durable") else s.mem["sent"].setdefault(name, {})
        at = to[1]      # marks and reports go by number, also where a dropped rule lets two receivers share one
        if sent.get(at) and s.keeps("one record for a number"):
            return s.out(**sent[at])      # the same sealed bytes, under a key that serves this record alone
        s.need(one_record_for_a_number=at not in sent)
        gk, table, record = s.values(d)
        j = s.slip.pop(at, at)      # a slip is a fault of the machine: another number, or a number of another open deal
        r = s.values(s.disk["deals"][j[0]]["body"])[2](j[1]) if isinstance(j, tuple) else record(j)
        word = dict(dealer=s.name, name=name, form=d["form"], number=to[1], head=r["head"], signed=s.string(d, gk, "handed"), table=table,
                    **s.net.wrap(key, "hand", (s.name, to, name, d["form"], r["head"]), r["cells"]))
        if not s.keeps("mark first"):
            s.out(**word)
            s.stop("sent")
        sent[at] = word if s.entry(d, to)["key"] else None
        s.write(name, dict(s.disk["deals"][name]["body"], sent=d["sent"]))
        if not s.keeps("count first") and len(sent) == len(d["map"]):
            s.disk["count"] = sealed(s.disk["count"]["body"] + 1)
        if s.keeps("mark first"):
            s.net.box.append(s.net.show(wire(word)))
            s.stop("sent")

    @act("name", "to")
    def ask(s, name, to): s.out(dealer=s.name, name=name, number=to[1], **s.net.wrap(s.key(s.read(name), name, to), "ask", (s.name, to, name), ()))

    @act("name", "to", "kind", "cells", "nonce", "tag")
    def hear(s, name, to, kind, cells, nonce, tag):
        """A report, a refusal, or the word that a record stands or that none does."""
        rest = s.disk["rest"].get(name)
        d = rest["d"] if rest else s.read(name)
        key = rest and rest["links"].get((name, to)) or s.key(d, name, to)
        s.need(tag_of_the_receiver=tag == H(key, kind, (to, s.name, name), cells, nonce))
        if kind == "stored":
            s.mem["links"].pop((name, to), None)
            if not s.keeps("a key for one record stays") and not rest:
                s.write(name, dict(s.disk["deals"][name]["body"], map=[dict(r, key=None) if (r["host"], r["number"]) == to else r for r in d["map"]]))
        elif kind == "refused":
            s.keeps("a refusal voids") and not rest and s.void(name)
        elif kind == "report":
            s.base(len(cells) == 2)
            got = s.net.pad(key, cells, nonce, off=True) if s.forms("private report") else cells
            if rest:
                want = rest["want"][to[0]]
            else:
                gk, table, record = s.values(d)
                want = H("stored", record(to[1])), H(table)
            if s.keeps("match record") and got[0] != want[0] or s.keeps("match table") and got[1] != want[1]:
                s.keeps("a mismatch voids") and not rest and s.void(name)
                raise Refused("match record" if got[0] != want[0] else "match table")
            seen = s.mem["reports"].setdefault(name, [])
            if to[1] not in seen or not s.keeps("each number once"):
                seen.append(to[1])

    @act("name")
    def astray(s, name):
        s.whole(name)
        s.keeps("a stray string voids") and s.void(name)

    @act("name")
    def tick(s, name):
        d = s.whole(name)
        end = d["end"] or s.mem["ends"].setdefault(name, s.net.clock + d["time"])
        s.net.clock > end and s.keeps("time") and s.void(name)

    @act("name")
    def end(s, name):
        rest = s.disk["rest"].get(name)
        d, seen = rest["d"] if rest else s.read(name), s.mem["reports"].get(name, [])
        own, far = ([j for j in seen if (j in d["further"]) == p] for p in (False, True))
        due = len({r["number"] for r in d["map"]} - set(d["further"]))
        s.base(len(own) >= min(d["T"], due))
        s.need(all_parties=len(own) >= due, further_receivers=len(far) >= len(set(d["further"])))
        string = rest["string"] if rest else s.string(d, s.values(d)[0])
        if not s.keeps("erasure first"):
            s.out(**string)
            s.stop("published")
        s.disk["strings"][name] = sealed({k: v for k, v in string.items() if k != "sig" or not s.live})
        s.stop("written")
        rest or s.erase(name)
        s.keeps("erasure first") and s.stop("published")
        s.out(**string)

    @act("name")
    def show(s, name):
        s.base(name in s.disk["strings"])
        x = s.disk["strings"][name]
        s.need(string_loads=x["sum"] == H("stored", x["body"]))
        s.out(**(s.signed(x["body"]) if s.live else x["body"]))

    @act("name")
    def state(s, name):
        loads = lambda x, y: x and x["sum"] == H("stored", y(x["body"]))
        word = "published" if loads(s.disk["strings"].get(name), dict) else "open" if loads(s.disk["deals"].get(name), s.covered) else "void" if name in s.disk["voids"] or not s.keeps("void by its entry") else "unknown"
        s.out(word=word, vk=s.vk, sig=s.net.sign(s.far, "state", s.name, name, word), dealer=s.name)


class Host(Machine):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.far, s.vk = net.pair("sig")
        corrupt and net.tell(s.far)
        s.disk.update(told={}, records={}, tables={})
        s.lose = False
        s.restart()

    def restart(s): s.mem = dict(links={}, handed={})

    @act("dealer", "vk", "com", "names", "number", "form", "sizes", "key")
    def tell(s, dealer, vk, com, names, number, form, sizes, key):
        """The word of its operator on a link. Places, their keys and bindings are those of the tables for hosts, and the toy takes them as passed."""
        s.disk["told"][dealer, H(com) if com else names, number] = dict(vk=vk, com=com, form=form, key=key, sizes=(com["T"], len(com["keys"])) if com else sizes)

    @act("dealer", "name", "holders", "number", "ek", "sig")
    def link(s, dealer, name, holders, number, ek, sig):
        told = s.disk["told"].get((dealer, holders, number))
        if not told:
            raise Refused("base")
        s.need(the_named_dealer=s.net.valid(told["vk"], sig, "open", name, holders, (s.name, number), ek))
        ct, key = s.net.encaps(ek, s.fresh())
        s.mem["links"][dealer, name, number] = dict(key=key, holders=holders, vk=told["vk"], under=told["vk"])
        s.out(ct=ct, sig=s.net.sign(s.far, "accept", dealer, name, ek, ct))

    def word(s, dealer, name, number, kind, ends, cells, nonce, tag):
        """The link under whose key the string passes."""
        links = [s.mem["links"].get((dealer, name, number))] + [dict(key=t["key"], holders=k[1], vk=t["vk"], under=H(t["key"])) for k, t in s.disk["told"].items() if (k[0], k[2]) == (dealer, number) and t["key"]]
        x = next((x for x in links if x and tag == H(x["key"], kind, ends, cells, nonce)), None)
        if not x:
            raise Refused("link")
        return x

    def say(s, x, dealer, name, number, kind, cells=()): s.out(**s.net.wrap(x["key"], kind, ((s.name, number), dealer, name), cells, not s.forms("private report")))
    def same(s, held, dealer, x): return held["dealer"] == dealer and (x["under"] in held["under"] or not s.keeps("key beside the record"))
    def sized(s, head): return 2 <= head["gk"][1] <= head["gk"][2] <= 128 or not s.keeps("sizes in the loader")
    def loads(s, x): return x["sum"] == H("stored", x["body"]) and s.sized(x["body"]["head"])
    def beside(s, x): return x["beside"] == H("stored", x["dealer"], x["holders"], x["form"], x["under"]) or not s.keeps("checksum beside the record")

    @act("dealer", "name", "form", "number", "head", "signed", "table", "kind", "cells", "nonce", "tag")
    def take(s, dealer, name, form, number, head, signed, table, kind, cells, nonce, tag):
        """The fields signed and table are for the network alone. The table comes by fetch."""
        x = s.word(dealer, name, number, "hand", (dealer, (s.name, number), name, form, head), cells, nonce, tag)
        told, at = s.disk["told"][dealer, x["holders"], number], (kid_of(head["gk"]), head["number"])
        record, com, held = dict(head=head, cells=s.net.pad(x["key"], cells, nonce, off=True)), told["com"], s.disk["records"].get(at)
        s.mem["handed"][dealer, name, head["number"]] = record
        try:
            s.base(at[0] == name and head["com"] == (com and H(com)) and len(cells) == len(head["peers"]) + 2)
            s.need(sizes_in_the_loader=s.sized(head), number_of_the_link=head["number"] == number, form_of_the_link=form == told["form"], sizes_at_the_host=head["gk"][1:3] == told["sizes"])
            if held and s.same(held, dealer, x) and s.loads(held) and s.beside(held) and held["body"] == record and (s.corrupt or s.keeps("an equal record")):
                return s.say(x, dealer, name, number, "stored")
            s.base(not held)
            s.base(not com or all(r["holders"] != x["holders"] or k[1] != number for k, r in s.disk["records"].items()))
        except Refused as e:
            s.net.refused.append((s.name, "take", e.args[0]))
            s.say(x, dealer, name, number, "refused")
            s.mem["links"].pop((dealer, name, number), None)
            told["key"] = None
            return
        under = x["vk"], x["under"]      # the public half of the dealer for this link, and the key that served this record
        if not s.lose:      # else the disk loses this write
            s.disk["records"][at] = dict(sealed(record), dealer=dealer, holders=x["holders"], form=told["form"], under=under, beside=H("stored", dealer, x["holders"], told["form"], under))
        s.lose = False
        s.say(x, dealer, name, number, "stored")
        s.mem["links"].pop((dealer, name, number), None)

    @act("at", "table")
    def fetch(s, at, table):
        known = [x["body"] for k, x in s.disk["records"].items() if k == at] + [r for k, r in s.mem["handed"].items() if k[1:] == at]
        if not known:
            raise Refused("base")
        want = known[0]["head"]["gk"][4]
        s.need(hash_of_the_table=H(table) == want)
        s.disk["tables"][H(table) if s.keeps("table under its hash") else want] = table

    @act("dealer", "name", "number", "kind", "cells", "nonce", "tag")
    def report(s, dealer, name, number, kind, cells, nonce, tag):
        x = s.word(dealer, name, number, "ask", (dealer, (s.name, number), name), cells, nonce, tag)
        held = s.disk["records"].get((name, number))
        named = lambda by, holders: holders if isinstance(holders, bytes) else (by, holders)      # with no committee the holders name the dealer
        s.need(own_dealer=not held or s.same(held, dealer, x), holders_at_a_report=not held or named(held["dealer"], held["holders"]) == named(dealer, x["holders"]))
        record = held and held["body"]
        if not s.keeps("report from the store"):
            record = s.mem["handed"].get((dealer, name, number), record)
        if not record:
            return s.say(x, dealer, name, number, "none")
        table = s.disk["tables"].get(record["head"]["gk"][4])
        s.base(table)
        s.need(load_before_a_report=not held or s.loads(held) and s.beside(held), table_before_a_report=H(table) == record["head"]["gk"][4])
        s.say(x, dealer, name, number, "report", (H("stored", record), H(table)))

    @act("at")
    def remove(s, at):
        x = s.disk["records"].pop(at, None)
        if x:
            s.disk["told"].pop((x["dealer"], x["holders"], at[1]), None)

    def load(s, at):
        x = s.disk["records"].get(at)
        s.base(x and s.loads(x) and H(s.disk["tables"].get(x["body"]["head"]["gk"][4])) == x["body"]["head"]["gk"][4])
        s.need(checksum_beside_the_record=lambda: s.beside(x))
        return x

    @act("at", "S", "msg")
    def sign(s, at, S, msg):
        """Its part of a session goes to the ideal engine, which shows the sum to nobody."""
        r, i = s.load(at)["body"], at[1]; s.base(all(1 <= j <= r["head"]["gk"][2] for j in S))
        pads = sum((s.net.stream(r["cells"][1 + j], 1, "pad", lohi(i, j), at[0], msg)[0] * (1 if i < j else -1) for j in S if j != i), Lin())
        s.net.parts.setdefault((at[0], S, msg), []).append(r["cells"][0] * lag(S, i) + pads)

    @act("at", "place", "column?")
    def answer(s, at, place, column=None):
        """The gate on an attempt whose range less cell is place: the response opens inside the window of the form."""
        form = s.load(at)["form"]
        low, high = form if s.keeps("column from the operator") else column or form
        if low <= place <= high:
            s.out(opened=place)


class Operator(Machine):
    """It removes the records of a deal that was given up. Its ledger names the dealer of these records."""

    def __init__(s, net, dealer, vk, published=()):
        super().__init__(net, "operator")
        s.disk.update(dealer=dealer, vk=vk, published=published, count=0)

    @act("event")
    def enter(s, event): s.disk["count"] += event == ("start" if s.keeps("the ledger counts starts") else "published")

    @act("name", "dealer", "vk", "word", "sig")
    def clear(s, name, dealer, vk, word, sig):
        if s.keeps("dealer of the record"):
            dealer, vk = s.disk["dealer"], s.disk["vk"]
        s.base(s.net.valid(vk, sig, "state", dealer, name, word))
        s.need(void_first=word == "void", not_published=name not in s.disk["published"])
        s.out(remove=name)


class User(Machine):
    def __init__(s, net, vk, form, sizes, holders):
        super().__init__(net, "user")
        s.disk.update(vk=vk, form=form, sizes=sizes, holders=holders)

    @act("form", "gk", "holders", "sig")
    def take(s, form, gk, holders, sig):
        s.need(path=s.net.valid(s.disk["vk"], sig, "published" if s.forms("label") else "signed", dict(form=form, gk=gk, holders=holders)), known_sizes=gk[1:3] == s.disk["sizes"],
               known_form=form == s.disk["form"] or not s.forms("form in the string"), known_holders=holders == s.disk["holders"] or not s.forms("holders in the string"))
        s.disk["key"] = gk


class Deal:
    """The network and the operators around one deal. hosts maps numbers to machines, and outside lists further receivers with their numbers, which by the rule are 0 or lie above N."""

    def __init__(g, net, T, hosts, D=None, com=True, lasting=False, form=STOCK, cap=9, time=10, N=None, outside=(), told=None, start=True):
        g.net, g.T, g.hosts, g.D, g.form = net, T, dict(hosts), D or Dealer(net, "dealer"), form
        g.N = N or len(g.hosts)
        g.com = com if isinstance(com, dict) else dict(T=T, order=0, keys=tuple(net.rng.bytes(32) for _ in range(g.N))) if com else None
        g.names = tuple(g.hosts[i].name if i in g.hosts else None for i in range(1, g.N + 1))
        g.all = [(i, h, True) for i, h in sorted(g.hosts.items())] + [(j, h, False) for j, h in outside]
        g.keys = {(h.name, i): net.rng.bytes(32) if lasting else None for i, h, _ in g.all}
        g.holders, g.word = H(g.com) if g.com else g.names, dict(form=form, T=T, N=g.N, com=g.com, time=time, cap=cap)
        g.name = g.table = g.string = None
        g.told, g.vk = told or form, g.D.vk
        start or [g.tell(i, h) for i, h, _ in g.all]
        start and g.start()

    def tell(g, i, h): h.tell(dealer=g.D.name, vk=g.vk, com=g.com, names=g.names, number=i, form=g.told, sizes=(g.T, g.N), key=g.keys.get((h.name, i)))
    def receivers(g, rows=None): return [dict(number=i, host=h.name, vk=None if g.keys.get((h.name, i)) else h.vk, key=g.keys.get((h.name, i)), party=p) for i, h, p in rows or g.all]

    def start(g):
        g.D.keeps("secret keys in private") or g.net.show(g.receivers())      # the channel of the word
        out = g.D.start(receivers=g.receivers(), **g.word)
        if out:
            g.name, g.vk = out[0]["name"], out[0]["vk"]
            [g.tell(i, h) for i, h, _ in g.all]
        return g.name

    def connect(g, i, h, signer=None):
        """A handshake for number i at the map's host h, which signer answers."""
        if g.keys.get((h.name, i)):
            return True
        a = g.D.open(name=g.name, to=(h.name, i))
        b = a and (signer(a[0]) if signer else h.link(**a[0]))
        return bool(b) and g.D.accept(name=g.name, to=(h.name, i), **b[0]) is not None

    def hand(g, i, h=None, back=True, table=True, drop=False):
        h = h or g.hosts[i]
        k = len(g.net.box)
        m = g.name and g.connect(i, h) and (g.D.send(name=g.name, to=(h.name, i)) or [x for x in g.net.box[k:] if "head" in x])
        if not m:
            return False
        if drop:
            return m[0]
        g.sent, g.table, g.gk = m[0], m[0]["table"], m[0]["head"]["gk"]
        r = h.take(**m[0])
        table and h.fetch(at=(g.name, m[0]["head"]["number"]), table=g.table)
        r and back and g.D.hear(name=g.name, to=(h.name, i), **r[0])
        return bool(r) and r[0]["kind"]

    def ask(g, i, h=None, back=1):
        h = h or g.hosts[i]
        m = g.name and g.connect(i, h) and g.D.ask(name=g.name, to=(h.name, i))
        r = m and h.report(**m[0])
        for _ in range(back if r else 0):
            g.D.hear(name=g.name, to=(h.name, i), **r[0])
        return bool(r) and r[0]["kind"]

    def clear(g, D=None, noted=False):
        """The operator asks D for the state, and removes all records if it may. Its ledger holds the key as published only if noted is set."""
        ok = Operator(g.net, g.D.name, g.D.vk, [g.name] * noted).clear(name=g.name, **(D or g.D).state(name=g.name)[0])
        ok and [h.remove(at=(g.name, i)) for i, h, _ in g.all if not h.corrupt]
        return bool(ok)

    def stray(g, i):
        """A fault outside all steps: record i reaches the adversary, and the operator sees it."""
        g.net.show(g.D.values(g.D.disk["deals"][g.name]["body"])[2](i))
        g.D.astray(name=g.name)

    def finish(g):
        out = g.name and (g.D.end(name=g.name) or g.D.show(name=g.name))
        g.string = out and out[-1]
        return g.string

    def run(g, skip=(), again=True):
        """Each receiver is handed its record and asked for its report."""
        rows = [(i, h) for i, h, _ in g.all if (i, h) not in skip and i not in skip]
        again and [g.hand(i, h) for i, h in rows]
        [g.ask(i, h) for i, h in rows]
        return g.finish()

    def wait(g, steps=11):
        g.net.clock += steps
        g.D.tick(name=g.name)

    def taken(g, string=None, form=None, holders=None):
        """The group key that a user takes from this string, or None."""
        u, string = User(g.net, g.D.vk, form or g.form, (g.com["T"], len(g.com["keys"])) if g.com else (g.T, g.N), holders or g.holders), string or g.string
        string and u.take(**string)
        return u.disk.get("key")

    def works(g, gk):
        """Some set of T honest parties gives the opening key to the engine."""
        honest = [(at[1], h) for h in g.hosts.values() if not h.corrupt for at in h.disk["records"] if at[0] == kid_of(gk)]
        for rows in itertools.combinations(sorted(honest, key=lambda r: r[0]), gk[1]):
            S, msg = tuple(i for i, _ in rows), g.net.rng.bytes(8)
            if rising(S):
                [h.sign(at=(kid_of(gk), i), S=S, msg=msg) for i, h in rows]
                parts = g.net.parts.get((kid_of(gk), S, msg), [])
                if len(parts) == len(S) and sum(parts, Lin()) == g.net.truth[gk[3]]["ok"]:
                    return True
        return False

    def shown(g, string=None):
        gk = g.taken(string)
        return bool(gk) and g.net.shown(gk)

    def lost(g):
        gk = g.taken()
        return bool(gk) and not g.works(gk)


def machines(net, N, bad=(), tag="h"): return {i: Host(net, tag + str(i), i in bad) for i in range(1, N + 1)}
def hole(D, name, part): D.disk["deals"][name]["body"]["seeds"][part] = ZERO
