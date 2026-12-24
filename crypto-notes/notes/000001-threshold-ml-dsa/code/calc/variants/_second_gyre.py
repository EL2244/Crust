"""Hosts of Gyre for second_hosts_inputs.py. They take words and messages and make the tests of Table 5a in proofs/second-committees.md."""
from _second_parts import *

ZERO = bytes(32)
purpose = lambda c: H("purpose", c["label"], c["origin"], c["parent"], c["f"], c["T"], c["vks"])
named = lambda c: H("record", purpose(c), c["eks"])
digest = lambda t: H("task", t["kind"], named(t["record"]), t["name"], t["key"], t["next"] and named(t["next"]))
made = lambda sid, key: H("name", sid, key)


def valid(n, t):
    fit = lambda c: c["f"] >= 1 and 2 * c["f"] < c["T"] <= len(set(c["vks"])) == len(set(c["eks"])) == len(c["vks"]) == len(c["eks"]) == len(c["sigs"]) and all(n.valid(v, x, "link", e, purpose(c)) for v, e, x in zip(c["vks"], c["eks"], c["sigs"]))
    return fit(t["record"]) and (t["kind"] != "move" or fit(t["next"]) and (t["next"]["origin"], t["next"]["parent"]) == (t["name"], named(t["record"])))


class Host(Machine):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk.update(labels={})
        s.restart()

    def restart(s):
        s.mem = dict(members={})
        kinds, places, every = s.keeps("kinds stay"), s.keeps("places stay"), [w for e in s.disk["labels"].values() for w in e["words"]]
        for e in s.disk["labels"].values():
            words = e["words"] if places else every
            e["words"] = words + [("join", d) for _, d in words if not kinds]

    @act("label")
    def label(s, label):
        s.base(label not in s.disk["labels"])
        master = s.fresh()
        sk = s.net.F(master, "identity")
        s.disk["labels"][label] = dict(master=master, vk=s.net.keyed("sig", sk), link=None, share=None, words=[])
        s.out(vk=s.disk["labels"][label]["vk"])

    def sign(s, e, *m): return s.net.sign(s.net.F(e["master"], "identity"), *m)

    @act("com")
    def seed(s, com):
        e, n, fresh = s.disk["labels"].get(com["label"]), s.net, s.fresh()
        s.base(e and not e["link"] and e["vk"] in com["vks"])
        e["link"] = flow(32, "link seed", e["master"], purpose(com), fresh)
        n.rule((e["master"], fresh), e["link"])
        s.keeps("bytes wiped") or s.disk["left"].append(fresh)
        e["ek"] = n.keyed("kem", n.F(e["link"], "kem"))
        s.out(ek=e["ek"], sig=s.sign(e, "link", e["ek"], purpose(com)))

    def entry(s, c, point):
        e = s.disk["labels"].get(c["label"])
        if not e or not e["link"] or not 1 <= point <= len(c["vks"]) or (e["vk"], e["ek"]) != (c["vks"][point - 1], c["eks"][point - 1]):
            raise Refused("base")
        return e

    def held(s, t, point):
        e = s.entry(t["record"], point)
        s.base(e["share"] and (e["share"]["name"], named(e["share"]["record"]), e["share"]["key"]) == (t["name"], named(t["record"]), t["key"]))
        return e

    def keep(s, e, record, point, name, key, value):
        s.base(not e["share"])
        e["share"] = dict(record=record, point=point, name=name, key=key, value=value)

    @act("record", "point", "name", "key", "value")
    def first(s, record, point, name, key, value):
        """The end of an ideal key generation."""
        s.keep(s.entry(record, point), record, point, name, key, value)

    @act("record", "point", "name", "key", "value")
    def handed(s, record, point, name, key, value):
        """A share from another hand, which the host would write under its own seed."""
        s.need(own_output=False)
        s.keep(s.entry(record, point), record, point, name, key, value)

    def behind(s, t): return [e for e in s.disk["labels"].values() if e["share"] and all(e["share"]["record"][k] == t["next"][k] for k in ("origin", "parent"))]

    @act("kind", "task", "point")
    def word(s, kind, task, point):
        s.corrupt or s.net.words.append((kind, s.name, digest(task)))
        at = [s.held(task, point)] if kind == "join" else [s.entry(task["next"], point)] if kind == "take" else [e for e in s.behind(task) if e["share"]["point"] == point]
        s.base(at and (kind != "take" or not at[0]["share"]))
        [e["words"].append((kind, digest(task))) for e in at]

    def told(s, e, kind, t):
        words = e["words"] if s.keeps("word share") else [w for x in s.disk["labels"].values() for w in x["words"]] + s.disk["left"]
        words = [w for w in words if isinstance(w, tuple)]
        s.need(word_task=any(w[1] == digest(t) for w in words))
        words = [w for w in words if w[1] == digest(t) or not s.keeps("word task")]
        s.need(word_kind=any(w[0] == kind for w in words))
        s.base(words)

    @act("task", "point")
    def join(s, task, point):
        s.base(valid(s.net, task))
        e, seed = s.held(task, point), s.fresh()
        s.told(e, "join", task)
        hello = (H(seed), s.net.keyed("kem", s.net.F(seed, "spare")))
        s.mem["members"][hello[0]] = dict(e=e, task=task, point=point, seed=seed, hello=hello, share=e["share"]["value"], words=[], stage=0)
        s.out(point=point, hello=hello, sig=s.sign(e, "hello", digest(task), point, hello))

    def member(s, at, stage):
        m = s.mem["members"].get(at)
        if not m or m["stage"] != stage:
            raise Refused("base")
        m["stage"] += 1
        return m

    def sealed(s, m, ek, coins, value, *label):
        ct, ss = s.net.encaps(ek, coins)
        return ct, s.net.pad(ss, (value,), ct, *label)[0]

    @act("at", "hellos", "objections")
    def deal(s, at, hellos, objections):
        m, n = s.member(at, 0), s.net
        t, i = m["task"], m["point"]
        c = t["record"]
        s.base(c["T"] <= len(hellos) <= c["T"] + c["f"] and hellos[i][0] == m["hello"] and all(1 <= j <= len(c["vks"]) and n.valid(c["vks"][j - 1], x, "hello", digest(t), j, h) for j, (h, x) in hellos.items())
               and all(1 <= l <= len(c["vks"]) and 1 <= j <= len(c["vks"]) and n.valid(c["vks"][l - 1], x, "objection", c["eks"][l - 1], c["vks"][j - 1]) for (l, j), x in objections.items()))
        m["sid"], m["M"] = H("sid", digest(t), {j: h for j, (h, _) in hellos.items()}, sorted(objections)), sorted(hellos)
        m["spare"] = {j for l, j in objections if l == i}
        p = n.stream(m["seed"], c["f"] + 1, "row", m["sid"])
        n.dealt.setdefault(m["sid"], []).append(p[0])
        to = lambda l: (hellos[l][0][1], n.F(m["seed"], "coins", l)) if (l, i) in objections else (c["eks"][l - 1], n.F(m["e"]["link"], "coins", c["eks"][l - 1]))
        s.out(frm=i, sid=m["sid"], parcels={l: s.sealed(m, *to(l), sum((x * pow(l, k, PRIME) for k, x in enumerate(p)), Lin()), m["sid"], i, l) for l in hellos})

    @act("at", "parcels")
    def lock(s, at, parcels):
        m, n = s.member(at, 1), s.net
        s.base(sorted(parcels) == m["M"])
        dk = lambda j: n.F(m["seed"], "spare") if j in m["spare"] else n.F(m["e"]["link"], "kem")
        m["xi"] = sum((n.pad(n.decaps(dk(j), ct), (x,), ct, m["sid"], j, m["point"], off=True)[0] for j, (ct, x) in parcels.items()), Lin())

    @act("record", "name", "key", "msg")
    def approve(s, record, name, key, msg):
        s.corrupt or s.net.words.append(("approve", s.name, record, msg, name))
        [m["words"].append(msg) for m in s.fits("approval", [(m, m["task"]) for m in s.mem["members"].values()], record, name, key)]

    def fits(s, kind, among, record, name, key):
        """A host that drops the record finds the share by the key."""
        by = [x for x in among if (named(x[1]["record"]) == record if s.keeps(kind + " record") else x[1]["key"] == key)]
        if not by:
            raise Refused(kind + " record")
        fit = [x for x, y in by if y["name"] == name or not s.keeps(kind + " name")]
        if not fit:
            raise Refused(kind + " name")
        return fit

    @act("record", "name", "key", "msg")
    def endorse(s, record, name, key, msg):
        """A signed approval, under the identity key that the record lists."""
        s.corrupt or s.net.words.append(("approve", s.name, record, msg, name))
        fit = s.fits("signed", [(e, e["share"]) for e in s.disk["labels"].values() if e["share"]], record, name, key)
        [s.out(vk=e["vk"], sig=s.sign(e, "approval", named(e["share"]["record"]), e["share"]["key"], msg)) for e in fit]

    @act("at", "msg", "signed?")
    def echo(s, at, msg, signed=()):
        m = s.member(at, 2)
        t = m["task"]
        good = {v for v, x in signed if v in t["record"]["vks"] and s.net.valid(v, x, "approval", named(t["record"]), t["key"], msg)}
        s.base(msg in m["words"] or len(good) >= t["record"]["T"] if t["kind"] == "sign" else msg is None)
        m["msg"] = msg
        s.out(frm=m["point"], sig=s.sign(m["e"], "echo", m["sid"], msg))

    @act("at", "echoes")
    def use(s, at, echoes):
        m, n = s.member(at, 3), s.net
        t, i = m["task"], m["point"]
        s.base(len(echoes) >= t["record"]["T"] and all(j in m["M"] and n.valid(t["record"]["vks"][j - 1], x, "echo", m["sid"], m["msg"]) for j, x in echoes.items()))
        if t["kind"] == "sign":
            s.out(frm=i, psi=m["xi"] + m["share"] * challenge(m["sid"], m["msg"]))
        else:
            gifts = {j: s.sealed(m, ek, n.F(m["e"]["link"], "coins", ek), m["share"] + m["xi"] * j, m["sid"], i, j, "gift") for j, ek in enumerate(t["next"]["eks"], 1)}
            sums = {j: H(g) for j, g in gifts.items()}
            s.out(frm=i, sums=sums, gifts=gifts, sig=s.sign(m["e"], "given", digest(t), m["sid"], sums))
        del s.mem["members"][at]

    def gave(s, t, sid, i, sums, sig): return 1 <= i <= len(t["record"]["vks"]) and s.net.valid(t["record"]["vks"][i - 1], sig, "given", digest(t), sid, sums)

    @act("task", "point", "sid", "gifts")
    def take(s, task, point, sid, gifts):
        s.base(valid(s.net, task))
        e, n, f = s.entry(task["next"], point), s.net, task["record"]["f"]
        s.need(take_word=("take", digest(task)) in e["words"])
        s.base(len(gifts) == 2 * f + 1 and all(s.gave(task, sid, i, sums, x) and sums[point] == H(g) for i, (sums, x, g) in gifts.items()))
        got = {i: n.pad(n.decaps(n.F(e["link"], "kem"), ct), (x,), ct, sid, i, point, "gift", off=True)[0] for i, (_, _, (ct, x)) in gifts.items()}
        some = dict(list(got.items())[:f + 1])
        s.base(all(through(some, i) == y for i, y in got.items()))
        s.keep(e, task["next"], point, made(sid, task["key"]), task["key"], through(some, 0))
        s.out(point=point, receipt=s.sign(e, "stored", made(sid, task["key"]), named(task["next"])))

    def erase(s, e):
        s.disk["labels"] = {k: x if x is not e else dict(link=None, share=None, words=[]) for k, x in s.disk["labels"].items()}
        for rule, x in (("link seed goes", [e["link"]]), ("master goes", [e["master"]]), ("words go", e["words"])):
            if not s.keeps(rule) or rule == "master goes" and s.net.keep:
                s.disk["left"] += x
        if s.keeps("processes end"):
            s.mem["members"] = {k: m for k, m in s.mem["members"].items() if m["e"] is not e}

    @act("task", "sid", "givers", "receipts")
    def proof(s, task, sid, givers, receipts):
        n, nxt = s.net, task["next"]
        s.base(valid(n, task) and len(givers) == task["record"]["f"] + 1 and all(s.gave(task, sid, i, *x) for i, x in givers.items())
               and all(n.valid(v, receipts.get(j), "stored", made(sid, task["key"]), named(nxt)) for j, v in enumerate(nxt["vks"], 1)))
        c = task["record"]
        e = s.disk["labels"].get(c["label"])
        if e and e["link"] and not s.corrupt:
            if e["share"]:      # Rule A reads name and record
                goes = e["share"]["name"] == task["name"] and (not s.keeps("proof record") or named(e["share"]["record"]) == named(c))
            else:      # a seed with no name goes if the record lists both its keys
                goes = (e["vk"], e["ek"]) in zip(c["vks"], c["eks"]) if s.keeps("proof line") else e["ek"] in c["eks"]
            goes and s.erase(e)
        for e in s.behind(task):
            if e["share"]["record"]["label"] < nxt["label"] and not s.corrupt and (("erase", digest(task)) in e["words"] or not s.keeps("erase word")):
                s.erase(e)

    @act("label")
    def give_up(s, label):
        e = s.disk["labels"][label]
        s.base(not e["share"] and e["link"])
        s.erase(e)


def challenge(sid, msg): return int.from_bytes(H(sid, msg), "big") % (PRIME - 1) + 1
