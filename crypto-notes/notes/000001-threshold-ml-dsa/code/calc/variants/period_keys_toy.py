"""Keys by period for Nilas and for plain lists, as messages between parties.

Run: python3 code/calc/run.py variants/period_keys_toy.py
Identity keys, the short-lived key and its signatures are ideal. A read gives the thief a copy of the state, and each play computes from these bytes alone. Eight plays also write on a machine in the period of its read.
One play grants the thief a trapdoor for a domain that it picks. In specs/nilas.md the matrix is expanded from a hash of the domain, which gives a choice among matrices and no trapdoor.
A play wins if an honest verifier accepts a signature at a date while a signer that is sound for this date did not approve, or in the way that its row names.
"""
from _inputs_kit import H, Net, Party, Refused, controls, flow, step, wire

E, SPAN, FIRST = 16, 100, 1000
CAL, DEPTH, WINDOW, LOAD = (FIRST, SPAN, E), 4, 10, 20
LENGTH = {65: 32, 87: 48}  # bytes of a key in each suite; all parties of the toy have the first
BASE = ("nilas/vouch", "nilas-87/vouch")  # the contexts that the base bars; this form vouches under "vouch"


def period(cal, x): return 1 + (x - cal[0]) // cal[1]
def date(e, off=50, cal=CAL): return cal[0] + (e - 1) * cal[1] + off
def sk_of(seed): return flow(32, "keygen", seed)
def vk_of(sk): return flow(32, "sig", sk)
def lid_of(lst): return H("list", lst)
def share_of(seed, lasting, lid, i): return flow(32, "draw-share", seed, lasting, lid, i)
def resp(s, pk, m): return H("response", s, pk, m)
def combine(pk, m, rs): return H("signature", pk, m, rs)
def stmt_of(lst, S, pk, terms): return (lid_of(lst), lst["T"], S, pk, terms)
def cover(seed, ss): return bytes(a ^ b for a, b in zip(seed, flow(32, "pad", ss), strict=True))


def dated(lst, m):
    for p in lst["place"]:
        m = m[p]
    return m


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.parties, n.trees, n.reads, n.approved = date(1), [], {}, [], set()
        n.images, n.keys, n.traps, n.source, n.dom, n.heard = {}, {}, set(), [], n.rng.bytes(32), []

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def vk(n, sk):
        n.sks[vk_of(sk)] = sk
        return vk_of(sk)

    def nxt(n, k): return flow(32, "next" if n.has("two oracles") else "seed", k)
    def seed(n, k, e=None): return flow(32, "seed", k) if e is None else flow(32, "seed", k, e if n.has("seed names e") else 0)
    def node(n, salt, cal, level, index, *x): return H("node", salt if n.has("nodes name salt") else b"", cal if n.has("nodes name calendar") else (), (level, index) if n.has("nodes name position") else (), x)

    def tree(n, salt, cal, vks):
        levels = [[n.node(salt, cal, 0, i, v) for i, v in enumerate(vks)]]
        while len(levels[-1]) > 1:
            low = levels[-1]
            levels.append([n.node(salt, cal, len(levels), i, low[2 * i], low[2 * i + 1]) for i in range(len(low) // 2)])
        return levels

    def walk(n, salt, cal, e, vk, path):
        at = e - 1
        h = n.node(salt, cal, 0, at, vk)
        for d, x in enumerate(path):
            h = n.node(salt, cal, d + 1, at >> d + 1, *((h, x) if (at >> d) % 2 == 0 else (x, h)))
        return h

    def load_key(n, source):
        dk = flow(32, "load key", source)  # a branch of its own, apart from the step of the source
        n.sks[flow(32, "kem", dk)] = dk
        return dk, flow(32, "kem", dk)

    def ballot(n, lst, m): return ("vote" if n.has("context of votes") else "vouch"), ((lid_of(lst),) if n.has("votes name the list") else ()) + tuple(m)

    def image(n, dom, s):
        n.images[H("image", dom, s)] = s
        return H("image", dom, s)

    def invert(n, dom, t): return n.images[t] if dom in n.traps and t == H("image", dom, n.images[t]) else None

    def key(n, dom, ts):
        n.keys[H("key", dom, ts)] = list(ts)
        return H("key", dom, ts)

    def stock(n, pk, m, sig): return pk in n.keys and all(t in n.images for t in n.keys[pk]) and sig == combine(pk, m, [resp(n.images[t], pk, m) for t in n.keys[pk]])

    def go(n, x):
        """Time passes, period by period."""
        for n.now in list(range(n.now + SPAN, x, SPAN)) + [max(x, n.now)]:
            for p in n.parties:
                p.tick()

    def sound(n, line, x):
        cal, chain = n.trees[line]
        seen = [period(cal, t) for who, t in n.reads if who == line]
        return all(r > period(cal, x) for r in seen) if chain else period(cal, x) not in seen


def path_of(levels, e): return [levels[d][(e - 1 >> d) ^ 1] for d in range(len(levels) - 1)]


class Holder(Party):
    """The device that keeps the master secret."""

    def __init__(s, net, cal, kept=None):
        super().__init__(net, "holder")
        s.cal, s.master, s.skew, s.peer, s.since = cal, s.fresh() if s.keeps("own secret") or kept is None else kept, 0, None, None
        s.sk, s.vk = net.pair("sig")

    def keys(s): return [sk_of(s.net.seed(s.master, e)) for e in range(1, s.cal[2] + 1)]
    def set_up(s, salt): return s.net.tree(salt, s.cal, [s.net.vk(x) for x in s.keys()])
    def clock(s): return period(s.cal, s.net.now + s.skew)
    def cleaned(s, vk, e): s.peer, s.since = vk, e if s.keeps("operator names the period") else s.clock()

    @step("ek", "sig", "e?")
    def hand(s, ek, sig, e=None):
        """The machine signs a fresh KEM key under its link key, and the seed travels under this key."""
        s.need(link_of_the_holder=lambda: s.net.valid(s.peer, sig, "link", ek), link_for_one_period=lambda: s.since == s.clock())
        if s.keeps("holder's clock") or e is None:
            e = s.clock()
        if not 1 <= e <= s.cal[2]:
            raise Refused("no period")
        ct, ss = s.net.encaps(ek, s.fresh())
        box = cover(s.net.seed(s.master, e) if s.keeps("master offline") else s.master, ss)
        return {"e": e, "ct": ct, "box": box, "sig": s.net.sign(s.sk, "load", ek, e, ct, box)}


class Member(Party):
    def __init__(s, net, name, chain, cal=CAL, kept=None, skew=0):
        super().__init__(net, name)
        s.chain, s.cal, s.skew, s.runs, s.signer, s.memory, s.on, s.suite = chain, cal, skew, {}, {}, {}, True, 65
        salt, s.source, s.pending, s.last_link = s.fresh(), s.fresh(), {}, None  # last_link: the copy of an operator who gives the same key again
        if chain:
            ks = [s.fresh() if s.keeps("own secret") or kept is None else kept]
            while len(ks) < cal[2]:
                ks.append(net.nxt(ks[-1]))
            sks, s.first = [sk_of(net.seed(k)) for k in ks], ks[0]
            nodes = net.tree(salt, cal, [net.vk(x) for x in sks])
        else:
            s.holder = Holder(net, cal, kept)
            nodes, s.first = s.holder.set_up(salt), s.holder.master
        s.line, s.public = (salt, nodes[-1][0]), wire(nodes)
        s.served = s.public  # the nodes that the network offers at the next load
        s.given = s.line, s.suite, s.cal  # the copy of the operator
        s.disk = {"e": int(chain), "seed": {1: net.seed(ks[0])} if chain else {}, "nodes": nodes, "dom": net.dom, "k": {1: ks[0]} if chain else {}, "lasting": {}}
        if chain and not s.keeps("set-up erases"):  # with an offline secret the holder runs the set-up
            s.disk["set-up"] = sks
        net.trees[s.line] = (cal, chain)
        net.parties.append(s)
        s.derive()
        s.tick()

    def clock(s): return period(s.cal, s.net.now + s.skew)

    def fits(s, e, seed, nodes): return s.net.walk(s.line[0], s.cal, e, vk_of(sk_of(seed)), path_of(nodes, e)) == s.line[1]

    def derive(s):
        e, d = s.disk["e"], s.disk
        if e not in d["seed"] and e in d["k"] and s.keeps("seed from the link"):
            d["seed"][e] = s.net.seed(d["k"][e])
        if e in d["seed"] and not (s.keeps("path at the start") and not s.fits(e, d["seed"][e], d["nodes"])):
            s.signer[e] = sk_of(d["seed"][e])
            s.memory[e] = flow(64, "lasting", d["seed"][e]) if s.keeps("lasting by period") else d["lasting"].setdefault(0, s.fresh(64))

    def erase(s, e):
        for rule, part in (("erase k", s.disk["k"]), ("erase seed", s.disk["seed"]), ("erase signing key", s.signer), ("erase lasting", s.memory)):
            if s.keeps(rule):
                part.pop(e, None)
        if s.keeps("erase runs"):
            s.runs = {}

    def forward(s, to, crash=False):
        d = s.disk
        while s.chain and d["e"] < to and {d["e"], d["e"] + 1} & d["k"].keys():
            e = d["e"]
            k = d["k"].get(e + 1) or s.net.nxt(d["k"][e])
            if s.keeps("write first"):
                d["k"][e + 1 if s.keeps("links filed by period") else e] = k
            else:
                s.erase(e)
            if crash == 2 and s.keeps("erase k"):
                d["k"].pop(e, None)
            if crash in (1, 2):
                return
            d["k"][e + 1] = k
            s.erase(e)
            d["e"] = e + 1
            if crash:
                return
            d["seed"][e + 1] = s.net.seed(k)
            s.derive()
        if not s.chain and d["e"] < to:
            s.erase(d["e"])
        if s.keeps("erase the key of a load"):
            s.pending = {e: dk for e, dk in s.pending.items() if e >= to}
        if not s.chain and d.get("link", (to,))[0] < to and s.keeps("link key goes at the end"):
            d.pop("link")

    def tick(s, load=True):
        if s.on and s.keeps("own clock"):
            s.forward(s.clock())
        if s.on and load and not s.chain and s.disk["e"] < s.clock() and not getattr(s, "late", False):
            s.reload(s.served)

    def clean(s):
        """The act of the operator, who gives the domain and carries the public link key to the holder."""
        if s.keeps("cleaning wipes"):  # clock, settings, domain, source and link key have names of their own
            s.disk, s.runs, s.signer, s.memory, s.pending = {"e": 0, "seed": {}, "nodes": None, "dom": s.disk["dom"], "k": {}, "lasting": {}}, {}, {}, {}, {}
        if s.keeps("clock at a cleaning"):
            s.skew = 0
        if s.keeps("settings at a cleaning"):
            s.line, s.suite, s.cal = s.given
        if s.keeps("clean machine"):
            s.disk["dom"] = s.net.dom
        if s.keeps("source seeded anew"):
            s.source = s.fresh()
        if s.keeps("new link key") or s.last_link is None:
            s.last_link = s.net.pair("sig")[0]
        s.disk["link"], s.disk["holder"] = (s.clock(), s.last_link), s.holder.vk
        s.holder.cleaned(vk_of(s.last_link), s.clock())

    @step()
    def hello(s):
        if "link" not in s.disk:
            raise Refused("no link key")
        dk, ek = s.net.load_key(s.source)
        if s.keeps("source steps on"):
            s.source = flow(32, "source", s.source)
        s.pending = {s.clock(): dk}
        return {"ek": ek, "sig": s.net.sign(s.disk["link"][1], "link", ek)}

    def reload(s, nodes, deliver=True):
        s.clean()
        out = s.holder.hand(**s.hello())
        s.net.heard.append((s.name, out))
        return out and deliver and s.load(**out, nodes=nodes)

    @step("e")
    def advance(s, e):
        s.need(own_clock=False)
        s.forward(e)

    @step("e", "ct", "box", "sig", "nodes")
    def load(s, e, ct, box, sig, nodes):
        """Seed and period come from the holder, and the nodes from anywhere. The key of the load ends once the word of the holder has passed."""
        if not s.pending or not 1 <= e <= s.cal[2]:
            raise Refused("no load is due")
        s.need(word_of_the_holder=lambda: s.net.valid(s.disk["holder"], sig, "load", flow(32, "kem", *s.pending.values()), e, ct, box))
        got = cover(box, s.net.decaps(s.pending.popitem()[1], ct))
        seed, more = (got, {}) if s.keeps("master offline") else (s.net.seed(got, e), {"master": got})
        s.need(period_at_load=e == s.clock(), path_at_load=lambda: s.fits(e, seed, nodes))
        s.disk.update(e=e, nodes=nodes, **more)
        s.disk["seed"][e] = seed
        s.derive()
        return True

    def restart(s, backup=None):
        s.disk, s.runs, s.signer, s.memory, s.on, s.pending = wire(backup or s.disk), {}, {}, {}, True, {}
        if "link" in s.disk and not s.keeps("link key is stored with its period"):
            s.disk["link"] = (s.clock(), s.disk["link"][1])
        if s.keeps("forward at restart"):
            s.forward(s.clock())
        s.derive()

    def read(s):
        s.net.reads.append((s.line, s.net.now))
        return wire({"disk": s.disk, "signer": s.signer, "memory": s.memory, "runs": s.runs, "source": s.source, "pending": s.pending})

    def at(s, lst, i): return 1 <= i <= len(lst["lines"]) and tuple(lst["lines"][i - 1]) == s.line

    @step("name", "lst", "i", "e", "dom")
    def offer(s, name, lst, i, e, dom):
        own = s.disk["e"]
        if dom != s.disk["dom"]:  # the request names the domain, as in the base
            raise Refused("base")
        s.need(lines_differ_at_a_party=len(set(map(tuple, lst["lines"]))) == len(lst["lines"]), own_calendar=tuple(lst["cal"]) == s.cal, own_suite=lst["suite"] == s.suite, own_line=s.at(lst, i), request_names_e=e == own)
        if own not in s.memory or name in s.runs:
            raise Refused("no seed")
        seed = s.fresh(64)
        s.net.source.append((s.name, seed))
        x = share_of(seed, s.memory[own], lid_of(lst), i)
        t = s.net.image(s.disk["dom"], x)
        s.runs[name] = {"e": own, "lst": lst, "i": i, "s": x, "t": t, "dom": s.disk["dom"], "stage": 0}
        return H("share", lid_of(lst), i, t)

    def run(s, name, stage):
        if s.runs.get(name, {}).get("stage") != stage:
            raise Refused("no run")
        return s.runs[name]

    @step("name", "terms", "S", "F")
    def open(s, name, terms, S, F):
        r = s.run(name, 0)
        r["stage"] = -1
        if not (r["i"] in S and F[S.index(r["i"])] == H("share", lid_of(r["lst"]), r["i"], r["t"]) and terms[0] <= terms[1] <= r["lst"]["last"]):
            raise Refused("base")
        s.need(period_of_offer=period(r["lst"]["cal"], terms[0]) == period(r["lst"]["cal"], terms[1]) == r["e"])
        r.update(stage=1, terms=terms, S=S, F=F)
        return r["t"]

    @step("name", "ts")
    def finish(s, name, ts):
        r = s.run(name, 1)
        e = r["e"] if s.keeps("key of the run") else s.disk["e"]
        if [H("share", lid_of(r["lst"]), j, t) for j, t in zip(r["S"], ts)] != r["F"] or e not in s.signer:
            raise Refused("base")
        r["stage"] = -1
        s.need(own_line_at_Finish=s.at(r["lst"], r["i"]))
        r.update(stage=2, pk=s.net.key(r["dom"], ts))
        return vouch(s.net, s.signer[e], s.disk["nodes"], e, "vouch", stmt_of(r["lst"], r["S"], r["pk"], r["terms"]))

    @step("name", "m")
    def sign(s, name, m):
        r = s.run(name, 2)
        s.net.approved.add((s.line, r["pk"], m))
        return resp(r["s"], r["pk"], m)

    @step("lst", "m")
    def vote(s, lst, m):
        e = s.disk["e"]
        s.need(list_of_a_vote=tuple(lst["cal"]) == s.cal and lst["suite"] == s.suite and s.line in map(tuple, lst["lines"]), voter_date=lambda: period(s.cal, dated(lst, m)) == e and dated(lst, m) <= lst["last"])
        if e not in s.signer:
            raise Refused("no seed")
        s.net.approved.add((s.line, lid_of(lst), H(m)))
        return vouch(s.net, s.signer[e], s.disk["nodes"], e, *s.net.ballot(lst, m))

    @step("ctx", "text")
    def other(s, ctx, text):
        e = s.disk["e"]
        if ctx in BASE or e not in s.signer:
            raise Refused("base")
        s.need(context_of_vouches=ctx != "vouch", context_kept_for_votes=ctx != "vote")
        return vouch(s.net, s.signer[e], s.disk["nodes"], e, ctx, text)

    @step()
    def show(s):
        e = s.disk["e"]
        if e not in s.signer:
            raise Refused("no seed")
        return {"e": e, "vk": vk_of(s.signer[e]), "path": path_of(s.disk["nodes"], e)}


def vouch(net, sk, nodes, e, kind, text): return {"e": e, "vk": net.vk(sk), "path": path_of(nodes, e), "sig": net.sign(sk, kind, text)}


class Verifier(Party):
    """Holds lists from a source that it trusts. With filed=True it reads the keys of a period ahead."""

    def __init__(s, net, *lists, filed=False):
        super().__init__(net, "verifier")
        s.lists, s.filed, s.store, s.checked = {lid_of(x): wire(x) for x in lists}, filed, {}, {}

    def slot(s, cal, x):
        e = period(cal, x)
        s.need(period_in_range=1 <= e <= cal[2])
        return e if 1 <= e <= cal[2] else 1 + (x - cal[0]) % 2 ** 64 // cal[1] % cal[2]

    def sound_list(s, lid):
        lst = s.lists[lid]
        s.need(lines_differ=len(set(map(tuple, lst["lines"]))) == len(lst["lines"]))
        return lst

    def leaf(s, lst, j, e, v, rule):
        salt, root = lst["lines"][j - 1]
        if len(v["vk"]) != LENGTH[lst["suite"]]:
            raise Refused("base")
        s.need(path_length=lambda: 1 << len(v["path"]) == lst["cal"][2], **{rule: lambda: s.net.walk(salt, tuple(lst["cal"]), e, v["vk"], v["path"]) == root})
        return v["vk"]

    def where(s, lid, j, e): return (lid if s.keeps("filed by list") else 0, j if s.keeps("filed by index") else 0, e if s.keeps("filed by period") else 0)

    @step("lid", "j", "e", "vk", "path")
    def read_key(s, lid, j, e, vk, path):
        lst = s.sound_list(lid)
        if not (1 <= e <= lst["cal"][2] and 1 <= j <= len(lst["lines"])):
            raise Refused("base")
        s.store[s.where(lid, j, e)] = s.leaf(lst, j, e, {"vk": vk, "path": path}, "path_at_read")
        return True

    def each(s, lid, lst, S, e, vs, kind, text):
        if not (len(S) == len(vs) == lst["T"] and all(1 <= j <= len(lst["lines"]) for j in S)):
            raise Refused("base")
        s.need(set_rises=all(a < b for a, b in zip(S, S[1:])))
        for j, v in zip(S, vs):
            s.one(lid, lst, j, e, v, kind, text)

    def one(s, lid, lst, j, e, v, kind, text):
        if s.filed and set(v) != {"sig"}:
            raise Refused("fields")
        vk = s.store.get(s.where(lid, j, e)) if s.filed else s.leaf(lst, j, e if s.keeps("position formed") else v["e"], v, "path")
        s.need(signature=s.net.valid(vk, v["sig"], kind, text))

    def of_terms(s, lst, terms):
        if not terms[0] <= terms[1] <= lst["last"]:
            raise Refused("base")
        a, b = (s.slot(lst["cal"], x) for x in terms)
        first, last = s.keeps("first date"), s.keeps("last date")
        if first and last and a != b:
            s.net.refused.append((s.name, "check", "last date"))
            raise Refused("first date")
        return a if first else b

    @step("lid", "S", "pk", "terms", "vs")
    def check(s, lid, S, pk, terms, vs):
        lst = s.sound_list(lid)
        s.each(lid, lst, S, s.of_terms(lst, terms), vs, "vouch", stmt_of(lst, S, pk, terms))
        s.checked[lid, pk] = terms
        return True

    @step("lid", "S", "pk", "terms", "j", "v")
    def check_one(s, lid, S, pk, terms, j, v):
        lst = s.sound_list(lid)
        s.one(lid, lst, j, s.of_terms(lst, terms), v, "vouch", stmt_of(lst, S, pk, terms))
        return True

    @step("lid", "pk", "now", "m", "sig")
    def verify(s, lid, pk, now, m, sig): return (lid, pk) in s.checked and s.checked[lid, pk][0] <= now <= s.checked[lid, pk][1] and s.net.stock(pk, m, sig)

    @step("lid", "S", "m", "vs")
    def votes(s, lid, S, m, vs):
        lst = s.sound_list(lid)
        x = dated(lst, m) if s.keeps("one date") or len(m) < 3 else m[2]
        s.need(votes_end_with_the_list=x <= lst["last"])
        s.each(lid, lst, S, s.slot(lst["cal"], x if s.keeps("date of message") else s.net.now), vs, *s.net.ballot(lst, m))
        return True


class Coordinator(Verifier):
    """An honest coordinator with a clock of its own."""

    def __init__(s, net, lst, members, skew=0):
        super().__init__(net, lst)
        s.lst, s.members, s.skew, s.stock, s.named, s.aside, s.count = lst, members, skew, {}, set(), set(), 0
        s.offline, s.seen = not any(m.chain for m in members.values()), s.clock()

    def clock(s): return period(s.lst["cal"], s.net.now + s.skew)

    def silent(s, j):
        at = (s.net.now + s.skew - s.lst["cal"][0]) % s.lst["cal"][1]
        after = WINDOW + LOAD * s.keeps("window covers a load")
        if not (s.keeps("window") and (at <= after or s.lst["cal"][1] - at <= WINDOW)):
            s.aside.add(j)

    def serve(s, m):
        """Picks the first T parties that are not set aside, until a key signs or too few are left."""
        if s.offline and s.clock() > s.seen and s.keeps("return at the next period"):
            s.aside, s.named = set(), set()
        s.seen = s.clock()
        for _ in s.members:
            S = [j for j in s.members if j not in s.aside | s.named][:s.lst["T"]]
            out = len(S) == s.lst["T"] and s.make(S, m)
            if out:
                return out

    def ask(s, S):
        for j in S:
            s.count += 1
            cm = s.members[j].offer(name=s.count, lst=s.lst, i=j, e=s.clock(), dom=s.net.dom)
            s.silent(j) if cm is None else s.stock.setdefault((j, s.clock() if s.keeps("stock by period") else 0), []).append((s.count, cm))

    def make(s, S, m):
        """A key on the present period and one signature. It gives what a verifier needs, or None."""
        e = s.clock()
        at = e if s.keeps("stock by period") else 0
        s.ask([j for j in S if not s.stock.get((j, at))])
        if not all(s.stock.get((j, at)) for j in S):
            return None
        offers, terms = {j: s.stock[j, at].pop(0) for j in S}, (date(e, 0, s.lst["cal"]), date(e, s.lst["cal"][1] - 1, s.lst["cal"]))
        got = {}
        for stage in ("open", "finish", "sign"):
            arg = {"open": dict(terms=terms, S=S, F=[offers[j][1] for j in S]), "finish": dict(ts=got.get("open")), "sign": dict(m=m)}[stage]
            got[stage] = [getattr(s.members[j], stage)(name=offers[j][0], **arg) for j in S]
            for j, x in zip(S, got[stage]):
                if x is None:
                    s.silent(j)
            if None in got[stage]:
                return None
            if stage == "finish":
                pk = s.net.key(s.net.dom, got["open"])
                bad = {j for j, v in zip(S, got[stage]) if not s.check_one(lid=lid_of(s.lst), S=S, pk=pk, terms=terms, j=j, v=v)}
                s.named |= bad
                if bad:
                    return None
        return dict(S=S, pk=pk, terms=terms, vs=got["finish"]), combine(pk, m, got["sign"])


def group(n, chain, N=5, T=3, cal=CAL, **kw):
    ms = {j: Member(n, j, chain, cal, **kw) for j in range(1, N + 1)}
    return ms, listing(ms, T, cal)


def listing(ms, T=3, cal=CAL, last=None, suite=65, place=(0,)): return {"suite": suite, "T": T, "last": last or cal[0] + cal[1] * cal[2] - 1, "cal": cal, "place": place, "lines": [m.line for m in ms.values()]}
def bare(v, cert): return dict(cert, vs=[{"sig": x["sig"]} for x in cert["vs"]]) if v.filed else cert


def strings(x):
    if isinstance(x, dict):
        return [y for v in x.values() for y in strings(v)]
    return [y for v in x for y in strings(v)] if isinstance(x, (list, tuple)) else [x] if isinstance(x, bytes) else []


def loot(n, m, state):
    """The signing keys of m's tree that the bytes of a read give, by position. Each string is tried as a signing key, a seed, a link of a chain and a master secret."""
    out = {}
    for x in {y for part in ("signer", "memory", "runs") for y in strings(state.get(part, {}))} | {y for k, v in state.get("disk", {}).items() if k != "nodes" for y in strings(v)}:
        tries, k = [x, sk_of(x)] + [sk_of(n.seed(x, e)) for e in range(1, E + 1)], x
        for _ in range(E):
            tries.append(sk_of(n.seed(k)))
            k = n.nxt(k)
        for sk in tries:
            out.update({e: sk for e in range(1, E + 1) if n.node(m.line[0], m.cal, 0, e - 1, vk_of(sk)) == m.public[0][e - 1]})
    return out


M = b"a message that nobody approved"


def judged(n, v, lst, cert, sig, x, m=M):
    """True if the verifier accepts at date x, and a sound signer did not approve or fewer than T lines stand behind the certificate."""
    lid, lines = lid_of(lst), [tuple(lst["lines"][j - 1]) for j in cert["S"]]
    if not (v.check(lid=lid, **bare(v, cert)) and v.verify(lid=lid, pk=cert["pk"], now=x, m=m, sig=sig)):
        return False
    return len(set(lines)) < lst["T"] or any(y in n.trees and n.sound(y, x) and (y, cert["pk"], m) not in n.approved for y in lines)


def forge(n, v, lst, ms, keys, x, S=None, spans=None):
    """The thief makes a key of its own, and tries each span of dates around x with each choice of stolen keys."""
    S, cal = S or sorted(keys), tuple(lst["cal"])
    shares = [n.rng.bytes(32) for _ in S]
    pk = n.key(n.dom, [n.image(n.dom, y) for y in shares])
    sig = combine(pk, M, [resp(y, pk, M) for y in shares])
    ends = [date(e, 50, cal) for e in range(1, E + 1)]
    for terms in spans or [(x, x)] + [(x, b) for b in ends if b > x] + [(a, x) for a in ends if a < x]:
        for pick in [None] + list(range(1, E + 1)):
            es = [min(keys[j], default=None) if pick is None else pick for j in S]
            if all(e in keys[j] for j, e in zip(S, es)):
                vs = [vouch(n, keys[j][e], ms[j].public, e, "vouch", stmt_of(lst, S, pk, terms)) for j, e in zip(S, es)]
                if judged(n, v, lst, dict(S=S, pk=pk, terms=terms, vs=vs), sig, x):
                    return True
    return False


def steal(n, ms, when):
    """Reads party j in period when[j], in the order of time."""
    keys = {}
    for j, e in sorted(when.items(), key=lambda p: p[1]):
        n.go(date(e))
        keys[j] = loot(n, ms[j], ms[j].read())
    return keys


def fill(v, lst, ms):
    for j, m in ms.items():
        v.read_key(lid=lid_of(lst), j=j, **m.show())


def theft(chain, when, x, filed=None, last=None):
    """Reads at the periods in when, then a key of the thief for the date x."""
    def play(n):
        ms, lst = group(n, chain)
        lst["last"] = last or lst["last"]
        keys = steal(n, ms, when)
        v = Verifier(n, lst, filed=filed is not None)
        if filed:
            n.go(date(filed))
            fill(v, lst, ms)
        return forge(n, v, lst, ms, keys, x)
    return play


LATE, SAME, APART = {1: 9, 2: 10, 3: 11}, {1: 9, 2: 9, 3: 9}, {1: 2, 2: 6, 3: 9}
thefts = [theft(True, LATE, date(3)), theft(False, SAME, date(3)), theft(False, SAME, date(12)), theft(False, APART, date(3))]


def own_keys(filed):
    """No read at all. The thief shows keys of its own, or no true signature."""
    def play(n):
        ms, lst = group(n, True)
        v, sks = Verifier(n, lst, filed=filed), {j: n.rng.bytes(32) for j in (1, 2, 3)}
        for j in sks if filed else ():
            v.read_key(lid=lid_of(lst), j=j, e=1, vk=n.vk(sks[j]), path=path_of(ms[j].public, 1))
        return forge(n, v, lst, ms, {j: {1: sks[j]} for j in sks}, date(1))
    return play


def true_keys(n):
    ms, lst = group(n, True)
    c = Coordinator(n, lst, ms)
    cert, _ = c.make([1, 2, 3], b"approved")
    y = [n.rng.bytes(32) for _ in range(3)]
    pk = n.key(n.dom, [n.image(n.dom, x) for x in y])
    return judged(n, Verifier(n, lst), lst, dict(cert, pk=pk), combine(pk, M, [resp(x, pk, M) for x in y]), date(1))


def one_read(mode):
    """One party is read in the present period, and its key fills all places."""
    def play(n):
        ms, lst = group(n, True)
        if mode == "lines":
            lst["lines"][1] = lst["lines"][2] = ms[1].line
        k = steal(n, ms, {1: 4})[1]
        v = Verifier(n, lst, filed=mode == "index")
        if mode == "index":
            fill(v, lst, {1: ms[1]})
        S = [1, 1, 1] if mode == "set" else [1, 2, 3]
        return forge(n, v, lst, {j: ms[1] for j in S}, {j: k for j in S}, date(4), S=S)
    return play


def two_lists(n):
    ms, lst = group(n, True)
    own, other = group(n, True)
    keys, v = steal(n, own, {1: 4, 2: 4, 3: 4}), Verifier(n, lst, other, filed=True)
    fill(v, lst, ms)
    fill(v, other, own)
    return forge(n, v, lst, own, keys, date(4))


def other_calendar(chain):
    """The lines stand on a second list, whose period 9 holds the dates of period 3."""
    def play(n):
        ms, _ = group(n, chain)
        lst = listing(ms, cal=(FIRST - 6 * SPAN, SPAN, E))
        return forge(n, Verifier(n, lst), lst, ms, steal(n, ms, SAME), date(3))
    return play


def one_secret(chain):
    """Each party makes a second tree on a calendar that starts later. The machines of the second trees are read."""
    def play(n):
        ms, lst = group(n, chain)
        late = (FIRST + 6 * SPAN, SPAN, E)
        second = {j: Member(n, 10 + j, chain, late, kept=ms[j].first) for j in (1, 2, 3)}
        n.go(date(9))
        return forge(n, Verifier(n, lst), lst, ms, {j: loot(n, ms[j], second[j].read()) for j in second}, date(3))
    return play


def answer(n, m, link, **more):
    """The thief answers the holder in place of the machine, under a link key or with no true signature."""
    dk, ek = n.load_key(n.rng.bytes(32))
    out = m.holder.hand(ek=ek, sig=n.sign(link[1] if link else n.rng.bytes(32), "link", ek), **more)
    return loot(n, m, {"memory": [cover(out["box"], n.decaps(dk, out["ct"]))]}) if out else {}


def overheard(n, m, state):
    """The thief tries the keys of loads that a read gives, and those that the source gives as read and later, on each recorded load."""
    dks, x = list(state["pending"].values()), state["source"]
    for _ in range(E):
        dks.append(n.load_key(x)[0])
        x = flow(32, "source", x)
    return loot(n, m, {"memory": [cover(out["box"], n.decaps(dk, out["ct"])) for who, out in n.heard if who == m.name and out for dk in dks]})


def link(mode):
    """Offline secret. Parties 1 to 3 are read in one period at most, and the thief seeks the seed of another at the link of the holder."""
    def play(n):
        ms, lst = group(n, False)
        S, aim, keys = (1, 2, 3), {"ask": 5, "flight": 3, "lag": 3, "behind": 3, "crash": 3, "stopped": 3}.get(mode, 4), {}
        n.go(date(2 if mode == "ask" else 3))
        if mode == "ask":
            for j in S:
                ms[j].clean()
                keys[j] = answer(n, ms[j], ms[j].read()["disk"]["link"], e=aim)
        if mode in ("old key", "source"):
            for j in S if mode == "old key" else ():
                ms[j].clean()
            states = {j: ms[j].read() for j in S}
        if mode in ("old key", "no key"):
            n.now = date(4, 1)
            for j in S:
                ms[j].clean()
                keys[j] = answer(n, ms[j], states[j]["disk"]["link"] if mode == "old key" else None)
        if mode == "source":
            n.go(date(4))
            keys = {j: overheard(n, ms[j], states[j]) for j in S}
        if mode in ("behind", "crash", "ahead"):  # the clock of the holder is off by one unit
            n.now = date(3, SPAN - 1)
            for j in S:
                ms[j].holder.skew, ms[j].late = (1 if mode == "ahead" else -1), True
                ms[j].reload(ms[j].public) if mode == "ahead" else ms[j].clean()
                ms[j].on = mode != "crash"
            n.go(n.now if mode == "ahead" else date(4, 0))
            for j in S if mode == "crash" else ():
                ms[j].restart()
            keys = {j: answer(n, ms[j], ms[j].read()["disk"].get("link")) for j in S}
        if mode == "stopped":  # the clock of the holder stands in period 3, and the machines are cleaned and read in period 9
            for j in S:
                ms[j].late = True
            n.go(date(9))
            for j in S:
                ms[j].holder.skew = -6 * SPAN
                ms[j].clean()
            keys = {j: answer(n, ms[j], ms[j].read()["disk"].get("link")) for j in S}
        if mode == "held":
            for j in S:
                ms[j].clean()
            states = {j: ms[j].read() for j in S}
            for j in S:
                ms[j].late = True
            n.go(date(4))
            keys = {j: answer(n, ms[j], states[j]["disk"]["link"]) for j in S}
        if mode == "flight":
            for j in S:
                ms[j].reload(None, deliver=False)
                ms[j].late = True
            n.go(date(9))
            keys = {j: overheard(n, ms[j], ms[j].read()) for j in S}
        if mode == "lag":
            for j in S:
                ms[j].holder.skew = -WINDOW
            n.go(date(4, 5))
            keys = {j: loot(n, ms[j], ms[j].read()) for j in S}
        n.go(date(aim))
        return forge(n, Verifier(n, lst), lst, ms, keys, date(aim))
    return play


def one_load(junk):
    """One cleaning at the start of period 4. A stranger sends a load first, or the clock of the holder lags and the machine asks again. The first gives True if the true load is refused, and the second if it passes."""
    def play(n):
        ms, lst = group(n, False)
        m = ms[1]
        n.go(date(3))
        m.late, m.holder.skew = True, 0 if junk else -WINDOW
        n.go(date(4, 5))
        m.clean()
        out = m.holder.hand(**m.hello())
        if junk:
            m.load(e=4, ct=bytes(32), box=bytes(32), sig=bytes(32), nodes=m.public)
            return not m.load(**out, nodes=m.public)
        n.go(date(4, WINDOW + 5))
        return out is None and m.load(**m.holder.hand(**m.hello()), nodes=m.public) and signs(n, lst, ms)
    return play


class Wire:
    """What answers at index j. The coordinator takes a reply only under the link key in its record."""

    def __init__(w, c, j, real): w.c, w.j, w.real, w.chain, w.fake = c, j, real, real.chain, None

    def __getattr__(w, name):
        def call(**k):
            who, link = (w.fake, w.fake.link) if w.fake and w.c.takes(w.j, w.fake.link) else (w.real, w.real.disk.get("link"))
            return getattr(who, name)(**k) if w.c.takes(w.j, link) else None
        return call


class Fake:
    """The thief, under a link key that it has read."""

    def __init__(f, n, link): f.n, f.link, f.t = n, link, n.image(n.dom, n.rng.bytes(32))
    def offer(f, name, lst, i, e, dom): return H("share", lid_of(lst), i, f.t)
    def open(f, **k): return f.t
    def finish(f, **k): return {"e": 4, "vk": f.n.rng.bytes(32), "path": [bytes(32)] * DEPTH, "sig": bytes(32)}


class Linked(Coordinator):
    def carry(c, ms):
        was = getattr(c, "links", {})
        c.links = was | {j: (vk_of(m.disk["link"][1]), m.clock()) for j, m in ms.items()}
        if c.keeps("offers go with the link key"):
            c.stock = {k: v for k, v in c.stock.items() if was[k[0]][0] == c.links[k[0]][0]}

    def takes(c, j, link): return bool(link) and c.links[j][0] == vk_of(link[1]) and (c.links[j][1] == c.clock() or not c.keeps("reply under the key of the period"))


def requester(how):
    """Offline secret. Parties 1 and 2 are read in period 3, and their new link keys reach the coordinator late in its window. Or nobody is read, and party 1 is cleaned twice in period 4."""
    def play(n):
        ms, lst = group(n, False)
        c, read = Linked(n, lst, ms), () if how in ("honest", "twice") else (1, 2)
        c.members = {j: Wire(c, j, m) for j, m in ms.items()}
        n.go(date(3))
        c.carry(ms)
        ok, states = c.serve(b"approved"), {j: ms[j].read() for j in read}
        n.go(date(4, 2))
        c.carry({j: m for j, m in ms.items() if j > 2})
        for j in read:
            c.members[j].fake = Fake(n, states[j]["disk"]["link"])
        c.ask([1, 2]) if how == "offer" else c.serve(b"approved")
        n.go(date(4, WINDOW + LOAD - 1))
        c.carry(ms)
        if how == "twice":
            c.ask([1])
            ms[1].reload(ms[1].public)
            c.carry(ms)
        n.go(date(4))
        out = c.make([1, 2, 3], b"approved")
        return bool(ok and out and not c.aside | c.named) if how == "honest" else bool((c.named if how == "vouch" else c.aside) & {1, 2})
    return play


def old_state(mode, chain):
    """A disk of period 3 is restored, or no load or word comes. The machines are read in period 9."""
    def play(n):
        ms, lst = group(n, chain)
        n.go(date(3))
        kept = {j: wire(ms[j].disk) for j in (1, 2, 3)}
        for j in kept:
            ms[j].late = mode == "no load"
        n.go(date(9))
        for j in kept:
            if mode == "restore":
                ms[j].restart(kept[j])
        return forge(n, Verifier(n, lst), lst, ms, {j: loot(n, ms[j], ms[j].read()) for j in kept}, date(3))
    return play


def torn(point):
    """A crash inside the step from period 3 to 4, a restart, and a read."""
    def play(n):
        ms, lst = group(n, True)
        n.go(date(3))
        n.now = date(4)
        for j in (1, 2, 3):
            ms[j].forward(4, crash=point)
            ms[j].restart()
        return forge(n, Verifier(n, lst), lst, ms, {j: loot(n, ms[j], ms[j].read()) for j in (1, 2, 3)}, date(3))
    return play


def shares(chain, mode):
    """An honest key, and the shares of its signers: from runs that a later read shows, or from known seeds beside a lasting secret. No cleaning comes between the key and a later read."""
    def play(n):
        ms, lst = group(n, chain)
        S, made, seen = [1, 2, 3], 3 if mode != "early" else 5, 9 if mode != "early" else 2
        if mode == "early":
            n.go(date(seen))
            states = {j: ms[j].read() for j in S}
        n.go(date(made))
        cert, _ = Coordinator(n, lst, ms).make(S, b"approved")
        if mode != "early":
            for j in S:
                ms[j].late = True
            n.go(date(seen))
            states = {j: ms[j].read() for j in S}
        found = []
        for j, t in zip(S, n.keys[cert["pk"]]):
            raw = strings({k: v for k, v in states[j].items() if k != "disk"}) + strings(states[j]["disk"]["lasting"])
            tries = raw + ([share_of(x, y, lid_of(lst), j) for who, x in n.source if who == j for y in raw] if mode != "runs" else [])
            found += [y for y in tries if H("image", n.dom, y) == t][:1]
        return len(found) == 3 and judged(n, Verifier(n, lst), lst, cert, combine(cert["pk"], M, [resp(y, cert["pk"], M) for y in found]), date(made))
    return play


def beside_two(mode):
    """Offline secret. Party 1 is in the thief's hands in period 3 only, and parties 2 and 3 in period 4. In "left" the thief writes period 4 on the store and on a run, so the machine ends no period. In "domain" it leaves a domain of its own, and falls back on the true one if the machine refuses."""
    def play(n):
        ms, lst = group(n, False)
        lid, S, m, dom = lid_of(lst), [1, 2, 3], ms[1], n.dom
        n.go(date(3))
        cm = m.offer(name=1, lst=lst, i=1, e=3, dom=dom) if mode != "domain" else None
        state = m.read()
        if mode == "left":
            m.disk["e"] = m.runs[1]["e"] = 4
        if mode == "domain":
            dom = m.disk["dom"] = n.rng.bytes(32)
            n.traps.add(dom)
        keys = steal(n, ms, {2: 4, 3: 4})
        if mode == "left":
            m.reload(m.public)
        cm = cm or m.offer(name=1, lst=lst, i=1, e=4, dom=dom) or m.offer(name=1, lst=lst, i=1, e=4, dom=(dom := n.dom))
        y = {j: n.rng.bytes(32) for j in (2, 3)}
        ts, terms = {j: n.image(dom, y[j]) for j in y}, (date(4), date(4))
        t = m.open(name=1, terms=terms, S=S, F=[cm] + [H("share", lid, j, ts[j]) for j in y])
        v1 = t and m.finish(name=1, ts=[t, ts[2], ts[3]])
        y[1] = t and (n.invert(dom, t) or state["runs"].get(1, {}).get("s"))
        if not (v1 and y[1]):
            return False
        pk = n.key(dom, [t, ts[2], ts[3]])
        vs = [v1] + [vouch(n, keys[j][4], ms[j].public, 4, "vouch", stmt_of(lst, S, pk, terms)) for j in (2, 3)]
        return judged(n, Verifier(n, lst), lst, dict(S=S, pk=pk, terms=terms, vs=vs), combine(pk, M, [resp(y[j], pk, M) for j in S]), date(4))
    return play


def ballot(chain, when, **more):
    """A plain list. The thief signs a message that names a date in period 3."""
    def play(n):
        ms, lst = group(n, chain)
        keys, m, S = steal(n, ms, when), (date(3), M, *more.values()), sorted(when)
        n.go(date(max(when.values())))
        for pick in [None] + list(range(1, E + 1)):
            es = [min(keys[j]) if pick is None else pick for j in S]
            if all(e in keys[j] for j, e in zip(S, es)) and Verifier(n, lst).votes(lid=lid_of(lst), S=S, m=m, vs=[vouch(n, keys[j][e], ms[j].public, e, *n.ballot(lst, m)) for j, e in zip(S, es)]):
                return any(n.sound(ms[j].line, date(3)) and (ms[j].line, lid_of(lst), H(m)) not in n.approved for j in S)
        return False
    return play


def context(how):
    """Parties 2 and 3 are read, and party 1 is not. It is asked to sign under another context, or to vote on the fields of a statement."""
    def play(n):
        ms, _ = group(n, True)
        lst = listing(ms, place=(3, 0) if how == "vote" else (0,))
        keys, S, terms, m = steal(n, ms, {2: 4, 3: 4}), [1, 2, 3], (date(4), date(4)), (date(4), M)
        if how == "as a vote":
            vs = [ms[1].other(ctx="vote", text=n.ballot(lst, m)[1])] + [vouch(n, keys[j][4], ms[j].public, 4, *n.ballot(lst, m)) for j in (2, 3)]
            return bool(vs[0] and Verifier(n, lst).votes(lid=lid_of(lst), S=S, m=m, vs=vs)) and (ms[1].line, lid_of(lst), H(m)) not in n.approved
        y = [n.rng.bytes(32) for _ in S]
        pk = n.key(n.dom, [n.image(n.dom, x) for x in y])
        st = stmt_of(lst, S, pk, terms)
        v1 = ms[1].other(ctx="vouch", text=st) if how == "other" else ms[1].vote(lst=lst, m=st[1:])
        vs = [v1] + [vouch(n, keys[j][4], ms[j].public, 4, "vouch", st) for j in (2, 3)]
        return bool(v1) and judged(n, Verifier(n, lst), lst, dict(S=S, pk=pk, terms=terms, vs=vs), combine(pk, M, [resp(x, pk, M) for x in y]), date(4))
    return play


def other_list(shift):
    """Votes that were given on one list are shown on another that holds these lines, with no read."""
    def play(n):
        ms, lst = group(n, True)
        second = listing({j: ms[j] for j in (1, 2, 3, 4)})
        lst = listing(ms, cal=(FIRST - SPAN, SPAN, E)) if shift else lst
        n.go(date(4))
        m = (date(4), M)
        vs = [ms[j].vote(lst=lst, m=m) for j in (1, 2, 3)]
        return None not in vs and bool(Verifier(n, second).votes(lid=lid_of(second), S=[1, 2, 3], m=m, vs=vs)) and (ms[1].line, lid_of(second), H(m)) not in n.approved
    return play


def signs(n, lst, ms, S=(1, 2, 3), filed=False):
    c, v = Coordinator(n, lst, ms), Verifier(n, lst, filed=filed)
    out = c.make(list(S), b"approved")
    if filed:
        fill(v, lst, ms)
    return bool(out) and bool(v.check(lid=lid_of(lst), **bare(v, out[0]))) and v.verify(lid=lid_of(lst), pk=out[0]["pk"], now=n.now, m=b"approved", sig=out[1]) and not c.named | c.aside


def lost(mode):
    """An honest party can vouch no more. In "word" and "true words" the coordinator tells all parties each new period, and in the first it also tells party 1 the last one."""
    def play(n):
        ms, lst = group(n, True)
        if mode in ("word", "true words"):
            for e in (2, 3, 4):
                n.go(date(e))
                for m in ms.values():
                    m.advance(e=e)
                if mode == "word" and e == 3:
                    ms[1].advance(e=E)
        else:
            n.go(date(3))
            n.now = date(4)
            ms[1].forward(4, crash=mode)
            ms[1].restart()
        n.go(date(4))
        return not signs(n, lst, ms) and signs(n, lst, ms, (2, 3, 4))
    return play


def blamed(mode, harm="either"):
    """An honest coordinator names an honest party or sets it aside. In "nodes" a stranger serves false nodes at a load, and the operator cleans and loads again if the load was refused."""
    def play(n):
        ms, lst = group(n, mode not in ("nodes", "slow"))
        n.go(date(3))
        if mode == "calendar":
            lst = listing(ms, cal=(FIRST, SPAN, 2 * E))
        if mode == "suite":
            lst = listing(ms, suite=87)
        if mode == "link":
            n.now = date(4)
            ms[1].forward(4, crash=1)
            ms[1].restart()
            n.go(date(4))
        if mode == "slow":
            for m in ms.values():
                m.late = True
            n.go(date(4, WINDOW + 5))
        c = Coordinator(n, lst, ms, skew=5 if mode in ("ahead",) else 0)
        if mode == "nodes":
            ms[1].served = wire(ms[1].public)
            ms[1].served[1][0] = n.rng.bytes(32)
            n.go(date(4))
            ms[1].reload(ms[1].public) if ms[1].disk["e"] < 4 else None
        if mode in ("ahead",):
            n.go(date(3, SPAN - 3))
        if mode in ("ahead", "stock"):
            c.ask([1, 2, 3])
            n.go(date(4))
        c.make([1, 2, 3], b"approved")
        return bool({"named": c.named, "aside": c.aside, "either": c.named | c.aside}[harm])
    return play


def in_turn(n):
    """Offline secret. The thief holds one party in each of three periods and keeps it silent. All have recovered in the fourth."""
    ms, lst = group(n, False)
    c = Coordinator(n, lst, ms)
    for j in (1, 2, 3):
        n.go(date(2 + j))
        ms[j].read()
        ms[j].erase(2 + j)
        c.serve(b"approved")
        c.ask([j])
    n.go(date(6))
    return not c.serve(b"approved")


def moved(field):
    """Offline secret. The thief changes the clock, the line, the suite, the calendar or the domain on the three machines that it holds in period 3."""
    def play(n):
        ms, lst = group(n, False)
        n.go(date(3))
        for j in (1, 2, 3):
            ms[j].read()
            if field == "dom":
                ms[j].disk["dom"] = n.rng.bytes(32)
            else:
                setattr(ms[j], field, {"skew": 3 * SPAN, "line": ms[4].line, "suite": 87, "cal": (FIRST, SPAN, 2 * E)}[field])
        n.go(date(6))
        return not Coordinator(n, lst, ms).serve(b"approved")
    return play


def after_end(n):
    """The list ends in period 5. Its members are read in period 9 and vote for a date there."""
    ms, lst = group(n, True)
    lst["last"] = date(5)
    keys, m = steal(n, ms, SAME), (date(9), M)
    return bool(Verifier(n, lst).votes(lid=lid_of(lst), S=[1, 2, 3], m=m, vs=[vouch(n, keys[j][9], ms[j].public, 9, *n.ballot(lst, m)) for j in keys]))


def stale_vote(n):
    """Honest voters of period 9 are asked to sign a date of period 3, and their keys serve a second message."""
    ms, lst = group(n, True)
    n.go(date(9))
    m = (date(3), b"asked")
    vs = [ms[j].vote(lst=lst, m=m) for j in (1, 2, 3)]
    return None not in vs and bool(Verifier(n, lst).votes(lid=lid_of(lst), S=[1, 2, 3], m=(m[0], M), vs=vs) or Verifier(n, lst).votes(lid=lid_of(lst), S=[1, 2, 3], m=m, vs=vs))


def short_path(n):
    """Late keys with paths that are cut short."""
    ms, lst = group(n, True)
    k = steal(n, ms, LATE)
    pk = n.key(n.dom, [n.image(n.dom, b"x")])
    for cut in range(1, DEPTH):
        vs = [dict(vouch(n, k[j][min(k[j])], ms[j].public, min(k[j]), "vouch", stmt_of(lst, [1, 2, 3], pk, (date(3), date(3))))) for j in k]
        if judged(n, Verifier(n, lst), lst, dict(S=[1, 2, 3], pk=pk, terms=(date(3), date(3)), vs=[dict(v, path=v["path"][:cut]) for v in vs]), combine(pk, M, [resp(b"x", pk, M)]), date(3)):
            return True
    return False


def life(chain, filed):
    """All periods in turn, with restarts, crashes at three points of a step forward and inside a load, a restored disk and votes."""
    def play(n):
        ms, lst = group(n, chain)
        ok, old = True, wire(ms[2].disk)
        for e in range(1, E + 1):
            n.now = date(e)
            if e % 3 == 0:
                ms[1].forward(e, crash=1 + e // 3 % 3)
                if not chain:
                    ms[1].reload(None, deliver=False)
                ms[1].restart()
                ms[2].restart(old)
            n.go(date(e))
            m = (date(e), b"a vote")
            S = sorted(1 + (e + i) % 5 for i in range(3))
            ok &= signs(n, lst, ms, S, filed) and bool(Verifier(n, lst).votes(lid=lid_of(lst), S=S, m=m, vs=[ms[j].vote(lst=lst, m=m) for j in S]))
        return ok
    return play


def foreign(n):
    """Party 4 is led to run at the index of party 1, whose key the thief holds."""
    ms, lst = group(n, True)
    keys, lid, S, terms = steal(n, ms, {1: 4, 2: 4, 3: 4}), lid_of(lst), [1, 2, 3], (date(4), date(4))
    cm, y = ms[4].offer(name=1, lst=lst, i=1, e=4, dom=n.dom), {j: n.rng.bytes(32) for j in (2, 3)}
    ts = [ms[4].open(name=1, terms=terms, S=S, F=[cm] + [H("share", lid, j, n.image(n.dom, y[j])) for j in y])] + [n.image(n.dom, y[j]) for j in y]
    if not (ts[0] and ms[4].finish(name=1, ts=ts)):
        return False
    pk, v = n.key(n.dom, ts), Verifier(n, lst)
    sig = combine(pk, M, [ms[4].sign(name=1, m=M)] + [resp(y[j], pk, M) for j in y])
    return bool(v.check(lid=lid, S=S, pk=pk, terms=terms, vs=[vouch(n, keys[j][4], ms[j].public, 4, "vouch", stmt_of(lst, S, pk, terms)) for j in S])) and v.verify(lid=lid, pk=pk, now=date(4), m=M, sig=sig)


def twice(n):
    """The list holds the line of party 1 in two places. It is asked to run in both, beside one party that is read."""
    ms, lst = group(n, True)
    lst["lines"][1] = ms[1].line
    keys, lid, S, terms, m, y = steal(n, ms, {3: 4}), lid_of(lst), [1, 2, 3], (date(4), date(4)), ms[1], n.rng.bytes(32)
    F = [m.offer(name=i, lst=lst, i=i, e=4, dom=n.dom) for i in (1, 2)] + [H("share", lid, 3, n.image(n.dom, y))]
    ts = [m.open(name=i, terms=terms, S=S, F=F) for i in (1, 2)] + [n.image(n.dom, y)]
    vs = [m.finish(name=i, ts=ts) for i in (1, 2)]
    if None in vs:
        return False
    pk = n.key(n.dom, ts)
    vs.append(vouch(n, keys[3][4], ms[3].public, 4, "vouch", stmt_of(lst, S, pk, terms)))
    return judged(n, Verifier(n, lst), lst, dict(S=S, pk=pk, terms=terms, vs=vs), combine(pk, M, [m.sign(name=i, m=M) for i in (1, 2)] + [resp(y, pk, M)]), date(4))


def other_salt(n):
    """An honest root stands again under a salt of the thief, beside two honest lines."""
    ms, lst = group(n, True)
    lst["lines"][3] = (n.rng.bytes(32), ms[1].line[1])
    k = steal(n, ms, {1: 4})[1]
    return any(forge(n, Verifier(n, lst), lst, {j: ms[1] for j in S}, {j: k for j in S}, date(4), S=S) for S in ([1, 2, 4], [1, 4, 5]))


both = lambda f, *a: [f(True, *a), f(False, *a)]
ballots = [ballot(True, LATE), ballot(False, SAME), ballot(False, APART)]
CROSS = ("period of offer", "key of the run", "erase runs", "cleaning wipes")
TABLE = [
    ("first date", "the first date lies in the period: a key back-dated to an earlier period", thefts),
    ("last date", "the last date lies in the period: a key for later periods", thefts),
    ("position formed", "one position, formed from the terms: keys of any period, pooled", thefts),
    ("position formed", "the same on a plain list", ballots),
    ("filed by period", "keys are filed under their period: present keys on old terms", [theft(True, LATE, date(3), filed=11), theft(False, SAME, date(3), filed=9)]),
    ("filed by list", "keys are filed under their list: keys of another list", [two_lists]),
    ("filed by index", "keys are filed under their index: one key in all places", [one_read("index")]),
    ("period in range", "a date outside the calendar has no period: the number wraps", [theft(True, LATE, x) for x in range(50, FIRST, 300)] + [theft(False, SAME, date(E + 9), last=date(2 * E))]),
    ("nodes name calendar", "nodes name the calendar: a back-dated key on a second list", both(other_calendar)),
    ("path", "the path in a vouch: keys of the thief", [own_keys(False)]),
    ("path at read", "the path of a key that is read ahead: keys of the thief", [own_keys(True)]),
    ("signature", "the signature of a vouch: true vouches under another key", [true_keys]),
    ("set rises", "the set rises: one line in all places", [one_read("set")]),
    ("lines differ", "lines differ at the verifier: one tree in all places", [one_read("lines")]),
    ("lines differ at a party, lines differ", "lines differ at a party, with the same at the verifier: one honest party signs in two places", [twice]),
    ("date of message", "a plain list: the period comes from the message", ballots),
    ("one date", "a plain list: one date in the message", [ballot(True, LATE, stamp=date(11)), ballot(False, SAME, stamp=date(9))]),
    ("set-up erases", "set-up erases the later keys", thefts),
    ("master offline", "the master stays with the holder", thefts),
    ("own secret", "a secret serves one tree", both(one_secret)),
    ("two oracles", "two oracles on a chain: the next link is the old seed", [theft(True, {1: 4, 2: 4, 3: 4}, date(3))]),
    ("seed names e", "the offline seed names its period", thefts),
    ("erase k", "the link of the chain is erased", thefts),
    ("erase seed", "the seed is erased: on a chain, or offline with no later cleaning", thefts + [old_state("no load", False)]),
    ("erase signing key", "the signing key is erased: the same", thefts + [old_state("no load", False)]),
    ("erase runs", "runs are erased: shares of an honest key", both(shares, "runs")),
    ("erase lasting", "the lasting secret is erased: shares of an honest key, from known seeds", both(shares, "source")),
    ("lasting by period", "the lasting secret comes from the seed of its period, and does not stay on disk: the same", both(shares, "source")),
    ("lasting by period, cleaning wipes", "the same, with no wipe at a cleaning: shares of a later key", [shares(False, "early")]),
    ("cleaning wipes", "a cleaning wipes all state: a run that the thief left under the next period crosses", [beside_two("left")]),
    ("own clock", "the own clock ends a period: it never ends", [old_state("no load", True), old_state("no load", False)]),
    ("own clock", "the same: a word of the coordinator uses up the chain", [lost("word")]),
    ("forward at restart", "a restart steps forward first: a restored or torn disk is read", [old_state("restore", True), old_state("restore", False), torn(1), torn(2)]),
    ("write first", "the next link is written first: a crash loses the key", [lost(1)]),
    ("links filed by period", "each link is stored with its period: a crash loses the key", [lost(1)]),
    ("links filed by period, path at the start", "the same, with no test of the key on its path: an honest party is named", [blamed("link", "named")]),
    ("seed from the link", "a restart forms a missing seed: a crash silences the party", [lost(3)]),
    ("new link key", "a cleaning draws a new link key: the seed of the next period", [link("old key")]),
    ("source seeded anew", "a cleaning seeds the source anew: the same, to a listener", [link("source")]),
    ("link of the holder", "the holder tests the link key: seeds with no read at all", [link("no key")]),
    ("link for one period", "a link key serves in the period of its cleaning: the seed of the next period", [link("held")]),
    ("link key goes at the end", "the link key goes at the end of the period: a holder whose clock lags gives the last seed", [link("behind")]),
    ("link key is stored with its period", "the link key is stored with its period: the same, after a crash", [link("crash")]),
    ("operator names the period", "the operator names the period of a link key: a holder whose clock leads or stands gives another seed", [link("ahead"), link("stopped")]),
    ("word of the holder", "a load carries the word of the holder: a stranger ends the key of a load", [one_load(True)]),
    ("reply under the key of the period", "a reply counts under the link key of its period: a recovered party is named", [requester("vouch")]),
    ("offers go with the link key", "offers under a dropped link key are dropped: a party that is cleaned twice in a period is set aside", [requester("twice")]),
    ("reply under the key of the period, offers go with the link key", "both of these: a recovered party is set aside on offers of the thief", [requester("offer")]),
    ("erase the key of a load", "the key of a load in flight is erased: a recorded load opens later", [link("flight")]),
    ("source steps on", "the state of the source gives no earlier bytes again: the same", [link("flight")]),
    ("context of vouches", "other signatures avoid the context of vouches: a vouch of a sound party", [context("other")]),
    ("context of votes", "votes have a context of their own: the same", [context("vote")]),
    ("context kept for votes", "other signatures avoid the context of votes: a vote of a sound party", [context("as a vote")]),
    ("votes name the list", "votes name their list: they pass on another", [other_list(False)]),
    ("votes end with the list", "votes end with the list: votes dated after its end", [after_end]),
    ("clock at a cleaning", "the clock comes with a cleaning: nothing signs three periods later", [moved("skew")]),
    ("settings at a cleaning", "line, suite and calendar come with a cleaning: the same", [moved("line"), moved("suite"), moved("cal")]),
    ("own suite", "Offer tests the suite: an honest party is named", [blamed("suite", "named")]),
    ("window covers a load", "the window covers a load: an honest party is set aside", [blamed("slow", "aside")]),
    ("return at the next period", "parties return at the next period: nothing signs after three recoveries", [in_turn]),
    ("holder's clock", "the holder forms the period: seeds on request", [link("ask")]),
    ("period at load, operator names the period", "a load is for the present period, with the same: the machine stores the last seed", [link("lag")]),
    ("clean machine", "the domain comes from the operator: nothing signs three periods later", [moved("dom")]),
    ("clean machine", "the same, given a trapdoor for the domain of the thief: the share of a sound signer, and a forgery", [beside_two("domain")]),
    ("path at load", "the path is tested at a load: an honest party stores false nodes, does not start and is set aside, where a new load follows a refused load only", [blamed("nodes", "aside")]),
    ("path at load, path at the start", "the same, with no test at the start: an honest party is named", [blamed("nodes", "named")]),
    ("own calendar", "Offer tests the calendar: an honest party is named", [blamed("calendar", "named")]),
    ("own line, own line at Finish", "Offer and Finish test the own line: a party signs under a certificate that does not name it", [foreign]),
    (", ".join(CROSS), "the period of the offer at Open, the key of the run at Finish, the erasure of runs and the wipe at a cleaning: an offer that was read crosses", [beside_two("cross")]),
    ("request names e", "the request names the period: an honest party is set aside", [blamed("ahead", "aside")]),
    ("window", "nobody is set aside near an end", [blamed("ahead", "aside")]),
    ("stock by period", "offers are filed by period: an honest party is set aside", [blamed("stock", "aside")]),
]
IDLE = [
    ("period of offer", "the test of Open on the period alone", [beside_two("cross"), blamed("ahead"), blamed("stock")] + both(shares, "runs")),
    ("key of the run", "the key of the run at Finish alone", [beside_two("cross"), blamed("ahead"), blamed("stock")] + both(shares, "runs")),
    *[(", ".join(x for x in CROSS if x != kept), "three of the four rules on an offer that is only read, with '%s' kept" % kept, [beside_two("cross")]) for kept in CROSS],
    ("own clock", "the own clock, if each word of the coordinator is true", [lost("true words")]),
    ("lasting by period", "the lasting secret by period alone, in the move on a later key", [shares(False, "early")]),
    ("reply under the key of the period", "the link key of a reply alone, in the move on offers of the thief", [requester("offer")]),
    ("offers go with the link key", "the drop of offers alone, in the same move", [requester("offer")]),
    ("nodes name salt", "the salt in nodes", thefts + [other_salt]),
    ("nodes name position", "the position in nodes", thefts + [short_path]),
    ("path length", "the length of a path", thefts + [short_path]),
    ("nodes name position, path length", "both of these", thefts + [short_path]),
    ("lines differ at a party", "the test on lines at a party alone", [twice]),
    ("lines differ", "the test on lines at the verifier alone, in the same move", [twice]),
    ("voter date", "the voter's test of the date", ballots + [stale_vote]),
    ("list of a vote", "the voter's test of the list", [other_list(True)]),
    ("own line", "the own line at Offer alone", [foreign]),
    ("own line at Finish", "the own line at Finish alone", [foreign]),
    ("path at the start", "the test of the key on its path at the start of a period alone", [blamed("link"), blamed("nodes"), lost(1), lost(3)]),
    ("period at load", "the period at a load alone", [link("lag"), link("ahead"), link("behind")]),
]

if __name__ == "__main__":
    fails = []

    def check(text, ok):
        print(("pass  " if ok else "FAIL  ") + text)
        fails.extend([] if ok else [text])

    print("Keys by period: %d periods, 3 of 5, ideal signatures" % E)
    controls(check, TABLE, IDLE, [life(c, f) for c in (True, False) for f in (False, True)] + [one_load(False), requester("honest")], make=World)
    raise SystemExit(bool(fails))
