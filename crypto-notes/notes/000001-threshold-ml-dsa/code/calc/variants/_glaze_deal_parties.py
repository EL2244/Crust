"""Dealer, hosts and coordinator for glaze_deal_inputs.py (Table D of proofs/glaze.md).
A seal is bytes: a KEM ciphertext, a stream over the entry and the tag inside it, and the tag of the cipher. Tags are hashes. The KEM, signatures, the key check and pools are ideal."""
from itertools import combinations

from _inputs_kit import *


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.links, n.boxes, n.bodies, n.words, n.timed, n.bad = 0, {}, {}, {}, [], False, 0

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def word(n, kind, **fields):
        """The string under a tag or signature. The kind and each field are pairs (rule, value), and fall out at both ends of this word where the rule is dropped."""
        stays = lambda rule: rule is None or n.keeps(rule)
        return (kind[1] if stays(kind[0]) else None,) + tuple((k, v[1]) for k, v in sorted(fields.items()) if stays(v[0]))

    def link(n, dealer, host): return n.links.setdefault((dealer, host), n.rng.bytes(32))
    def mac(n, dealer, host): return n.link(dealer if n.keeps("tag key apart") else None, host)
    def digest(n, name, pk): return H("reserve", name if n.keeps("name in digest") else None, pk)

    def passes(n, rest): return rest < 256 - n.bad      # the key check on a number that stands for the length of a rest

    def coded(n, *x):
        """32 bytes that stand for the encoding of a value."""
        n.bodies[H("bytes", x)] = x[0]
        return H("bytes", x)

    def seal(n, ek, coins, body):
        """Under the stream lie digest, string, set, the other fields, the key of the tag inside and this tag, in 32 bytes each."""
        ct, ss = n.encaps(ek, coins)
        n.rule((n.sks[ek], ct), coins)      # decapsulation finds the coins again, as in FIPS 203
        key, x = n.rng.bytes(32), body["digest"] + n.coded(body["string"]) + n.coded(body["set"]) + n.coded(body, ss)
        hidden = xor(x + key + H(key, x), flow(192, "stream", ss))
        box = ct + hidden + H("cipher", ss, ct, hidden)
        n.boxes[box] = ss
        return n.show(box) and n.show(ct) and box

    def unseal(n, ss, box, keeps=lambda rule: False):
        x = xor(box[32:224], flow(192, "stream", ss))
        digest, string, S, other, key, tag = (x[i:i + 32] for i in range(0, 192, 32))
        if keeps("tag of the cipher") and box[224:] != H("cipher", ss, box[:32], box[32:224]) or keeps("tag inside") and tag != H(key, x[:128]) or not {string, S, other} <= n.bodies.keys():
            raise Refused("seal")
        return wire(dict(n.bodies[other], digest=digest, string=n.bodies[string], set=n.bodies[S]))

    def opened(n):
        """The entries that the adversary reads from recorded seals."""
        seen = {}
        while more := [x for x, ss in n.boxes.items() if x not in seen and ss in n.close()]:
            seen.update({x: n.show(n.unseal(n.boxes[x], x)) for x in more})
        return list(seen.values())

    def key_shows(n):
        n.opened()
        return n.fixes() > 0


make, GAP = World, 2      # the time of a hand-out, the delay of a link and the gap of two clocks
point = lambda *a: int.from_bytes(H(*a), "big") % (PRIME - 1) + 1


class Holder:
    def __init__(h, n):
        (h.sk, h.vk), (h.dk, h.ek) = n.pair("sig"), n.pair("kem")


class Host(Party):
    """form: seals under listed or signed keys, or one handing with no seal. how: a confirmation is a tag under the link or a signature."""

    def __init__(s, net, name, form, how, parties=1, corrupt=False, key=None):
        super().__init__(net, name, corrupt)
        s.form, s.how, s.key, s.checks = form, how, key or net.pair("sig"), False      # checks: a taking runs the key check too
        s.holders = {h.vk: h for h in (Holder(net) for _ in range(parties))}
        s.listed, s.bound, s.room, s.share, s.space = {}, 3, 8, 12, 30      # for each listed dealer its parties; pairs for a name and in all; entries for a name and in all
        s.disk, s.late, s.live = dict(res=[], names={}, entries={}, approvals=[], stops=set()), [], {}
        if corrupt:
            net.tell(s.key[0], *(k for h in s.holders.values() for k in (h.sk, h.dk)))

    def write(s, rule, act): act() if s.keeps(rule) or s.corrupt else s.late.append(act)
    def flush(s): [a() for a in s.late]; s.late = []
    def crash(s): s.late, s.live = [], {}
    def auth(s, dealer, w): return H(s.net.mac(dealer, s.name), w) if s.how == "tag" else s.net.sign(s.key[0], w)
    def read(s): s.net.tell(*(dk for r in s.disk["res"] for dk in r["dk"].values()), *(h.dk for h in s.holders.values()), *(dk for dk, _ in s.live.values())), s.net.show(list(s.disk["entries"].values()))

    def linked(s, dealer, tag, w):
        if tag != H(s.net.link(dealer, s.name), w):
            raise Refused("link")

    @step("dealer", "tag", "digest", "time")
    def reserve(s, dealer, tag, digest, time):
        n = s.net
        s.linked(dealer, tag, asked(n, dealer, s.name, digest, time))
        s.flush()
        s.need(listed=dealer in s.listed)
        old = [r for r in s.disk["res"] if r["digest"] == digest and (r["name"] == dealer or not s.keeps("filed by name") and not s.corrupt)]
        if old and (s.form != "signed" or s.keeps("same key") or s.corrupt):
            return old[0]["reply"]
        r = old[0] if old else dict(name=dealer, digest=digest, time=time, dk={}, ek={})
        if not old:
            s.need(time_ahead=n.now < time)
            if len([x for x in s.disk["res"] if x["name"] == dealer or not s.keeps("bound apart")]) >= s.bound or len(s.disk["res"]) >= s.room:
                raise Refused("room")
            s.write("digest first", lambda: s.disk["res"].append(r))
        if s.form == "signed":
            for v in s.listed.get(dealer, ()):
                dk, r["ek"][v] = n.pair("kem")
                s.keeps("unseen bytes") or n.tell(dk)
                s.write("secret first", lambda v=v, dk=dk: r["dk"].update({v: dk}))
        keys = {v: (ek, n.sign(s.holders[v].sk, signed(n, dealer, digest, ek))) for v, ek in r["ek"].items()}
        r["reply"] = dict(conf=s.auth(dealer, filed(n, dealer, s.name, digest, time)), keys=keys)
        return r["reply"]

    @step("dealer", "tag", "digest", "holder")
    def begin(s, dealer, tag, digest, holder):
        """With no seal: the key of one handing, which lives in memory until the handing is stored or refused, or the second time comes."""
        n = s.net
        s.linked(dealer, tag, begun(n, dealer, s.name, digest, holder))
        if s.form != "handing" or holder not in s.listed.get(dealer, ()) or not any((r["name"], r["digest"]) == (dealer, digest) for r in s.disk["res"]):
            raise Refused("form")
        dk, ek = s.live.setdefault((dealer, digest, holder), n.pair("kem"))
        s.corrupt and n.tell(dk)
        return dict(ek=ek, tag=H(n.link(dealer, s.name), offered(n, dealer, s.name, digest, holder, ek)))

    @step("dealer", "tag", "digest", "holder", "box", "string?", "number?", "set?")
    def take(s, dealer, tag, digest, holder, box, string=None, number=None, set=None):
        n, d = s.net, s.disk
        s.linked(dealer, tag, handed(n, dealer, s.name, digest, holder, box, string, number, set))
        s.flush()
        if holder not in s.holders:
            raise Refused("holder")
        s.need(listed_for_it=holder in s.listed.get(dealer, ()))
        for e in d["entries"].values():
            if e["box"] == box and e["dealer"] == dealer:
                return e["reply"]
        at = [r for r in d["res"] if holder in r["dk"] and (r["name"] == dealer and r["digest"] == digest or not s.keeps("key by name"))] if s.form == "signed" else [None]
        own = s.live.pop((dealer, digest, holder), [b""])[0] if s.form == "handing" else s.holders[holder].dk
        for r in at:
            try:
                e = n.unseal(n.decaps(r["dk"][holder] if r else own, box[:32]), box, s.keeps)
                break
            except Refused:
                pass
        else:
            raise Refused("seal")
        if string and not s.keeps("inner string"):
            e["string"] = string
        if set and not s.keeps("inner set"):
            e["set"] = set
        x, pk, i, S = e["string"], e["pk"], e["number"], e["set"]
        # Table D asks that this digest is the oldest that the key fits. These are three tests here: the pair is filed, the key fits it, and no older pair fits.
        fit = [y for y in d["res"] if y["digest"] in {n.digest(z, pk) for z in ([y["name"]] if s.keeps("fits its name") else s.listed)}]
        s.need(string_key=x["pk"] == pk, set_listed=S in x["sets"], number_in_set=i in S, own_number=x["holders"][i] == holder, inner_digest=e["digest"] == digest,
               filed=any((y["name"], y["digest"]) == (dealer, digest) for y in d["res"]), fits=digest == n.digest(dealer, pk), oldest=not fit or fit[0]["name"] == dealer)
        name = (H("g", pk), dealer, x["holders"])
        if d["names"].get(name[0], name) != name or (name, i, S) in d["entries"]:      # Table 9a on second committees
            raise Refused("base")
        s.need(one_string=all(y["string"] == x for k, y in d["entries"].items() if k[0] == name))
        if s.checks and not n.passes(e["rest"]):
            raise Refused("key check")
        s.need(entry_bound=sum(k[0][1] == dealer for k in d["entries"]) < s.share)
        if len(d["entries"]) >= s.space:
            raise Refused("space")
        e.update(box=box, dealer=dealer, reply=s.auth(dealer, taken(n, dealer, s.name, digest, holder, S)))

        def store():
            d["names"][name[0]], d["entries"][name, i, S] = name, e
            if r and s.keeps("erase when stored") and (all((name, i, U) in d["entries"] for U in x["sets"] if i in U) or not s.keeps("all entries")):
                r["dk"].pop(holder, None)
        s.write("entry first", store)
        return e["reply"]

    def tick(s):
        """The host's clock. A corrupt host keeps all."""
        s.flush()
        d = s.disk
        for r in [] if s.corrupt else list(d["res"]):
            past = s.net.now >= r["time"]
            if past and s.keeps("erase at time"):
                r["dk"].clear()
            if past:
                s.live = {k: v for k, v in s.live.items() if k[:2] != (r["name"], r["digest"])}
            held = any(e["digest"] == r["digest"] and e["dealer"] == r["name"] for e in d["entries"].values())
            if (past and not r["dk"] or not s.keeps("until time")) and not (held and s.keeps("while held")):      # signed keys that are not erased stay with their pair
                d["res"].remove(r)

    def drop(s, name):
        d = s.disk
        d["names"].pop(name[0], None)
        d.update(entries={k: v for k, v in d["entries"].items() if k[0] != name}, approvals=[a for a in d["approvals"] if a[0] != name])

    def approve(s, name, msg):
        s.net.words.append((name, msg))
        s.disk["names"].get(name[0]) == name and s.disk["approvals"].append((name, msg))

    def load(s):
        """With a list, a load runs the key check again (section 3 of specs/glaze-centred.md). A failure writes a stop under the number and the name of the deal."""
        s.disk["stops"] |= {(name, i) for (name, i, U), e in s.disk["entries"].items() if not s.net.passes(e["rest"])}

    def answers(s, g, S, msg):
        """Responses of an ideal pool, one for each entry under g for this set, on an approval under its name."""
        s.flush()
        return {i: respond(s.net, i, S, e, s.fresh(), msg) for (name, i, U), e in s.disk["entries"].items() if name[0] == g and U == S and (name, msg) in s.disk["approvals"] and (name, i) not in s.disk["stops"]}


def asked(n, dealer, host, digest, time): return n.word(("request kind", "reserve"), dealer=(None, dealer), host=(None, host), digest=(None, digest), time=(None, time))
def filed(n, dealer, host, digest, time): return n.word(("conf kind", "stored"), dealer=("conf dealer", dealer), host=("conf host", host), digest=("conf digest", digest), **(dict(time=(None, time)) if n.timed else {}))
def begun(n, dealer, host, digest, holder): return n.word((None, "handing"), a=(None, (dealer, host, digest, holder)))
def offered(n, dealer, host, digest, holder, ek): return n.word((None, "key of a handing"), a=(None, (dealer, host, digest, holder, ek)))
def signed(n, dealer, digest, ek): return n.word((None, "key"), dealer=("key dealer", dealer), digest=("key digest", digest), ek=(None, ek))
def handed(n, dealer, host, digest, holder, box, string=None, number=None, set=None): return n.word((None, "entry"), a=(None, (dealer, host, digest, holder, box, string, number, set)))
def taken(n, dealer, host, digest, holder, S): return n.word((None, "kept"), dealer=(None, dealer), host=(None, host), digest=("entry digest", digest), holder=("entry holder", holder), set=("entry set", S))


def respond(n, i, S, e, nonce, msg):
    y = n.stream(nonce, 1, "nonce")[0]
    pads = sum((n.stream(e["pairs"][j], 1, "mask", S, msg)[0] * (1 if i < j else -1) for j in S if j != i), Lin())
    return dict(y=y, z=n.show(y + e["share"] * point(msg) + pads))


class Dealer(Party):
    """A set fails the ideal key check with the chance net.bad in 256. source: 32 bytes that a faulty source gives for each pair key."""

    def __init__(s, net, hosts, T, sets=None, f=0, times=(10, 20), source=None, keys=None):
        sk, vk = keys or net.pair("sig")
        super().__init__(net, vk)
        s.sk, s.hosts, s.T, s.f, s.times, s.source = sk, {h.name: h for h in hosts}, T, f, times, source
        s.holders = tuple(v for h in hosts for v in h.holders)
        s.home = {v: h.name for h in hosts for v in h.holders}
        s.sets = tuple(sets or combinations(range(len(s.holders)), T))
        s.disk, s.mem, s.out, s.sealed = {}, None, False, hosts[0].form != "handing"
        assert s.sealed or sum(map(len, s.sets)) == len(set().union(*s.sets))      # with no seal each holder gets one entry

    def rest(s, seed, S): return H("check", seed, S)[0]
    def fails(s, seed, S): return not s.net.passes(s.rest(seed, S))

    def deal(s):
        n, N = s.net, len(s.holders)
        while True:
            seed = s.fresh(64)
            if not any(s.fails(seed, S) for S in (s.sets if s.keeps("all sets") else s.sets[:1])):
                break
        s.seed, s.key, s.pk = seed, n.secret(1)[0], n.F(seed, "pk")
        n.show(s.key - n.stream(seed, 1, "whole")[0])      # the seed gives the key again
        Us = list(combinations(range(N), s.T - 1))
        piece = dict(zip(Us[1:], n.stream(seed, len(Us) - 1, "piece")))
        piece[Us[0]] = s.key - sum(piece.values(), Lin())
        draw = lambda *a: s.source or (s.fresh() if s.keeps("fresh pairs") else n.F(s.pk, "pair", a))
        k = {p: draw(*p) for p in combinations(range(N), 2)}
        pairs = [{j: k[min(i, j), max(i, j)] for j in range(N) if j != i} for i in range(N)]
        if s.keeps("keys differ") and any(len(set(p.values())) < len(p) for p in pairs):
            return None
        share = lambda i, S: sum((v * pow(len(set(S) - set(U)), -1, PRIME) for U, v in piece.items() if i not in U), Lin())
        s.string = dict(pk=s.pk, holders=s.holders, sets=s.sets)
        s.g, s.digest = H("g", s.pk), n.digest(s.name, s.pk)
        s.own = (s.g, s.name, s.holders)
        s.true = {(i, S): dict(pk=s.pk, number=i, set=S, share=share(i, S), rest=s.rest(seed, S), pairs=pairs[i], string=s.string, digest=s.digest) for S in s.sets for i in S}
        s.mem = dict(seed=seed, entries=s.true, stored=set(), ek={})      # holders, hosts and links stay on the object, as the record of the caller
        if not s.keeps("no stored deal"):
            s.disk["seed"] = seed
        if not s.keeps("disk after two"):
            s.disk["string"] = s.string
        if not s.keeps("nothing before"):
            n.show(s.pk)
        return {h: dict(dealer=s.name, digest=s.digest, time=s.times[1], tag=H(n.link(s.name, h), asked(n, s.name, h, s.digest, s.times[1]))) for h in s.hosts}

    def holds(s, host, conf, w):
        h = s.hosts[host]      # only the public record of the host is read: the form, its key and the link
        return conf == H(s.net.mac(s.name, host), w) if h.how == "tag" else s.net.valid(h.key[1], conf, w)

    @step("host", "conf", "keys")
    def stored(s, host, conf, keys):
        n, m = s.net, s.mem
        if not m or "entries" not in m or host not in s.hosts:
            raise Refused("base")
        s.need(conf_tested=lambda: s.holds(host, conf, filed(n, s.name, host, s.digest, s.times[1])))
        m["stored"].add(host)
        for v, (ek, sig) in keys.items():
            if s.home.get(v) == host and s.hosts[host].form == "signed" and (not s.keeps("key signed") or any(n.valid(u, sig, signed(n, s.name, s.digest, ek)) for u in ([v] if s.keeps("key holder") else s.holders))):
                m["ek"].setdefault(v, ek)
        return True

    def ready(s): return {i for i, v in enumerate(s.holders) if s.home[v] in s.mem["stored"] and (s.hosts[s.home[v]].form != "signed" or v in s.mem["ek"] or not s.keeps("ready by key"))}

    def go(s, crash=False):
        """Steps 2 and 3. Gives the messages that leave, or None while it waits or if it drops the deal."""
        n, m = s.net, s.mem
        if not m or "entries" not in m:
            return None
        if n.now >= s.times[1] - GAP and s.keeps("too late"):
            s.mem = None
            return None
        ready = s.ready()
        if len(ready) < len(s.holders):
            if n.now < s.times[0] or not s.keeps("first time"):
                return None
            if not all(any(set(S) <= ready - set(L) for S in s.sets) for k in range(0 if s.keeps("empty choice") else s.f, s.f + 1 if s.keeps("losses") else 1) for L in combinations(sorted(ready), k)):
                s.mem = None
                return None
        if not s.sealed:
            s.disk.update(string=s.string, digest=s.digest, time=s.times[1])
            s.mem = dict(open={k: [e] for k, e in m["entries"].items() if k[0] in ready})
            s.out = n.show(s.pk)
            return {(i, S): (s.home[v], dict(dealer=s.name, digest=s.digest, holder=v, tag=H(n.link(s.name, s.home[v]), begun(n, s.name, s.home[v], s.digest, v)))) for i, S in s.mem["open"] for v in [s.holders[i]]}
        one, boxes, coins = s.fresh(), {}, []
        for (i, S), e in m["entries"].items():
            v = s.holders[i]
            ek = s.hosts[s.home[v]].holders[v].ek if s.hosts[s.home[v]].form == "listed" else m["ek"].get(v)
            if i in ready and ek:
                coins.append(s.fresh() if s.keeps("own coins") else one)
                boxes[i, S] = n.seal(ek, coins[-1], e)
        first = dict(list(boxes.items())[:1])
        s.disk.update(string=s.string, digest=s.digest, time=s.times[1], boxes=dict(boxes if s.keeps("write first") or not crash else first))
        s.mem = dict(seed=None if s.keeps("erase seed") else m["seed"], coins=[] if s.keeps("erase coins") else coins)
        s.out = n.show(s.pk)
        return s.again(first) if crash else s.again()

    def carry(s, i, box):
        v = s.holders[i]
        w = handed(s.net, s.name, s.home[v], s.disk["digest"], v, box)
        return s.home[v], dict(dealer=s.name, tag=H(s.net.link(s.name, s.home[v]), w), digest=s.disk["digest"], holder=v, box=box)

    @step("number", "set", "ek", "tag")
    def handing(s, number, set, ek, tag):
        """With no seal an entry goes once. It stays in memory, with the coins of its handing, until the host confirms it or the second time comes. No word of refusal ends it sooner here."""
        n, v, x = s.net, s.holders[number], (s.mem or {}).get("open", {}).get((number, set), ())
        if len(x) != 1 or tag != H(n.link(s.name, s.home[v]), offered(n, s.name, s.home[v], s.digest, v, ek)):
            raise Refused("handing")
        x.append(s.fresh())
        return s.carry(number, n.seal(ek, x[1], x[0]))[1]

    def again(s, boxes=None):
        if s.net.now >= s.disk.get("time", s.times[1]):
            s.disk.pop("boxes", None)
            s.mem = None
        return {k: s.carry(k[0], b) for k, b in (boxes or s.disk.get("boxes", {})).items()}

    @step("number", "set", "conf")
    def kept(s, number, set, conf):
        v = s.holders[number]
        s.need(kept_tested=lambda: s.holds(s.home[v], conf, taken(s.net, s.name, s.home[v], s.disk.get("digest"), v, set)))
        return bool((s.disk.get("boxes", {}) if s.sealed else (s.mem or {}).get("open", {})).pop((number, set), None))

    def restart(s): s.mem = None
    def fall(s, disk=False): s.net.show([s.disk] if disk else [s.disk, s.mem, s.sk, [s.net.link(s.name, h) for h in s.hosts]])


class Member(Party):
    """A step of a pool that opens 32 bytes of each member."""

    @step("commits", "joined")
    def toss(s, commits, joined):
        if len(joined) != 32 * len(commits):
            raise Refused("length")
        return next((i for i, c in enumerate(commits) if c != H(i, joined[32 * i:32 * i + 32])), -1)


class Coordinator(Party):
    @step("replies")
    def join(s, replies):
        s.need(lengths=all(len(r) == 32 for r in replies))
        return b"".join(replies)
