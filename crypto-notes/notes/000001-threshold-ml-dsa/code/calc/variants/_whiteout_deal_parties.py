"""Dealer, hosts and takers of a dealt key of Whiteout or helped Whiteout (Table 2 of proofs/whiteout.md). Tests that a play can drop have a name. base() makes tests with no name, those of the base and some of the table."""
from _inputs_kit import PRIME, H, Net, Party, Refused, flow, step

room = lambda h: min(3, h["budget"] // h["T"])  # sessions that one ledger allows in the small form
name = lambda rec: H("key", rec["head"], rec["rho"], rec["t"])
helped = lambda h: h["form"] != "white"


def at_zero(shares):
    """Interpolation at zero of small shares, given by number."""
    out = [0] * 4
    for i, v in shares.items():
        k = 1
        for j in shares:
            k = k * j * pow(j - i, -1, PRIME) % PRIME if j != i else k
        out = [(a + k * b) % PRIME for a, b in zip(out, v)]
    return tuple(out)


class Small:
    """Keys of four values modulo a small prime, with an ideal image and an ideal signature."""

    def __init__(a): a.keys = {}
    def draw(a, key, h): return tuple(int.from_bytes(flow(4, key, n), "little") % PRIME for n in range(4))
    flat = draw
    def clear(a, v): return (0,) * 4
    def share(a, h, s, co, i): return tuple((x + sum(c[n] * i ** (k + 1) for k, c in enumerate(co))) % PRIME for n, x in enumerate(s))
    def image(a, rho, s): return a.keys.setdefault(H("pk", rho, H("t1", rho, s)), s) and (H("t1", rho, s), H("t0", rho, s))
    def key(a, rho, t): return H("pk", rho, t[0])
    def sign(a, s, msg): return H("signature", s, msg)
    def verify(a, pk, msg, sig): return pk in a.keys and sig == a.sign(a.keys[pk], msg)


class World(Net):
    """Links with a key for each pair, sealed bodies, a box for sessions and faults. stuck makes the source of a dealer repeat, and set holds the bytes that the adversary gives the source of a host."""

    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.ar, w.pairs, w.sealed, w.box, w.fault, w.stuck, w.answers, w.set = Small(), {}, {}, {}, {}, False, {}, {}

    def shapes(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    def link(w, a, b): return w.pairs.setdefault(frozenset((a, b)), w.rng.bytes(32))

    def seal(w, body, ek=None, link=None):
        at = w.rng.bytes(32)
        w.sealed[at] = (ek, link, body)
        return at

    def open(w, at, dk=None, link=None):
        ek, key, body = w.sealed.get(at, (None, None, None))
        return body if (not ek or dk and flow(32, "kem", dk) == ek) and (not key or key == link) else None

    def handing(w, body, ek, link):
        fresh = w.shapes("fresh keys")
        return w.seal(body, fresh and ek, (not fresh or w.shapes("key hashes link")) and link)


class End(Party):
    def base(s, ok, why="base"):
        if not ok and not s.corrupt:
            raise Refused(why)

    def must(s, rule, ok): s.need(**{rule.replace(" ", "_"): ok})

    def tag(s, kind, frm, to, deal, body):
        w = s.net
        named = kind not in ("report", "verdict", "confirmation") or w.shapes(kind + " names deal")
        return H(w.link(frm, to), w.shapes("kind") and kind, w.shapes("ends") and (frm, to), named and deal, body)

    def word(s, kind, to, deal, body=None): return dict(kind=kind, frm=s.name, to=to, deal=deal, body=body, tag=s.tag(kind, s.name, to, deal, body))
    def heard(s, want, kind, frm, to, deal, body, tag): s.base(kind == want and to == s.name and frm != to and tag == s.tag(kind, frm, to, deal, body), "link")


def check(st): return H("check", {k: v for k, v in st.items() if k != "check"})


def commit(gid, copy, run, i, data):
    """Whiteout commits under the name of the group, and the helped form under the digest of the request, which holds the copy of the name."""
    return H("commit", gid, i, data) if copy is None else H("com", H("request", copy, run), i, data)


def valid(h): return 2 <= h["T"] <= h["N"] and 0 <= h["f"] < h["T"] and h["origin"] == "dealer"


def load(rec, st, first=False):
    """The tests of the crates: Group::decode and Party::load, or Party::start and Party::first, where rec is the record in the disk."""
    h = rec["head"]
    ok = valid(h) and st["check"] == check(st) and 1 <= st["i"] <= h["N"] and (helped(h) or st["gid"] == name(rec))
    return ok and not (first and helped(h) and (bytes(32) in st["K"].values() or st["used"] or st["link"] != H("link", name(rec), 0)))


def states(ar, h, rec, s, co, K):
    out = {}
    for i in range(1, h["N"] + 1):
        st = dict(i=i, share=ar.share(h, s, co, i), K={j: K[min(i, j), max(i, j)] for j in range(1, h["N"] + 1)}, used=0)
        st |= dict(rec=rec, link=H("link", name(rec), 0)) if helped(h) else dict(gid=name(rec))
        out[i] = st | dict(check=check(st))
    return out


WORD = ("kind", "frm", "to", "deal", "body", "tag")


class Dealer(End):
    """disk holds what lasts. All else dies at a restart. cap is its caller's bound on deals."""

    def __init__(s, net, who, cap=3, corrupt=False):
        super().__init__(net, who, corrupt)
        s.sk, s.vk = net.pair("sig")
        s.cap, s.disk, s.runs = cap, dict(count={}, tries=[], deals={}), 0
        s.boot()

    def boot(s):
        s.count, s.mem, s.late, s.sure, s.left = {}, {}, {}, {}, None
        for d in s.disk["deals"].values():
            d["verdict"] = d["verdict"] or "dropped"

    def stream(s, seed, h):
        ar, N, f = s.net.ar, h["N"], s.net.fault
        x = dict(rho=H(seed, h, "rho"), s=ar.draw(H(seed, h, "s"), h), co=[ar.flat(H(seed, h, "co", k), h) for k in range(h["T"] - 1)])
        x["K"] = {(i, j): H(seed, h, "pair", i, j) for j in range(1, N + 1) for i in range(1, j + 1)}
        if s.runs in f.get("clear", ()):
            x["co"][-1] = ar.clear(x["co"][-1])
        if f.get("bits") == s.runs:
            x["s"] = (x["s"][0] & ~255,) + x["s"][1:]
        s.runs += 1
        return x

    def build(s, h, x):
        rec = dict(head=h, rho=x["rho"], t=s.net.ar.image(x["rho"], x["s"]))
        out = states(s.net.ar, h, rec, x["s"], x["co"], x["K"])
        if s.net.fault.get("share") == s.runs - 1:
            st = dict(out[3], share=s.net.ar.clear(out[3]["share"]))
            out[3] = st | dict(check=check(st))
        return rec, out

    @step("purpose", "head", "hosts")
    def start(s, purpose, head, hosts):
        """From its caller. hosts gives the host of each number."""
        h = head
        s.base(valid(h) and sorted(hosts) == list(range(1, h["N"] + 1)))
        helped(h) or s.must("allowance", "budget" not in h or room(h) > 0)
        book, at = s.book(), (purpose, s.keeps("one count") or H(h))
        tried = [k for p, k in s.disk["tries"] if p == purpose] if s.keeps("count above record") and not s.net.fault.get("record") else []
        n = max([0 if s.net.fault.get("count") else book.get(at, 0)] + tried) + 1
        s.base(n <= s.cap, "cap")
        book[at] = n
        s.keeps("entry at raise") and s.disk["tries"].append((purpose, n))
        for old in s.waiting(purpose):
            s.end(old, "dropped")
        seed, s.runs = s.net.pairs.setdefault("stuck", s.fresh()) if s.net.stuck else s.fresh(), 0
        seed = s.net.fault.get("seed", seed)
        x = s.stream(seed, h)
        one, two = s.build(h, x), s.build(h, s.stream(seed, h) if s.keeps("runs apart") else x)
        if s.keeps("compute twice") and H(one) != H(two):
            book[at] -= not s.keeps("differences count")
            raise Refused("compute twice")
        deal = name(one[0])
        s.left = None if s.keeps("known name erases") else seed
        s.must("name is new", deal not in s.disk["deals"])
        s.left = None
        s.keeps("entry at raise") or s.disk["tries"].append((purpose, n))
        out = one if s.keeps("hand compared") else s.build(h, s.stream(seed, h))
        s.disk["deals"][deal] = dict(purpose=purpose, at=at, rec=one[0], hosts=hosts, n=n, verdict=None, string=None)
        kept = one if s.keeps("checks compared") else out if out is not one else s.build(h, s.stream(seed, h))
        s.mem[deal] = dict(out=out[1], checks={i: st["check"] for i, st in kept[1].items()}, got=[], handed=set())
        s.keeps("seed erased") or s.disk.update(seed=seed)
        s.keeps("states erased") or s.disk.update(out=list(out[1].values()))
        return deal

    def book(s): return s.disk["count"] if s.keeps("count on disk") else s.count
    def hosts(s, deal): return s.net.fault.get("list") or s.disk["deals"][deal]["hosts"]  # a fault may strike the copy in use

    @step("deal")
    def show(s, deal):
        s.base(deal in s.disk["deals"])
        s.must("record after verdict", s.verdict(deal) == "stands")
        return s.disk["deals"][deal]["rec"]

    def waiting(s, purpose): return [deal for deal in s.mem if s.disk["deals"][deal]["purpose"] == purpose]

    @step(*WORD)
    def hand(s, **m):
        """On the fresh key that a host offers for its handing. The offer names the purpose."""
        s.heard("offer", **m)
        deal = next(iter(s.waiting(s.net.fault.get("look-up") or m["deal"])), None)
        s.base(deal and m["frm"] in s.hosts(deal).values() and m["frm"] not in s.mem[deal]["handed"])
        d, x, route = s.disk["deals"][deal], s.mem[deal], s.net.fault.get("route", {})
        x["handed"].add(m["frm"])
        own = [i for i, who in s.hosts(deal).items() if route.get(i, who) == m["frm"]]
        body = dict(purpose=d["purpose"], rec=d["rec"], states=[x["out"][i] for i in (own if s.keeps("own states only") else d["hosts"])])
        body["states"] += [x["out"][i] for i, who in s.net.fault.get("beside", {}).items() if who == m["frm"]]
        last = len(x["handed"]) == len(set(s.hosts(deal).values()))
        x["out"] = {i: st for i, st in x["out"].items() if not last and not (i in own and s.keeps("own states only"))}
        return s.word("handing", m["frm"], deal, s.net.handing(body, m["body"], s.net.link(s.name, m["frm"])))

    def verdict(s, deal): return s.late.get(deal) or s.disk["deals"][deal]["verdict"]

    def end(s, deal, verdict):
        if s.keeps("verdict stored first"):
            s.disk["deals"][deal]["verdict"] = verdict
        else:
            s.late[deal] = verdict
        s.mem.pop(deal, None)
        return verdict

    @step(*WORD)
    def report(s, **m):
        s.heard("report", **m)
        x, body = s.mem.get(m["deal"]), s.net.open(m["body"], link=s.net.link(s.name, m["frm"]))
        s.base(x and body)
        d, (i, value) = s.disk["deals"][m["deal"]], body
        s.base(i in d["hosts"])
        s.must("report from its host", s.hosts(m["deal"])[i] == m["frm"])
        s.must("distinct numbers", i not in x["got"])
        if s.keeps("check is equal") and value != x["checks"][i]:
            s.end(m["deal"], "dropped")
            raise Refused("check is equal")
        x["got"].append(i)
        return s.end(m["deal"], "stands") if len(x["got"]) >= d["rec"]["head"]["N" if s.keeps("all report") else "T"] else "counted"

    @step("deal")
    def timeout(s, deal):
        """From the clock of its caller."""
        s.base(deal in s.disk["deals"])
        s.must("verdict final", not s.verdict(deal))
        return s.end(deal, "dropped")

    @step(*WORD)
    def request(s, **m):
        s.heard("request", **m)
        s.base(m["deal"] in s.disk["deals"] and s.verdict(m["deal"]) and m["frm"] in s.hosts(m["deal"]).values())
        return s.word("verdict", m["frm"], m["deal"], s.verdict(m["deal"]))

    def words(s, deal): return {who: s.word("verdict", who, deal, s.verdict(deal)) for who in set(s.hosts(deal).values())} if s.verdict(deal) else {}

    @step(*WORD)
    def confirmation(s, **m):
        s.heard("confirmation", **m)
        d = s.disk["deals"].get(m["deal"])
        s.base(d and s.verdict(m["deal"]) == "stands" and m["frm"] in s.hosts(m["deal"]).values())
        got = s.sure.setdefault(m["deal"], [])
        s.must("distinct hosts", m["frm"] not in got)
        got.append(m["frm"])
        return "counted"

    @step("deal")
    def give(s, deal):
        """The string, to whoever asks."""
        s.base(deal in s.disk["deals"] and s.verdict(deal) == "stands")
        d = s.disk["deals"][deal]
        newest, order = d["n"] == s.book().get(d["at"]), list(s.disk["deals"])
        s.must("until a later string", not any(e["string"] and e["purpose"] == d["purpose"] for k in order[order.index(deal) + 1:] for e in [s.disk["deals"][k]]))
        if d["string"]:
            s.base(s.keeps("string outlasts") or newest)
            return d["string"]
        x, got = s.string(deal), s.sure.get(deal, [])
        listed = set((x["hosts"] if s.keeps("one list") else s.hosts(deal)).values())
        s.must("newest only", newest)
        s.must("all confirm", len([who for who in got if who in listed]) >= len(listed))
        true = dict(purpose=d["purpose"], n=d["n"], rec=d["rec"], deal=deal, hosts=d["hosts"], pk=s.net.ar.key(d["rec"]["rho"], d["rec"]["t"]))
        s.must("string read back", all(H(x[k]) == H(v) for k, v in true.items() if k in x))
        s.must("signature verified", s.net.valid(s.vk, x["sig"], *signed(s.net, x)))
        d["string"] = x if s.keeps("string stored") else None
        return x

    def string(s, deal):
        d, ar = s.disk["deals"][deal], s.net.ar
        fault = s.net.fault.get("string")
        rec, bad = d["rec"], dict(d["rec"], t=ar.image(d["rec"]["rho"], (0,) * 4)) if fault in ("key", "record") else None
        rec = bad if fault == "record" else rec
        x = dict(label="key", purpose="b" if fault == "purpose" else d["purpose"], n=d["n"], rec=rec, deal=deal if s.keeps("name kept") else name(rec), hosts=d["hosts"])
        s.net.shapes("key from record") or x.update(pk=ar.key(rec["rho"], (bad or rec)["t"]))
        return x | dict(by=s.vk, sig=s.net.sign(s.sk, *signed(s.net, x | s.net.fault.get("signing", {}))))

    @step("purpose", "n", "rec", "deal", "hosts")
    def notary(s, **x):
        """Another use of the key, which signs what anyone brings, under a label of its own."""
        return s.net.sign(s.sk, *signed(s.net, x | dict(label="other")))

    def spill(s):
        """A late read: all byte strings and states in store and memory, and the keys of its links."""
        def parts(x):
            if isinstance(x, bytes) or isinstance(x, dict) and "share" in x:
                return [x]
            inner = [*x, *x.values()] if isinstance(x, dict) else x if isinstance(x, (list, tuple, set)) else ()
            return [y for z in inner for y in parts(z)]
        return parts({k: v for k, v in vars(s).items() if k != "net"}) + [k for ends, k in s.net.pairs.items() if isinstance(ends, frozenset) and s.name in ends]


def signed(w, x): return [x.get("pk")] + [w.shapes("string holds " + k) and x[f] for k, f in (("label", "label"), ("purpose", "purpose"), ("count", "n"), ("record", "rec"), ("name", "deal"), ("list", "hosts"))]


class Host(End):
    """names is the store that no restore reaches, and disk holds the states. expects gives the numbers for each dealer and purpose that its application names."""

    def __init__(s, net, who, expects, corrupt=False):
        super().__init__(net, who, corrupt)
        s.expects, s.names, s.disk, s.side, s.approved, s.apps, s.torn, s.crash, s.reset, s.got = expects, {}, {}, {}, set(), {}, False, False, False, []
        s.boot()

    def boot(s): s.dk, s.copy, s.soft = {}, {}, {}

    @step("dealer", "purpose")
    def offer(s, dealer, purpose):
        s.must("named dealer", (dealer, purpose) in s.expects)
        at = (dealer, purpose if s.keeps("offers by purpose") else None)
        s.must("one live offer", at not in s.dk)
        s.dk[at], s.last = s.net.set.get(s.name) or s.fresh(), purpose
        return s.word("offer", dealer, purpose, flow(32, "kem", s.dk[at]))

    @step(*WORD)
    def handing(s, **m):
        s.heard("handing", **m)
        live = [(at, body) for at, dk in s.dk.items() if at[0] == m["frm"] for body in [s.net.open(m["body"], dk, s.net.link(s.name, m["frm"]))] if body or not s.keeps("offer outlives a miss")]
        s.base(live, "link")
        (at, body), deal = live[0], m["deal"]
        del s.dk[at]
        s.base(body, "link")
        at, rec, sts = (at[0], at[1] or s.last), body["rec"], body["states"]
        s.corrupt and s.got.extend(sts)
        s.base(sts and deal == name(rec) and all(name(st.get("rec", rec)) == deal and load(rec, st, True) for st in sts))
        numbers, old = [st["i"] for st in sts], s.names.get(deal)
        s.must("purpose in handing", body["purpose"] == at[1])
        s.must("numbers expected", at not in s.expects or sorted(numbers) == s.expects[at])
        s.must("name not held", not old or not set(numbers) & set(old["numbers"]))
        s.must("held under any number", not old or set(numbers) & set(old["numbers"]))
        for x in s.names.values():
            (x["dealer"], x["purpose"]) == at and x["later"].add(deal)
        s.names[deal] = dict(dealer=at[0], purpose=at[1], numbers=sorted(set(numbers) | set(old["numbers"] if old else ())), helped=helped(rec["head"]), later=set())
        s.side.pop(deal, None)
        for st in sts:
            s.disk[deal, st["i"]] = (None if "rec" in st else rec, dict(st, share=s.net.ar.clear(st["share"])) if s.torn else st)
            s.copy[deal, st["i"]] = None if s.keeps("report from store") else st
        return True

    def told(s, deal): return s.soft.get(deal) or s.names[deal].get("word") or s.side.get(deal)

    def read(s, deal, i, first=False):
        rec, st = s.disk.get((deal, i), (None, None))
        s.base(st, "load")
        rec, bit = rec or st["rec"], s.net.fault.get("read")
        st = st if bit is None else dict(st, share=tuple(v & ~(1 << bit % 15) if n == bit // 15 else v for n, v in enumerate(st["share"])))
        s.base(load(rec, st, first), "load")
        s.need(name_at_load=name(rec) == deal, number_at_load=st["i"] == i)
        return rec, st

    @step("deal")
    def reports(s, deal):
        s.base(deal in s.names and not s.told(deal))
        x = s.names[deal]
        if x.get("mark"):
            s.note(deal, "dropped")
            raise Refused("mark before read-back")
        x["mark"] = s.keeps("mark before read-back")
        try:
            sts = [s.copy.get((deal, i)) or s.read(deal, i, True)[1] for i in x["numbers"]]
        except Refused:
            if not s.reset and s.keeps("failed read-back gives up"):  # a reset after the test loses all later writes
                s.note(deal, "dropped")
            raise
        x["mark"] = False
        return [s.word("report", x["dealer"], deal, s.net.seal((st["i"], st["check"]), link=s.net.link(s.name, x["dealer"]))) for st in sts]

    def note(s, deal, verdict):
        x = s.names[deal]
        if not s.keeps("word stored first") and s.crash:
            s.soft[deal] = verdict
        elif x["helped"] and not s.keeps("word beyond restore"):
            s.side[deal] = verdict
        else:
            x["word"] = verdict
        verdict == "dropped" and s.erase(deal)

    def erase(s, deal): [s.disk.pop((deal, i), None) for i in s.names[deal]["numbers"]]

    @step(*WORD)
    def verdict(s, **m):
        s.heard("verdict", **m)
        deal = m["deal"]
        s.base(deal in s.names and m["body"] in ("stands", "dropped"))
        s.must("dealer of name", m["frm"] == s.names[deal]["dealer"])
        s.names[deal].get("mark") and not s.told(deal) and s.note(deal, "dropped")
        s.must("first word", s.told(deal) in (None, m["body"]))
        if s.crash and s.keeps("word stored first"):
            raise Refused("crash")
        s.note(deal, m["body"])
        return s.word("confirmation", m["frm"], deal) if m["body"] == "stands" else "erased"

    @step("deal")
    def ask(s, deal):
        s.base(deal in s.names and not s.told(deal))
        return s.word("request", s.names[deal]["dealer"], deal)

    @step("deal")
    def give_up(s, deal):
        """From its application."""
        s.base(deal in s.names)
        s.must("give up with no word", not s.told(deal))
        s.note(deal, "dropped") if s.keeps("give up marks") else s.erase(deal)
        return True

    @step("purpose", "deal")
    def retire(s, purpose, deal):
        """From its application, with which the host shares its memory."""
        s.base(deal in s.names)
        x = s.names[deal]
        apps = [app for app in s.apps.values() if (app.dealer, app.purpose) == (x["dealer"], x["purpose"]) or not s.keeps("retire on own string")]
        closed = any(app.taken & ({deal} | x["later"]) for app in apps) or x["later"] and not s.keeps("later string")
        s.need(retire_for_purpose=x["purpose"] == purpose, retire_when_closed=closed)
        x["retired"] = s.keeps("mark retired")
        s.erase(deal)
        return True

    def restore(s): s.side = {}

    @step("purpose", "msg", "deal?")
    def approve(s, purpose, msg, deal=None):
        """The application approves for the key of a purpose, whose name it took with a string. A coordinator may name another."""
        app = s.apps.get(purpose)
        at = app and app.deal if s.keeps("approval by string") else deal
        s.base(at in s.names and not s.names[at].get("retired"))
        s.need(held_for_purpose=s.names[at]["purpose"] == purpose, held_from_dealer=not app or s.names[at]["dealer"] == app.dealer)
        s.approved |= {(at, i, msg) for i in s.names[at]["numbers"]}
        return True

    @step("deal", "i")
    def ready(s, deal, i):
        """A load, and a request that needs no approval and spends no allowance, as Commit or Hello."""
        s.base(deal in s.names and i in s.names[deal]["numbers"] and not s.names[deal].get("retired"))
        s.must("serve after word", s.told(deal) == "stands")
        return bool(s.read(deal, i))

    @step("deal", "i", "msg", "run", "copy?")
    def serve(s, deal, i, msg, run, copy=None):
        """deal and i come from the link. A request of the helped form holds a copy of the name, and a request of Whiteout shows none."""
        s.base(deal in s.names and (deal, i, msg) in s.approved and not s.names[deal].get("retired"))
        s.must("serve after word", s.told(deal) == "stands")
        s.names[deal]["helped"] and s.must("copy of name", copy == deal)
        rec, st = s.read(deal, i)
        s.base(copy == (name(rec) if helped(rec["head"]) else None), "request")  # line 1 of Deal, on the name that the process forms from its record
        s.base(st["used"] < room(rec["head"]), "room")
        helped(rec["head"]) or s.must("place at write", (st["gid"], st["i"]) == (deal, i))  # section 3 of specs/whiteout.md: a state is written only under its own name and number
        st = dict(st, used=st["used"] + 1)
        s.disk[deal, i] = (s.disk[deal, i][0], st | dict(check=check(st)))
        s.net.box.setdefault(run, {})[st["i"]] = st["share"]
        s.net.answers[deal, st["i"]] = s.net.answers.get((deal, st["i"]), 0) + 1
        data = s.fresh()
        return dict(data=data, cm=commit(name(rec), copy, run, i, data))


class Taker(End):
    """An outsider, a coordinator or the application of a host, with its own record of dealer, purpose, head and list, and a cap of 3."""

    def __init__(s, net, dealer, vk, purpose, head, hosts):
        super().__init__(net, "taker")
        s.dealer, s.vk, s.purpose, s.head, s.hosts, s.pk, s.deal, s.gid, s.n, s.last, s.taken, s.named = dealer, vk, purpose, head, hosts, None, None, None, 0, None, set(), []

    @step("label", "purpose", "n", "rec", "deal", "hosts", "by", "sig", "pk?")
    def take(s, **x):
        rec = x["rec"]
        s.base(x["label"] == "key" and s.net.valid(s.vk if s.keeps("dealer key") else x["by"], x["sig"], *signed(s.net, x)), "signature")
        s.base(valid(rec["head"]))
        s.need(own_purpose=x["purpose"] == s.purpose, own_head=rec["head"] == s.head, own_list=x["hosts"] == s.hosts, record_gives_name=name(rec) == x["deal"], own_cap=x["n"] <= 3, no_older_string=x["n"] > s.n or H(x) == s.last)
        s.pk, s.deal, s.gid, s.n = s.net.ar.key(rec["rho"], rec["t"]) if s.keeps("key from record") else x["pk"], x["deal"], name(rec), x["n"]
        s.last = H(x)
        s.taken.add(s.deal)
        return True

    def session(s, hosts, S, msg):
        """A session of an honest coordinator on an ideal box. It names the sender of an opening that fails under the name that it forms from its record."""
        run, more = s.net.rng.bytes(16), dict(copy=s.gid) if helped(s.head) else {}
        got = {i: hosts[s.hosts[i]].serve(deal=s.deal, i=i, msg=msg, run=run, **more) for i in S}
        s.named += [i for i, r in got.items() if r and r["cm"] != commit(s.gid, more.get("copy"), run, i, r["data"])]
        box = s.net.box.get(run, {})
        return all(got.values()) and sorted(box) == sorted(S) and s.net.ar.verify(s.pk, msg, s.net.ar.sign(at_zero(box), msg))
