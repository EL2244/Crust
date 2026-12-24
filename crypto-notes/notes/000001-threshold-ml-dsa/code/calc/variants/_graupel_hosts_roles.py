"""Operators, a dealer and users with the tests of Tables B and C of proofs/graupel-keygen.md."""
from _graupel_hosts_host import *


class Operator(Party):
    """Speaks for one host. The ledger is durable. Words between operators are signed under keys that no host holds.
    A naming holds kind, key, T, order and the lines, each with its operator. An entry holds order, T and lines of a committee of a key.
    A further version of an entry stands under a name of its own, and root gives its hash."""

    def __init__(s, w, name, corrupt=False):
        super().__init__(w, name, corrupt)
        s.chan, cvk = w.pair("sig")
        s.sk, s.vk = w.pair("sig")
        if corrupt:
            w.tell(s.chan, s.sk)
        s.host, s.n, s.said = Host(w, name, cvk, corrupt, s.chan), 0, []
        s.ledger = dict(named={}, drawn={}, listed={}, approved={}, words={}, coms={}, first={}, given={}, took=set(), root={}, filed=set(), files={}, runs={})
        s.save()

    def say(s, verb, **args):
        s.n += 1
        m = dict(life=s.host.life, count=s.n, verb=verb, args=args)
        m["sig"] = s.net.sign(s.chan, "word", m["life"], m["count"], verb, args)
        s.said.append(s.net.show(m))
        return s.host.word(**m)

    def state(s):
        t = s.say("tell") or dict(places={}, files={})
        [s.filed(f) for k, f in t["files"].items() if f and k in s.ledger["coms"] and s.net.holds(k, f) and s.keeps("file from the host")]
        return t["places"]

    def save(s): s.backup = wire(s.ledger)

    def reboot(s):
        """With the rule dropped, the ledger is set back to the last backup."""
        if s.gone("ledger kept"):
            s.ledger = wire(s.backup)

    def coms(s, key): return s.ledger["coms"].get(key, {})
    def root(s, c): return s.ledger["root"].get(c, c)
    def top(s, key, but=None): return max((e["order"] for c, e in s.coms(key).items() if c != but and (s.keeps("failed orders") or c in s.ledger["filed"])), default=0)

    @step("n")
    def named(s, n):
        top = s.top(n["key"])
        base(n["kind"] != "deal" or n["order"] == 0)
        s.need(order_above=not n["key"] or n["order"] > top, small_step=n["order"] < top + STEP)
        s.ledger["named"][H(n)] = n
        return dict(done=True)

    @step("n")
    def draw(s, n):
        base(H(n) in s.ledger["named"] or s.corrupt)
        x = s.say("draw", kind=n["kind"], key=n["key"], order=n["order"])
        if x:
            s.ledger["drawn"][x["ek"]] = n
        return x

    def fits(s, n, d):
        base(H(n) in s.ledger["named"] or s.corrupt)
        s.need(T_as_named=d["T"] == n["T"], order_as_named=d["order"] == n["order"])
        base(len(d["keys"]) == len(n["lines"]))

    def text(s, n, d, j): return ("confirm", com(d), j) + ((n["kind"], n["key"]) if not s.gone("kind in a word") else ())
    def gone(s, rule): return s.host.gone(rule)

    @step("n", "d", "j")
    def confirm(s, n, d, j):
        s.fits(n, d)
        base(1 <= j <= len(d["keys"]))
        ek = d["keys"][j - 1]
        s.need(own_line=s.ledger["drawn"].get(ek) == n, listed_once=s.ledger["listed"].get(ek, com(d)) == com(d))
        s.ledger["listed"][ek] = com(d)
        sk = s.sk if not s.gone("outside channel") else s.host.disk.read(("lasting",))
        return dict(j=j, sig=s.net.sign(sk, *s.text(n, d, j)))

    @step("n", "d", "words")
    def approve(s, n, d, words):
        s.fits(n, d)
        vk = lambda x: x["op"] if not s.gone("outside channel") else x["host"]
        good = {x["j"] for x in words if 1 <= x["j"] <= len(n["lines"]) and s.net.valid(vk(n["lines"][x["j"] - 1]), x["sig"], *s.text(n, d, x["j"]))}
        s.need(all_lines=len(good) == len(n["lines"]))
        s.ledger["approved"][com(d)] = n
        e = dict(order=d["order"], T=d["T"], lines=n["lines"])
        return dict(key=n["key"], com=com(d), e=e, vk=s.vk, sig=s.net.sign(s.sk, "approve", n["key"], com(d), e))

    def leading(s, key):
        """The committee of the highest file, or with none the one given at the join, or else the first one."""
        f = s.ledger["files"].get(key)
        return f["report"]["com"] if f else s.ledger["given"].get(key, s.ledger["first"].get(key))

    @step("key", "com", "e", "vk", "sig")
    def notice(s, key, com, e, vk, sig):
        """An approval enters the ledger on equal words of operators for T lines of the leading committee. The reply holds the words to hand on."""
        old = s.coms(key).get(com)
        base(key in s.ledger["coms"] and (old != e if s.keeps("each version") else not old) and s.net.valid(vk, sig, "approve", key, com, e))
        got = s.ledger["words"].setdefault(H(key, com, e), {})
        got[vk] = dict(key=key, com=com, e=e, vk=vk, sig=sig)
        s.need(order_at_an_entry=e["order"] < s.top(key) + STEP)
        who = [c for h, c in s.coms(key).items() if h == s.leading(key) or not s.keeps("leading committee")]
        if any(sum(x["op"] in got for x in c["lines"]) >= (c["T"] if s.keeps("T approvals") else 1) for c in who):
            if old:
                s.ledger["coms"][key][H(com, old)], s.ledger["root"][H(com, old)] = old, com
                s.ledger["took"].update([H(com, old)] if com in s.ledger["took"] else [])
            s.ledger["coms"][key][com] = e
            s.ledger["took"].discard(com)
            return list(got.values()) if s.keeps("words handed on") else None

    def enter(s):
        """A first committee enters under the key that the own host has stored for it."""
        for ek, t in s.state().items():
            n, L = s.ledger["drawn"].get(ek), s.ledger
            if n and not n["key"] and t["key"] and t["share"] and ek in L["listed"] and (t["key"] not in L["coms"] or (s.keeps("generated enters") if n["kind"] == "keygen" else not s.keeps("one first committee"))):
                if L["listed"][ek] not in s.coms(t["key"]):
                    L["coms"].setdefault(t["key"], {})[L["listed"][ek]] = dict(order=n["order"], T=n["T"], lines=n["lines"])
                    if n["kind"] == "keygen" or t["key"] not in L["first"] or not s.keeps("first stays"):
                        L["first"][t["key"]] = L["listed"][ek]

    def lists(s, key):
        body = dict(coms=wire([(s.root(c), e) for c, e in s.coms(key).items()]), file=s.ledger["files"].get(key))
        return dict(body=body, vk=s.vk, sig=s.net.sign(s.sk, "lists", key, body))

    @step("key", "com", "e", "lists")
    def join(s, key, com, e, lists):
        """key, com and e come from whoever gave the key. The union of T or more ledgers counts, less what T of them lack."""
        ok = {x["vk"]: x["body"] for x in lists if s.net.valid(x["vk"], x["sig"], "lists", key, x["body"])}
        ok = [ok[y["op"]] for y in e["lines"] if y["op"] in ok]
        s.need(T_ledgers=len(ok) >= e["T"], end_of_a_join=s.leading(key) in (None, com))
        mine, took = s.ledger["coms"].setdefault(key, {}), s.ledger["took"]
        mine.setdefault(com, e), s.ledger["given"].setdefault(key, com)
        [s.filed(b["file"]) for b in ok if b["file"] and s.net.holds(key, b["file"]) and s.keeps("files at a join")]
        lack = lambda c, x: sum((c, x) not in b["coms"] for b in ok) >= e["T"] and s.keeps("denied entries go")
        [mine.pop(c) for c in list(mine) if c in took and lack(s.root(c), mine[c])]
        for k in [k for k in mine if s.root(k) not in mine]:
            c = s.root(k)
            if c not in mine:
                mine[c] = mine.pop(k)
                took.add(c) if k in took else took.discard(c)
        for b in ok if s.keeps("lists at a join") else []:
            for c, x in b["coms"]:
                k = H(c, x) if c in mine else c
                if all((s.root(h), y) != (c, x) for h, y in mine.items()) and not lack(c, x) and (k == c or s.keeps("each version")):
                    mine[k], s.ledger["root"][k] = x, c
                    took.add(k)

    def filed(s, file):
        key, rep = key_of(file["report"]["gk"]), file["report"]
        s.ledger["filed"].add(rep["com"])
        old = s.ledger["files"].get(key)
        if not old or old["report"]["order"] < rep["order"] or not s.keeps("highest file"):
            s.ledger["files"][key] = file

    def counted(s, what):
        n = s.ledger["runs"].get(what, 0)
        s.need(cap=n < CAP)
        s.ledger["runs"][what] = n + 1

    @step("d", "j")
    def keygen(s, d, j):
        base(s.ledger["approved"].get(com(d), {}).get("kind") == "keygen" or s.corrupt)
        s.need(no_retry_after_a_note=lambda: not s.state().get(d["keys"][j - 1], {}).get("noted"))
        s.counted((com(d), j))
        return s.say("keygen", d=d, j=j)

    @step("d", "j", "dealer")
    def link(s, d, j, dealer):
        base(s.ledger["approved"].get(com(d), {}).get("kind") == "deal" or s.corrupt)
        return s.linked(d, j, dealer)

    def linked(s, d, j, dealer):
        x = s.say("link", d=d, j=j, dealer=dealer)
        return x and dict(x, sig=s.net.sign(s.sk, "link", com(d), j, dealer, x["ct"]))

    @step("gk", "old", "new", "S", "side", "j")
    def request(s, gk, old, new, S, side, j):
        key, c = key_of(gk), com(new)
        s.need(approved=s.ledger["approved"].get(c, {}).get("key") == key and c in s.coms(key), tell_below=all(e["order"] < new["order"] or s.root(x) == c for x, e in s.coms(key).items()))
        s.counted((com(old) if side == "old" else c, j))
        return s.say("request", gk=gk, old=old, new=new, S=S, side=side, j=j)

    @step("p")
    def report(s, p):
        x = s.say("report", p=p)
        return x and dict(x, sig=s.net.sign(s.sk if not s.gone("path secret") else s.host.disk.read(("lasting",)), "report", x))

    @step("file")
    def keep(s, file):
        """The file enters the ledger. The reply names the hosts to which it goes, and the operators."""
        key = key_of(file["report"]["gk"])
        s.enter()
        base(key in s.ledger["coms"] and s.net.holds(key, file))
        s.filed(file)
        low = min(e["order"] for e in s.coms(key).values())
        names = sorted({x["name"] for c, e in s.coms(key).items() for x in e["lines"] if s.keeps("hand to given up") or c in s.ledger["filed"] or e["order"] == low})
        return dict(hosts=names, ops=names if s.keeps("file to operators") else [])

    @step("key")
    def hand(s, key):
        base(key in s.ledger["files"])
        return s.say("file", file=s.ledger["files"][key])

    @step("file")
    def close(s, file):
        """A set time after notes and files: give up what holds no share, and hand the file again. file is one that it was given, or None. The reply is that of keep."""
        if file:
            s.keep(file=file)
        for ek, t in s.state().items():
            n = s.ledger["drawn"].get(ek, {})
            f = s.ledger["files"].get(n.get("key"))
            if t["keys"] and not t["share"] and (t["noted"] and s.keeps("give up noted") or f and f["report"]["order"] > n["order"] and s.keeps("give up after a file")):
                s.say("give_up", ek=ek)
        if file and s.keeps("hand again"):
            to = s.keep(file=file)
            s.hand(key=key_of(file["report"]["gk"]))
            return to

    def ended(s, ek):
        """Whether the operator counts this place as erased."""
        t = s.say("tell")
        t = t and t["places"].get(ek, {})
        return t is not None and not t.get("keys") and not (s.keeps("share in the count") and (t.get("link") or t.get("share")))


class Dealer(Party):
    def __init__(s, w, corrupt=False, pk=None):
        super().__init__(w, "dealer", corrupt)
        s.dk, s.ek = w.pair("kem")
        s.pk = pk or w.key(own=corrupt)
        s.state = [s.dk, w.gsk[s.pk], w.val[s.pk]]
        if corrupt:
            w.tell(s.dk)

    @step("d", "lines", "links", "handle?")
    def deal(s, d, lines, links, handle=None):
        w, N = s.net, len(d["keys"])
        base(all(1 <= j <= N for j in links))
        s.need(authentic_link=all(w.valid(lines[j - 1]["op"], x["sig"], "link", com(d), j, s.ek, x["ct"]) for j, x in links.items()))
        th = H(w.tab[s.pk])
        s.gk = dict(handle=th if handle is None else handle, T=d["T"], N=N, pk=s.pk, th=th)
        poly = [w.val[s.pk]] + list(w.stream(s.fresh(), d["T"] - 1, "poly"))
        pair = {(i, j): s.fresh() for i in range(1, N + 1) for j in range(1, i)}
        out, s.lk = {}, {j: w.decaps(s.dk, x["ct"]) for j, x in links.items()}
        for j, lk in s.lk.items():
            rec = dict(gk=s.gk, j=j, point=ev(poly, j) + w.stream(lk, 1, "pad")[0], k={i: xor(pair[max(i, j), min(i, j)], w.F(lk, "k", i)) for i in range(1, N + 1) if i != j},
                       ck=xor(s.fresh(), w.F(lk, "ck")), order=d["order"], com=com(d), origin=ZERO, mark=1)
            box = dict(rec=rec, table=w.tab[s.pk])
            out[j] = dict(com=com(d), j=j, from_=s.ek, box=box, tag=w.F(lk, "tag", box))
        return w.show(out)

    @step("reports")
    def publish(s, reports):
        base(len(s.lk) == s.gk["N"] and all(reports.get(j) == s.net.F(lk, "stored", kid(s.gk)) for j, lk in s.lk.items()))
        return s.erase() or dict(gk=s.gk)

    def erase(s):
        if s.keeps("dealer erases"):
            s.state, s.lk = [], {}


class User(Party):
    """Knows committees with the path to their lines. It keeps each key with its origin."""

    def __init__(s, w):
        super().__init__(w, "user")
        s.coms, s.keys, s.moved = {}, {}, set()

    def know(s, d, lines): s.coms[com(d)] = (d["T"], [x["op" if s.keeps("path secret") else "host"] for x in lines])
    def told_of_move(s, c): s.moved.add(c)

    @step("com", "reports")
    def take(s, com, reports):
        T, vks = s.coms[com]
        s.need(in_time=com not in s.moved)
        body = lambda r: {k: v for k, v in r.items() if k != "sig"}
        ok = [r for r in reports if any(s.net.valid(vk, r["sig"], "report", body(r)) and (r["j"] == j or r["com"] != com) for j, vk in enumerate(vks, 1)) or not s.keeps("path of reports")]
        ok = [r for r in ok if (r["com"] == com or not s.keeps("known committee")) and (r["how"] == "generated" or not s.keeps("word generated"))]
        gk = ok[-1]["gk"] if ok else None
        ok = [r for r in ok if r["gk"] == gk or not s.keeps("one key")]
        n = len({r["j"] for r in ok}) if s.keeps("distinct reports") else len(ok)
        s.need(T_reports=n >= T)
        base(gk)
        s.need(origin_stays=s.keys.get(key_of(gk)) != "dealt")
        s.keys[key_of(gk)] = "generated"
        return gk

    @step("gk", "d")
    def dealt(s, gk, d):
        s.keys[key_of(gk)] = "dealt"

    @step("file")
    def read(s, file):
        """The committee of which each honest party has stored, or a refusal."""
        key = key_of(file["report"]["gk"])
        s.need(no_key_from_a_file=key in s.keys, valid_at_a_reader=lambda: s.net.holds(key, file), origin_at_a_reader=s.keys.get(key) != "dealt", committee_at_a_reader=file["report"]["com"] in s.coms)
        s.keys.setdefault(key, "generated")
        return dict(com=file["report"]["com"], kid=kid(file["report"]["gk"]))

    @step("pk", "msg", "sig")
    def verify(s, pk, msg, sig): return any(k[0] == pk for k in s.keys) and s.net.valid(pk, sig, b"\x00" + msg)
