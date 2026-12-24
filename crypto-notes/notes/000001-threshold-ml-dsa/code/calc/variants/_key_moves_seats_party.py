"""The steps of Tables B and C for key_moves_inputs.py: repair, Joins, pools and questions under named devices, and the form with epochs."""
from _key_moves_world import *


def approved(files, **want): return [a for f in files for a in f["seats"] if all((H("seat", a) if k == "rp" else a[k]) == v for k, v in want.items())]
def question(q): return H("question", q)
def dealer(row, G): return G[1] if G[0] == "pair" else G[sets(row).index(G) % len(G)]
def groups(row, S): return [G for G in sets(row) if set(G) <= set(S)] + [("pair",) + G for G in combinations(S, 2)]
def inside(G): return G[1:] if G[0] == "pair" else G
def cut32(b): return [b[k:k + 32] for k in range(0, len(b), 32)]


@step("kid0", "rp", "sig")
def post(s, kid0, rp, sig):
    """Anyone may post a Join. It is tested and kept for good."""
    f = s.file(kid0)
    s.need(post_tested=any(s.net.valid(a["keys"][0], sig, "join", rp, a["kid"]) for a in approved([f], rp=rp)))
    f["joins"].setdefault(rp, sig)
    return True


@step("kid0", "kid", "devices")
def turn(s, kid0, kid, devices):
    f = s.file(kid0)
    joined = lambda j, o: any(H("seat", a) in f["joins"] for a in approved([f], kid=kid, seat=j, order=o))
    s.need(turn_join=all(o == 0 or joined(j, o) for j, o in devices.items()))
    f["records"].append(dict(epoch=len(f["records"]) + 1, devices=devices))
    return True


Channel.post, Channel.turn = post, turn


class Seats:
    # Table B: helpers
    def asked(s, kid, rp):
        s.sync(kid)
        s.need(help_live=s.live(kid))
        st, found = s.store(kid), approved(s.files(kid), rp=rp)
        if not found:
            raise Refused("own file" if approved(s.net.channels[s.d["channel"]].files.values(), rp=rp) else "no approval")
        a = found[0]
        s.need(help_kid=a["kid"] == kid, help_order=a["order"] > s.top(kid, a["seat"]))
        return st, a

    def top(s, kid, j):
        """The order of the device that counts at seat j."""
        if s.d["row"][3] == "epochs":
            return s.record(kid)["devices"][j]
        return s.disk["joins"].get(kid, {}).get(j, (dict(order=0), None))[0]["order"]

    @step("kid", "rp", "ls")
    def help(s, kid, rp, ls):
        st, a = s.asked(kid, rp)
        if not ls or not rising(ls) or any(G not in st["seeds"] for G in ls):
            raise Refused("no seed")
        s.need(holds_p=all(a["seat"] in G for G in ls))
        ct, ss = s.net.encaps(a["keys"][1], s.fresh())
        pad = s.net.F(ss, "seat pad", rp, s.i, ls, ct, size=32 * len(ls))
        [s.net.rule((pad,), st["seeds"][G]) for G in ls]
        box = xor(b"".join(st["seeds"][G] for G in ls), pad)
        return s.net.show(dict(j=s.i, ls=ls, ct=ct, box=box, sig=s.sign("id", "box", rp, s.i, ls, ct, H("box", box))))

    @step("kid", "rp", "pair")
    def nodes(s, kid, rp, pair):
        st, a = s.asked(kid, rp)
        if s.i not in pair or pair not in st["rec"]["roots"]:
            raise Refused("no pair")
        s.need(pair_holds_p=a["seat"] in pair)
        l = sum(pair) - s.i
        if not s.keeps("digests only") and not s.corrupt:
            s.net.show([s.chi(kid, G) for G in st["seeds"] if l in G])
        return s.net.show(s.net.leaves(s.d["row"], st["rec"], st["seeds"], s.i, l))

    # Table B: the newcomer
    @step("rp")
    def accept(s, rp):
        t = s.has("target") or dict(channel=s.d["channel"], kid0=s.root(None), kid=None, seat=None)
        ch = s.net.channels[t["channel"]]
        found = approved([ch.file(t["kid0"])] if s.keeps("own file") else ch.files.values(), rp=rp)
        if not found:
            raise Refused("no approval")
        a = found[0]
        s.need(approval_keys=a["keys"][:3] == s.keys()[:3], approval_link=a["keys"][3] in (s.pub[3], None))
        s.need(one_place=s.disk.get("ap", a) == a and ("ap" in s.disk or "desc" not in s.disk), draw=(a["kid"], a["seat"]) == (t["kid"], t["seat"]))
        s.disk.update(ap=a, seat=a["seat"], target=t if t["kid"] else dict(t, kid=a["kid"], seat=a["seat"]))
        if s.overtaken():
            s.erase()
            raise Refused("erased")
        return True

    @step("rec", "desc", "cert", "joins")
    def begin(s, rec, desc, cert, joins):
        a, t = s.has("ap"), s.has("target")
        s.docs(a["kid"], rec, desc, "new ")
        s.need(file_of_draw=(desc["channel"], home(desc, a["kid"])) == (t["channel"], t["kid0"]), new_certificate=s.certified(a["kid"], desc, cert))
        s.mem["new"] = dict(rec=rec, desc=desc, cert=cert, seeds={}, leaves={})
        s.sync(a["kid"])
        for j, (order, sig) in joins.items():
            s.keep(kid=a["kid"], seat=j, order=order, sig=sig)
        return True

    def new(s, step=True):
        if "new" not in s.mem:
            raise Refused("order")
        s.sync(s.disk["ap"]["kid"])
        s.need(new_live=lambda: not step or s.live(s.disk["ap"]["kid"]))
        return s.mem["new"], s.disk["ap"], H("seat", s.disk["ap"])

    @step("j", "ls", "ct", "box", "sig")
    def unbox(s, j, ls, ct, box, sig):
        m, a, rp = s.new()
        if len(box) != 32 * len(ls) or any(G not in sets(s.d["row"]) for G in ls):
            raise Refused("length")
        s.need(box_sets=all(j in G and s.i in G for G in ls))
        if s.keeps("box signed"):
            key = s.device(s.files(a["kid"]), a["kid"], s.d, j, s.top(a["kid"], j), s.held(a["kid"]))[0]
            s.need(box_signed=s.net.valid(key, sig, "box", rp, j, ls, ct, H("box", box)))
        got = cut32(xor(box, s.net.F(s.net.decaps(s.has("kem"), ct), "seat pad", rp, j, ls, ct, size=len(box))))
        for G, v in zip(ls, got):
            fits = H("anchor", m["rec"]["sid"], G, s.net.check(m["rec"]["sid"], G, {G: v})) == m["leaves"].get(G)
            if s.i in G and (G not in m["seeds"] or fits or not s.keeps("replace by leaf")):
                m["seeds"][G] = v
        return True

    def off(s):
        """The pairs whose roots differ, and the sets to ask for again."""
        m = s.new(False)[0]
        sid = m["rec"]["sid"]
        pairs = [k for k, v in s.net.roots(s.d["row"], m["rec"], m["seeds"], s.i).items() if m["rec"]["roots"][k] != v]
        own = lambda G: H("anchor", sid, G, s.net.check(sid, G, m["seeds"]))
        return pairs, [G for G in sets(s.d["row"]) if s.i in G and (G not in m["seeds"] or m["leaves"].get(G, own(G)) != own(G))]

    @step("pair", "leaves")
    def walk(s, pair, leaves):
        m, a, rp = s.new()
        places = [G for G in sets(s.d["row"]) if set(pair) <= set(G)]
        if s.i not in pair or len(leaves) != len(places) + 2:
            raise Refused("length")
        s.need(node_hash=H("node", m["rec"]["sid"], pair, leaves) == m["rec"]["roots"][pair])
        m["leaves"].update(zip(places, leaves))
        return True

    @step()
    def join(s):
        a = s.disk.get("ap", {})
        if a.get("kid") in s.disk["stores"] and s.disk["joins"].get(a["kid"], {}).get(s.i, (None,))[0] == a and s.keeps("join again"):
            s.sync(a["kid"]), s.need(new_live=s.live(a["kid"]))
            return s.sign("id", "join", H("seat", s.disk["ap"]), s.load(s.disk["ap"]["kid"]) and s.disk["ap"]["kid"])
        m, a, rp = s.new()
        kid = a["kid"]
        s.need(roots_fit=lambda: not s.off()[0], none_above=s.top(kid, s.i) < a["order"])
        sig, st = s.sign("id", "join", rp, kid), dict(rec=m["rec"], seeds=m["seeds"], cert=m["cert"])
        if not s.keeps("store before Join") and s.crash == "join":
            s.crash, s.mem = None, {}
            return sig
        s.cut("join")
        for t in (t for f in s.files(kid) for t in f["triggers"] if t["child"] == kid):
            s.disk["trigger"], st["difs"] = t, [t["dif"]]
        s.disk["stores"][kid], s.disk["desc"] = st, m["desc"]
        s.disk["joins"].setdefault(kid, {})[s.i] = (a, sig)
        s.cut("stored")
        s.spend()
        s.mem.pop("new")
        return sig

    @step("trig", "rec", "desc")
    def lapse(s, trig, rec, desc):
        """Step 7 at a newcomer with no Join. It reads the file of its draw, and its generation in the description of its kid."""
        from _key_moves_move import accept
        kid = s.has("ap")["kid"]
        if kid in s.disk["stores"]:
            raise Refused("joined")
        files = s.files(kid)
        t = accept(s, files, trig)
        s.need(shown=any(t["digest"] == u["digest"] for f in files for u in f["triggers"]))
        s.docs(kid, rec, desc, "lapse_")
        gen = desc["gen"] if s.keeps("generation from description") else max((m["number"] for f in files for m in f["moves"] if m["child"] == kid != s.root(kid)), default=0)
        s.need(order_above=t["number"] > gen)
        if s.keeps("newcomer erases"):
            s.disk["trigger"] = t
            s.cut("trigger stored")
            s.erase()
        return True

    @step("kid", "seat", "order", "sig")
    def keep(s, kid, seat, order, sig):
        bare = "desc" not in s.disk and "new" not in s.mem and "ap" in s.disk and s.keeps("bare newcomer keeps")      # a newcomer with no description
        d = dict(row=(0, 0, 0, None), keys={}) if bare else s.d
        if d["row"][3] == "epochs":
            raise Refused("no step")
        s.need(own_kid=kid in s.disk["stores"] or kid == s.disk.get("ap", {}).get("kid"), keep_live=lambda: bare or s.live(kid))
        files = s.files(kid)
        keys = s.device(files, kid, d, seat, order, {H("seat", a): sig for a in approved(files, order=order)})
        s.need(keep_highest=order > s.disk["joins"].get(kid, {}).get(seat, (dict(order=0), None))[0]["order"])
        s.disk["joins"].setdefault(kid, {})[seat] = (next(a for a in approved(files, kid=kid, seat=seat, order=order) + approved(files, order=order) if a["keys"] == keys), sig)
        s.cut("kept")
        if seat == s.i and not s.corrupt and (order > s.order if s.keeps("erase above") else order != s.order):
            s.erase()
        return True

    # Tables B and C: pools and questions
    def record(s, kid): return ([r for f in s.files(kid) for r in f["records"]] or [dict(epoch=0, devices=dict.fromkeys(s.d["keys"], 0))])[-1]

    def sync(s, kid):
        """In the form with epochs each step first reads the record, and a new epoch ends the turn."""
        if s.d["row"][3] != "epochs" or s.corrupt:
            return
        r = s.record(kid)
        if r["epoch"] > s.disk.get("epoch", 0):
            o = r["devices"][s.i]
            if s.keeps("leave at turn") and (o > s.order if s.keeps("higher only") or not s.disk["stores"] else o != s.order):
                s.erase()
                raise Refused("erased")
            if s.keeps("erase at turn"):
                s.mem = {k: v for k, v in s.mem.items() if k == "new"}
                s.disk.pop("ek", None), s.disk.pop("lists", None)
            s.disk["epoch"] = r["epoch"]

    def turned(s):
        """The same at a start."""
        try:
            [s.sync(kid) for kid in list(s.disk["stores"])]
        except Refused:
            pass

    def listed(s, kid, digest, S):
        """The check seeds that a pool or a tie reads, with the name and roots of their trees."""
        st = s.load(kid)
        if s.d["row"][3] != "epochs" or digest is None and not s.keeps("renewed only"):
            return dict(rn=None, chi={G: s.chi(kid, inside(G)) for G in groups(s.d["row"], S) if s.i in G}, roots=st["rec"]["roots"])
        L = s.disk.get("lists", {}).get(digest)
        if not L:
            raise Refused("renewed only" if digest is None else "no list")
        s.need(list_epoch=L["epoch"] == s.record(kid)["epoch"], list_set=L["S"] == tuple(S))
        if any(G not in L["chi"] for G in groups(s.d["row"], S) if s.i in G):
            raise Refused("no seed")
        return L

    def named(s, kid, devs, joins):
        for j, o in devs.items():
            s.device(s.files(kid), kid, s.d, j, o, {**s.held(kid), **joins})
        s.need(own_number=devs[s.i] == s.order)

    @step("kid", "S", "devs", "joins", "digest")
    def pool(s, kid, S, devs, joins, digest):
        s.sync(kid), s.store(kid), s.need(live_first=lambda: s.live(kid))
        if len(set(S)) != 2 * s.d["row"][1] + 1 or s.i not in S or sorted(devs) != sorted(S):
            raise Refused("set")
        s.named(kid, devs, joins)
        s.mem["ask"] = dict(kid=kid, S=S, devs=devs, joins=joins, digest=digest, L=s.listed(kid, digest, S), nonce=s.fresh())
        return s.net.show(s.mem["ask"]["nonce"])

    @step("strings")
    def ready(s, strings):
        s.state("ask")
        m = s.mem.pop("ask", None)
        if not m or strings.get(s.i) != m["nonce"]:
            raise Refused("place")
        pid = H("pid", m["kid"], m["S"], m["devs"] if s.corrupt or s.keeps("pid numbers") else None, strings, m["digest"] if "pid list" not in s.net.drop else None)
        s.keeps("pid list")
        m["sigma"] = {G: s.net.F(v, "sigma", m["kid"], G) for G, v in m["L"]["chi"].items() if set(inside(G)) <= set(m["S"])}
        s.mem[pid] = m
        s.net.pools.append((s, pid, m["sigma"]))
        return pid

    def state(s, name):
        if name in s.mem:
            s.sync(s.mem[name]["kid"])
        if name not in s.mem:
            raise Refused("no state")
        return s.mem[name]

    @step("pid", "G")
    def poolkey(s, pid, G): return s.net.show(s.net.F(s.state(pid)["sigma"][G], "engine", G, pid))

    @step("kid", "label", "digest", "devs", "joins")
    def tie(s, kid, label, digest, devs, joins):
        """R2 and R3 in small: the point of an owner's value over all parties, which holds a blind and a row."""
        s.sync(kid), s.store(kid), s.need(live_first=lambda: s.live(kid)), s.named(kid, devs, joins)
        s.mem[label] = dict(kid=kid, digest=digest, joins=joins, L=s.listed(kid, digest, tuple(s.d["keys"])))
        return True

    def value(s, name, G, p, j):
        m, row = s.mem[name], s.d["row"]
        if G:
            if not {p, j} <= set(inside(G)) <= set(m["S"]) or G not in m["sigma"]:
                raise Refused("ends")
            return s.net.F(m["sigma"][G], "engine", G, name)
        blind = sum(s.net.stream(s.net.F(v, "sigma", m["kid"], U), 1, "cover", name, p)[0] * phi(row, U, j) for U, v in m["L"]["chi"].items() if U[0] != "pair" and {p, j} <= set(U))
        return blind + s.point(m["kid"], p + j - s.i)[0]

    def ask(s, name, G, p, j, a):
        m = s.state(name)
        s.keeps("D lists")
        return dict(kid=m["kid"], name=name, G=G, p=p, j=j, a=a, lists=(m["digest"],) if "D lists" not in s.net.drop else None)

    def claimed(s, q, role):
        s.keeps("claim number")
        return dict(number=s.order, sig=s.sign("claim", "claim", q["kid"], s.i, s.order if "claim number" not in s.net.drop else None, role, question(q)))

    def reveal(s, name, G, other):
        m = s.mem[name]
        s.net.show([v for U, v in m["L"]["chi"].items() if U == G or not G and other in U])
        if not G:
            s.net.show(s.point(m["kid"], other))
            s.net.__dict__.setdefault("opened", []).append((m["kid"], s.i, other))

    @step("name", "j")
    def shown(s, name, j):
        if j not in s.state(name).get("S", s.d["keys"]):
            raise Refused("ends")
        return s.net.show(s.value(name, None, s.i, j))

    @step("name", "G", "p", "a")
    def object(s, name, G, p, a):
        q = s.ask(name, G, p, s.i, a)
        if not s.corrupt and s.value(name, G, p, s.i) == a:
            raise Refused("equal")
        s.mem[name, G, p] = q
        return s.net.show(s.claimed(q, "complaint"))

    @step("name", "G", "j", "number", "sig", "joins")
    def own(s, name, G, j, number, sig, joins):
        s.state(name)
        q = s.ask(name, G, s.i, j, s.value(name, G, s.i, j))
        if not holds(s, s.files(q["kid"]), s.d, q, j, "complaint", number, sig, {**s.held(q["kid"]), **joins}):
            raise Refused("gate")
        s.reveal(name, G, j)
        return s.net.show(s.claimed(q, "owner"))

    @step("name", "G", "p", "number", "sig", "joins")
    def gate(s, name, G, p, number, sig, joins):
        s.state(name)
        q = s.mem.pop((name, G, p), None)
        if not q or not holds(s, s.files(q["kid"]), s.d, q, p, "owner", number, sig, {**s.held(q["kid"]), **joins}):
            raise Refused("gate")
        s.reveal(name, G, p)
        return True

    # Table C: the renewal
    @step("kid")
    def draw(s, kid):
        s.sync(kid), s.store(kid), s.need(live_first=lambda: s.live(kid))
        r = s.record(kid)
        s.need(named_only=r["devices"][s.i] == s.order)
        if s.disk.get("ek", (None,))[0] != r["epoch"]:
            s.disk["ek"] = (r["epoch"], *s.net.pair("kem"))
            if s.corrupt:
                s.net.tell(s.disk["ek"][1])
        return s.net.show((s.disk["ek"][2], s.sign("id", *keyed(s, kid, s.i, r["epoch"], s.disk["ek"][2]))))

    @step("kid", "S")
    def renew(s, kid, S):
        s.sync(kid), s.store(kid), s.need(live_first=lambda: s.live(kid)), s.has("ek")
        if s.i not in S or not rising(S) or not set(S) <= set(s.d["keys"]):
            raise Refused("set")
        s.need(renew_set=len(S) in (2 * s.d["row"][1] + 1, s.d["row"][0]))
        s.mem["renew"] = dict(kid=kid, S=S, nonce=s.fresh(), at="deal")
        return s.net.show(s.mem["renew"]["nonce"])

    def stage(s, at):
        """A refusal closes the run."""
        m = s.state("renew")
        if m["at"] != at:
            raise Refused("order")
        m["at"] = None
        return m

    @step("keys", "strings", "devs?", "dealers?")
    def deal(s, keys, strings, devs=None, dealers=None):
        m = s.stage("deal")
        kid, S, r, row = m["kid"], m["S"], s.record(m["kid"]), s.d["row"]
        if sorted(keys) != list(S) or sorted(strings) != list(S):
            raise Refused("count")
        devs = {j: r["devices"][j] for j in S} if not devs or s.keeps("by record") else devs
        s.need(own_epoch_key=keys[s.i][0] == s.disk["ek"][2], renew_bytes=strings[s.i] == m["nonce"])
        m["ids"] = {j: s.device(s.files(kid), kid, s.d, j, devs[j], s.held(kid))[0] for j in S}
        s.need(key_signed=all(s.net.valid(m["ids"][j], sig, *keyed(s, kid, j, r["epoch"], k)) for j, (k, sig) in keys.items() if j != s.i))
        m["rn"] = H("renew", kid, r["epoch"], S, devs, {j: k for j, (k, _) in keys.items()}, strings)
        m["by"] = {G: dealer(row, G) for G in groups(row, S) if s.i in G} if not dealers or s.keeps("fixed dealer") else dealers
        m["bytes"] = {G: s.fresh() for G, a in m["by"].items() if a == s.i}
        m["at"], m["epoch"] = "take", r["epoch"]
        return s.net.show({j: boxed(s.net, keys[j][0], s.fresh(), m["rn"], s.i, j, [v for G, v in m["bytes"].items() if j in G]) for j in S if j != s.i})

    @step("boxes", "mine?")
    def unpack(s, boxes, mine=None):
        m = s.stage("take")
        kid, rn, row, st = m["kid"], m["rn"], s.d["row"], s.store(m["kid"])
        if mine and not s.keeps("own copy"):
            m["bytes"].update(mine)
        for a in (a for a in m["S"] if a != s.i):
            want, (ct, box) = [G for G, b in m["by"].items() if b == a], boxes.get(a, (b"", b"-"))
            if len(box) != 32 * len(want):
                raise Refused("length")
            m["bytes"].update(zip(want, cut32(xor(box, s.net.F(s.net.decaps(s.disk["ek"][1], ct), "renew pad", rn, a, s.i, ct, size=len(box))))))
        m["chi"] = {G: s.net.join((s.chi(kid, inside(G)), v), "renewed", rn, G) for G, v in m["bytes"].items()}
        m["own"] = {(s.i, l): H("node", rn, sorted((s.i, l)), anchors(rn, m["chi"], l) + [H("row", rn, s.net.salt(st["rec"], tuple(sorted((s.i, l))), st["seeds"]), s.point(kid, l))] * (len(m["S"]) == row[0])) for l in m["S"] if l != s.i}
        m["at"] = "sign"
        return s.net.show(m["own"])

    @step("roots")
    def vouch(s, roots):
        m = s.stage("sign")
        if sorted(roots) != [(a, b) for a in m["S"] for b in m["S"] if a != b]:
            raise Refused("count")
        s.need(own_roots=all(roots[k] == v for k, v in m["own"].items()), both_ends=all(v == roots[b, a] for (a, b), v in roots.items()))
        m["roots"], m["at"] = roots, "store"
        return s.net.show(s.sign("id", "roots", m["rn"], roots))

    @step("sigs")
    def settle(s, sigs):
        m = s.stage("store")
        s.need(all_sign=all(s.net.valid(m["ids"][j], sigs.get(j), "roots", m["rn"], m["roots"]) for j in m["S"]))
        digest = H("roots", m["rn"], m["roots"])
        s.disk.setdefault("lists", {})[digest] = {k: m[k] for k in ("epoch", "S", "chi", "rn", "roots")}
        del s.mem["renew"]
        return digest


def keyed(s, kid, j, epoch, ek):
    s.keeps("key names epoch")
    return "epoch key", kid, j, epoch if "key names epoch" not in s.net.drop else None, ek


def anchors(rn, chi, l): return [H("anchor", rn, G, v) for G, v in sorted(chi.items(), key=repr) if l in G]


def boxed(net, ek, coins, rn, a, b, values):
    ct, ss = net.encaps(ek, coins)
    pad = net.F(ss, "renew pad", rn, a, b, ct, size=32 * len(values))
    [net.rule((pad,), v) for v in values]
    return ct, xor(b"".join(values), pad)


def holds(s, files, d, q, signer, role, number, sig, joins):
    key = s.device(files, q["kid"], d, signer, number, joins)[2]
    return s.net.valid(key, sig, "claim", q["kid"], signer, number if "claim number" not in s.net.drop else None, role, question(q))


class Judge(Reader):
    """A judge or an honest coordinator of a question on a pool key. It gets channel and file from the operators."""

    def __init__(s, K):
        super().__init__(K.net, "judge")
        s.file = K.file

    @step("rec", "desc", "q", "role", "number", "sig", "joins")
    def referee(s, rec, desc, q, role, number, sig, joins):
        """It names an owner whose claim fails."""
        s.need(judge_docs=H("id", rec) == q["kid"] and H("description", desc) == rec["did"])
        return None if holds(s, [s.file], desc, q, q["p"], role, number, sig, joins) else q["p"]

    @step("rec", "desc", "q", "role", "number", "sig", "joins", "leaf", "path", "rn?", "roots?")
    def certificate(s, rec, desc, q, role, number, sig, joins, leaf, path, rn=None, roots=None):
        s.need(judge_docs=H("id", rec) == q["kid"] and H("description", desc) == rec["did"])
        signer, pair = q["p" if role == "owner" else "j"], tuple(sorted((q["p"], q["j"])))
        if desc["row"][3] == "epochs":
            s.need(judge_lists=lambda: H("roots", rn, roots) == (q["lists"] or (None,))[0])
            fits = H("anchor", rn, q["G"], leaf) in path and H("node", rn, sorted(pair), path) == roots[pair]
        else:
            fits = H("anchor", rec["sid"], inside(q["G"]), leaf) in path and H("node", rec["sid"], pair, path) == rec["roots"][pair]
        if not fits or not holds(s, [s.file], desc, q, signer, role, number, sig, joins):
            raise Refused("certificate")
        formed = flow(32, "F", flow(32, "F", leaf, ("sigma", q["kid"], q["G"])), ("engine", q["G"], q["name"]))
        return signer if (formed == q["a"]) == (role == "complaint") else None
