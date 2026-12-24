"""Machines for nunatak_refresh_inputs.py: places take messages and make the tests of the tables in proofs/nunatak-refresh.md."""
import copy
import functools

from _inputs_kit import *

C = 2      # values of the key
others = lambda i: [j for j in range(3) if j != i]
seal = lambda salt, piece: tuple(flow(64, "seal", salt, piece)[k:k + 32] for k in (0, 32))
DATA = ("tr", "src", "srcorder", "v", "machines", "deadline", "cap", "order")


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.box, n.tags, n.sigs = [], {}, []
        n.clean, n.shown, n.targets, n.names = set(), set(), [], {}      # for the judge of the budget
        n.members, n.led, n.gone = {}, set(), set()      # for the judge of availability

    def within(n):
        """Budget (B), counted on descriptions. In each committee the exposed places and the open places of targets of moves from it have one number at most."""
        unlisted = {(c, i, True) for c, d in n.targets for i, vk in enumerate(d["keys"]) if vk not in n.clean}
        source, count = {c: n.names.get(d["src"]) for c, d in n.targets}, {}
        for c, i, early in n.shown | unlisted:
            for x in (c, source.get(c)) if early else (c,):
                count.setdefault(x, set()).add(i)
        return all(len(v) <= 1 for c, v in count.items() if c)

    def available(n):
        """Premise (A). Each first committee, and each target with a trigger at a clean machine, has one faulty place at most: open, controlled, replaced or lost.
        Machines are lost at the end of a play, so a loss counts where the trigger is then the greatest. An erasure by a step of a clean machine is no fault."""
        bad = {(c, i) for c, i, early in n.shown if early} | {(c, i) for c, d in n.targets for i, vk in enumerate(d["keys"]) if vk not in n.clean}
        bad |= {(n.names.get(d["src"]), d["v"]) for c, d in n.targets}
        lists = [(c, tr, 0, m) for (c, tr), m in n.members.items()] + [(c, *c, {i: (x, False) for i, x in enumerate(d["machines"])}) for c, d in n.targets if c in n.led]
        top = lambda tr: max(o for _, t, o, _ in lists if t == tr)
        return all(sum(corrupt or (c, i) in bad or o == top(tr) and x in n.gone for i, (x, corrupt) in m.items()) <= 1 for c, tr, o, m in lists)

    def keyed(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return flow(32, kind, sk)

    def pad(n, key, cells, off=False):
        """One pad for each cell. A byte cell and its pad give each other away."""
        out, pads = [], []
        for p, x in enumerate(cells):
            pc = n.F(key, "cell", p)
            pads.append(pc)
            if isinstance(x, Lin):
                out.append(x + n.stream(pc, 1, "v")[0] * (-1 if off else 1))
            else:
                out.append(xor(x, pc))
                ct, pl = (x, out[-1]) if off else (out[-1], x)
                n.rule((pc, ct), pl), n.rule((pl, ct), pc)
        return tuple(out), pads


def act(*fields):
    """A step. All that a corrupt machine holds shows after it, and all that leaves a machine goes through the box of the network."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            k = len(s.net.box)
            try:
                f(s, **m)
            finally:
                s.corrupt and s.bare()
            return s.net.box[k:]
        return step(*fields)(run)
    return mark


class Host(Party):
    def __init__(s, net, name, corrupt=False, ident=None):
        super().__init__(net, name, corrupt)
        s.id = ident or net.rng.bytes(32)
        net.tell(s.id)
        s.disk, s.mem, s.cut, s.lie, s.lives = dict(places={}, trig=[], left=[]), dict(left=[]), None, {}, set()

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def bare(s): s.net.show([s.disk, s.mem])
    def out(s, **m): s.net.box.append(s.net.show(wire(m)))
    def where(s, rule): return s.disk if s.keeps(rule) else s.mem
    def ram(s, at): return s.mem.setdefault(at, dict(run=None, batches={}, words=[], approvals=[]))

    def read(s):
        """A read shows disk and memory, and gives the adversary a copy to run."""
        s.bare()
        s.net.shown |= s.lives | {(s.committee(p), p["num"], not p.get("share")) for p in s.disk["places"].values()}
        x = Host(s.net, s.name, True, s.id)
        x.disk, x.mem = copy.deepcopy(s.disk), copy.deepcopy(s.mem)
        return x

    def place(s, at):
        if at not in s.disk["places"]:
            raise Refused("no such place")
        return s.disk["places"][at]

    def committee(s, p): return p["at"] if p["srcorder"] == -1 else ((p.get("desc") or p)["tr"], p["order"])
    def named(s, sid): return next((p for p in s.disk["places"].values() if p.get("share") and p["sid"] == sid), None)
    def stored(s, p, erasing=True):
        """The share marks the store. With the first rule dropped, trigger and erasure both read the acknowledgement, and with the second only erasure does."""
        return bool(p.get("share") if s.keeps("stored is share") and (not erasing or s.keeps("one meaning")) else p.get("ack"))

    def keyof(s, p): return H("tr", p["share"]["pk"]) if p.get("share") and s.keeps("key from pk") else p["tr"]
    def note(s, tr, order): s.where("orders on disk").setdefault("noted", {})[tr] = order

    def point(s, name):
        if s.cut == name:
            s.cut = None
            s.restart()
            raise Refused("power cut")

    def restart(s):
        s.mem = dict(left=[])
        if s.keeps("repeat at start"):
            s.settle()
        for at, p in list(s.disk["places"].items()):
            if not p["sk"] and not p.get("share") and s.keeps("empty goes"):
                s.erase(at)

    def erase(s, at):
        p, m = s.disk["places"].pop(at), s.mem.pop(at, None)
        for shared in [x for k, x in s.mem.items() if k == s.keyof(p)]:      # with one memory for all places of a key, the batches of this place still go
            [shared.pop(name) for name, b in list(shared.items()) if b["at"] == at]
        for rule, x, left in (("erase shares", p.get("share"), s.disk), ("erase batches", m and m["batches"], s.mem), ("erase approvals", m and m["approvals"], s.mem)):
            if not s.keeps(rule) and x:
                left["left"].append(x)
                s.lives.add((s.committee(p), p["num"], False))      # a place lives on while a part of it is left

    def settle(s):
        for tr, order, _ in s.disk["trig"]:
            for at, p in list(s.disk["places"].items()):
                if s.keyof(p) == tr and not s.corrupt and (p["order"] < order or not s.stored(p) and p["srcorder"] < order and s.keeps("erase waiting")):
                    s.erase(at)

    @act("sid", "share")
    def first(s, sid, share):
        """The end of an ideal key generation."""
        tr = H("tr", share["pk"])
        s.need(none_noted=tr not in s.where("orders on disk").get("noted", {}))
        s.disk["places"][sid] = dict(at=sid, tr=tr, order=0, srcorder=-1, num=share["num"], share=share, sid=sid, ack=True, deadline=None, sk=None)
        s.note(tr, 0)
        s.net.names[sid] = sid
        s.net.members.setdefault((sid, tr), {})[share["num"]] = (s.name, s.corrupt)
        s.corrupt and s.net.shown.add((sid, share["num"], False))

    @act(*DATA)
    def birth(s, **d):
        tr, num, old = d["tr"], d["machines"].index(s.name), None
        s.need(list_shape=d["machines"].count(s.name) == 1 and d["v"] in (None, 0, 1, 2), order_above=d["order"] > s.where("orders on disk").get("noted", {}).get(tr, -1), source_below_trigger=all(t != tr or d["srcorder"] >= o for t, o, _ in s.disk["trig"]))
        if num != d["v"]:
            old = s.named(d["src"])
            if not old:
                raise Refused("no such share")
            s.need(own_tr=tr == H("tr", old["share"]["pk"]), source_order=d["srcorder"] == old["order"], own_number=num == old["num"])
        s.note(tr, d["order"])
        for at, p in list(s.disk["places"].items()):
            if s.keyof(p) == tr and not s.stored(p) and s.keeps("drop waiting"):
                s.erase(at)
        sk = s.fresh() if s.keeps("fresh key") or s.corrupt and "copy" not in s.lie else s.net.F(s.id, "link", tr, d["order"])
        vk = s.net.keyed("sig", sk)
        s.corrupt or s.net.clean.add(vk)
        s.disk["places"][vk] = dict(d, at=vk, num=num, sk=sk, vk=vk, old=old and old["at"], desc=None)
        if old and d["v"] is not None:
            bars = s.where("bar on disk").setdefault("bars", {})
            bars[old["at"]] = (bars.get(old["at"], ()) if s.keeps("marks add") else ()) + (d["v"],)
        s.point("birth")
        s.out(kind="key", vk=vk)

    @act("at", "desc")
    def take(s, at, desc):
        p = s.place(at)
        s.need(one_description=p["desc"] is None, own_key=desc["keys"][p["num"]] == p["vk"], birth_data=all(desc[k] == p[k] for k in DATA), distinct_keys=len(set(desc["keys"])) == 3)
        p.update(desc=desc, dh=H("description", desc), order=desc["order"])
        s.corrupt or s.net.targets.append((s.committee(p), desc))

    def signed(s, p, kind, run, frm, body):
        return (kind, p["dh"] if s.forms("signed description") else 0, run if s.forms("signed run") else 0, frm if s.forms("signed number") else 0, body)

    def wipe(s, at, rule):
        m = s.ram(at)
        if m["run"] and not s.keeps(rule):
            s.mem["left"].append(m["run"])
        m["run"] = None

    @act("at", "run")
    def start(s, at, run):
        p = s.place(at)
        if not p["desc"] or not p["sk"]:
            raise Refused("no link key")
        last = s.where("run on disk").setdefault("last", {})
        s.need(cap=run <= p["cap"], rising=run > last.get(at, 0))
        last[at] = run
        s.wipe(at, "one run")
        i, n, fresh = p["num"], s.net, s.fresh()
        seed = n.F(fresh, "own", s.id) if s.forms("fresh seed") else n.F(s.id, "own", at, run)
        dk = {j: n.F(seed, "kem", j) for j in others(i) if j > i}
        r = s.ram(at)["run"] = dict(no=run, fresh=fresh, seed=seed, kem=dict(dk=dk, coins={}, ss={}), got={k: {} for k in range(4)}, sent=set(), pads=[], macs=[], bodies=[], public={})
        s.speak(p, r, 0, (H("string", seed), tuple(n.keyed("kem", dk[j]) for j in sorted(dk))))

    def speak(s, p, r, kind, body):
        r["sent"].add(kind)
        r["got"][kind][p["num"]] = body
        for to in others(p["num"]):
            b = s.lie.get("round%d" % kind, {}).get(to, body)
            s.out(kind=kind, dh=p["dh"], frm=p["num"], to=to, body=b, auth=s.net.sign(p["sk"], *s.signed(p, kind, r["no"], p["num"], b)))

    @act("at")
    def stop(s, at): s.wipe(at, "stop erases")

    @act("at")
    def drop(s, at):
        s.need(stored_stays=not s.stored(s.place(at)))
        s.erase(at)

    @act("now")
    def tick(s, now):
        for at, p in list(s.disk["places"].items()):
            if p["deadline"] is not None and p["deadline"] <= now and s.keeps("deadline") and not (s.stored(p) and s.keeps("stored stays")):
                s.erase(at)

    @act("at", "kind", "dh", "frm", "to", "body", "auth", "vk?")
    def hear(s, at, kind, dh, frm, to, body, auth, vk=None):
        p, r = s.place(at), s.ram(at)["run"]
        if not r or frm not in others(p["num"]) or kind not in range(4) or kind and kind not in r["sent"] and (kind, p["num"]) != (1, 0) or kind == 1 and len(r["got"][0]) < 3:
            raise Refused("out of turn")
        i, v = p["num"], p["v"]
        a = v is not None and min(others(v))
        want = {0: (1, 2 - frm), 1: frm or None, 2: "b" + ("L" * C + "bbb" + "bb" * (frm == a) if i == v else ""), 3: "bb"}[kind]
        shape = (1, len(body[1])) if kind == 0 else len(body) if kind == 1 else "".join("L" if isinstance(x, Lin) else "b" for x in body)
        if shape != want:
            raise Refused("length")
        s.need(once=frm not in r["got"][kind])
        if kind < 2:
            key = vk if vk and not s.keeps("peer keys") else p["desc"]["keys"][frm]
            s.need(**{"sign_%d" % kind: s.net.valid(key, auth, *s.signed(p, kind, r["no"], frm, body))})
            r["got"][kind][frm] = body
        try:
            if kind >= 2:
                pk, mk = s.keys(r, 3 - i - frm, kind, frm)
                body = s.net.pad(pk, body, True) if s.forms("pad") else (body, [])
                r["pads"] += body[1]
                r["bodies"].append(body[0])
                s.need(**{"tag_%d" % kind: auth == H(mk, body[0], s.heads(p, r, frm) if kind == 3 else ())})
                r["got"][kind].pop(frm, None)
                r["got"][kind][frm] = body[0]
            s.advance(p, r, kind)
        except Refused as e:
            e.args[0] == "power cut" or s.wipe(at, "stop erases")
            raise

    def keys(s, r, J, kind, frm):
        label = (kind if s.forms("label step") else 0, frm if s.forms("label sender") else 0)
        pk = s.net.F(r["rk"][J], "pad", label)
        mk = s.net.F(r["rk"][J], "mac", label) if s.forms("label kind") else s.net.F(pk, "cell", 0)
        r["pads"].append(pk), r["macs"].append(mk)
        return pk, mk

    def send(s, p, r, kind, to, body):
        pk, mk = s.keys(r, 3 - p["num"] - to, kind, p["num"])
        ct, pads = s.net.pad(pk, body) if s.forms("pad") else (body, [])
        r["pads"] += pads
        r["bodies"].append(body)
        s.out(kind=kind, dh=p["dh"], frm=p["num"], to=to, body=ct, auth=H(mk, body, s.heads(p, r, to) if kind == 3 else ()))

    def shift(s, r, sigma):
        z = s.net.stream(sigma, 2 * C, r["sid"], "shift")
        z0, z1 = z[:C], z[C:] if s.forms("shift places") else z[:C]
        return {0: tuple(z0), 1: tuple(z1), 2: tuple(-z0 - z1)}

    def moved(s, r, J, sigma): return tuple(x + z for x, z in zip(r["copies"]["s"][J], s.shift(r, sigma)[J]))

    def view(s, p, r, j):
        """The seed of the shift as place j sees it. A cheater may send two parts, or know better."""
        parts = dict(r["parts"])
        parts[p["num"]] = s.lie.get("part", {}).get(j, parts[p["num"]])
        return s.lie.get("sigma", {}).get(j) or xor(xor(parts[0], parts[1]), parts[2])

    def heads(s, p, r, j):
        J, sigma = 3 - p["num"] - j, s.view(p, r, j)
        all_ = (("head shift", sigma), ("head public", s.lie.get("public", {}).get(j, r["public"])), ("head piece", s.moved(r, J, sigma)), ("head pair key", r["K"][J]))
        return tuple(x for rule, x in all_ if s.forms(rule))

    def advance(s, p, r, kind):
        i, v, n, got, kem = p["num"], p["v"], s.net, r["got"], r["kem"]
        if len(got[0]) == 3 and i and 1 not in r["sent"]:
            cts = []
            for j in range(i):
                ek, own = got[0][j][1][i - j - 1], n.F(r["seed"], "coins", j)
                kem["coins"][j] = H(own, ek)
                n.rule((own,), kem["coins"][j])
                ct, kem["ss"][3 - i - j] = n.encaps(ek, kem["coins"][j])
                cts.append(ct)
            s.speak(p, r, 1, tuple(cts))
        if len(got[0]) == 3 and {1, 2} <= got[1].keys() and 2 not in r["sent"]:
            for j in kem["dk"]:
                kem["ss"][3 - i - j] = n.decaps(kem["dk"][j], got[1][j][i])
            sid = r["sid"] = H("move", (p["dh"], r["no"]) if s.forms("name run") else 0, (got[0], got[1]) if s.forms("name messages") else 0)
            three = lambda label: {J: n.F(x, sid, label if s.forms("three labels") else 0) for J, x in kem["ss"].items()}
            r["rk"], r["kappa"], r["salt"], r["K"] = three("run key"), three("kappa"), three("salt"), {}
            if i != v:
                old = s.place(p["old"])["share"]
                held = dict(zip(others(i), others(i) if s.keeps("by number") else sorted(old["s"])))      # by number, or else by position in the record
                if not set(held.values()) <= old["s"].keys():
                    raise Refused("by number")
                r["copies"] = {k: {J: old[k][x] for J, x in held.items()} for k in ("s", "K", "salt")} | dict(hash=old["hash"])
                r["public"] = dict(pk=old["pk"], t0=old["t0"])
            for J in others(i):
                k = r["K"][J] = r["kappa"][J]
                if v not in (i, 3 - i - J):
                    carry = n.F(r["copies"]["K"][J], sid, "carry")
                    r["K"][J] = r["copies"]["K"][J] if not s.forms("new pair keys") else xor(k, carry) if s.forms("carry") else k
                    n.rule((k, carry), xor(k, carry)), n.rule((k, xor(k, carry)), carry)
            nxt = (i + 1) % 3
            part = n.F(r["seed"], "part") if s.forms("part label") else n.F(r["seed"], "kem" if nxt > i else "coins", nxt)
            r["parts"] = {i: part}
            r["sent"].add(2)
            for to in others(i):
                body = (s.lie.get("part", {}).get(to, part),)
                if to == v:
                    b, pub = 3 - i - v, s.lie.get("public", {}).get(to, r["public"])
                    body += r["copies"]["s"][b] + (r["copies"]["salt"][b],) + r["copies"]["hash"] + ((pub["pk"], pub["t0"]) if i < b else ())
                s.send(p, r, 2, to, body)
        if kind == 2 and len(got[2]) == 2:
            r["parts"].update({j: b[0] for j, b in got[2].items()})
            if i == v:
                a, b = others(v)
                r["copies"] = dict(s={3 - v - j: got[2][j][1:1 + C] for j in (a, b)}, salt={3 - v - j: got[2][j][1 + C] for j in (a, b)})
                r["public"] = dict(zip(("pk", "t0"), got[2][a][4 + C:]))
                s.need(pk_tr=H("tr", r["public"]["pk"]) == p["tr"], piece_hash=all(seal(r["copies"]["salt"][j], r["copies"]["s"][j]) == got[2][j][2 + C:4 + C] for j in (a, b)))
            sigma = xor(xor(r["parts"][0], r["parts"][1]), r["parts"][2])
            n.rule(tuple(r["parts"].values()), sigma)
            r["shift"] = [sigma, s.shift(r, sigma)]
            if 3 not in r["sent"]:
                r["sent"].add(3)
                for to in others(i):
                    J = s.lie.get("hash", {}).get(to, to)
                    s.send(p, r, 3, to, J if isinstance(J, tuple) else seal(r["salt"][J], s.moved(r, J, s.view(p, r, to if J != to else 3 - i - to))))
        if len(got[3]) == 2:
            x, y = got[3].values()
            s.need(equal_hashes=x == y)
            s.store(p, r, y)

    def store(s, p, r, h):
        twin = s.named(r["sid"])
        s.need(never_replaced=not twin or twin is p)
        if twin and twin is not p:
            s.erase(twin["at"])
        if not p["sk"]:
            raise Refused("no link key")
        ack = s.net.sign(p["sk"], *s.acked(p, r["sid"], p["num"]))
        tell = lambda: s.out(kind="ack", dh=p["dh"], frm=p["num"], sid=r["sid"], sig=ack)
        early = not s.keeps("share first")
        early and tell()
        s.point("signed")
        if s.keeps("key goes") and s.keeps("key first"):
            p["sk"] = None
        s.point("key")
        p.update(sid=r["sid"], share=dict(r["public"], num=p["num"], hash=h, K=r["K"], salt=r["salt"], s={J: s.moved(r, J, r["shift"][0]) for J in others(p["num"])}))
        s.net.names[r["sid"]] = s.committee(p)
        s.point("share")
        p["ack"] = ack
        s.point("ack")
        if s.keeps("key goes"):
            p["sk"] = None
        for rule, k in dict(fresh="fresh", seed="seed", kem="kem", run_keys="rk", kappa="kappa", pads="pads", mac_keys="macs", bodies="bodies", parts="parts", shift="shift", copies="copies").items():
            if not s.keeps("erase " + rule.replace("_", " ")):
                s.mem["left"].append(r[k])
        s.ram(p["at"])["run"] = None
        early or tell()

    def acked(s, p, sid, frm): return ("stored", (p["dh"], sid) if s.forms("ack name") else 0, frm if s.forms("signed number") else 0)

    @act("at", "acks", "sid?", "order?", "vk?")
    def acks(s, at, acks, sid=None, order=None, vk=None):
        p = s.place(at)
        if not p.get("desc"):
            raise Refused("no description")
        s.need(own_store=s.stored(p, erasing=False))
        sid, keys = p.get("sid", sid), vk if vk and not s.keeps("peer keys") else p["desc"]["keys"]
        s.need(both_acks=sorted(j for j, _ in acks) == others(p["num"]), ack_signature=all(s.net.valid(keys[j], x, *s.acked(p, sid, j)) for j, x in acks))
        s.disk["trig"].append((s.keyof(p), order if order and not s.keeps("order from store") else p["order"], sid))
        s.corrupt or s.net.led.add(s.committee(p))
        s.point("trigger")
        s.settle()

    @act("at")
    def ask(s, at):
        p = s.place(at)
        if p.get("ack"):
            s.out(kind="ack", dh=p["dh"], frm=p["num"], sid=p["sid"], sig=p["ack"])

    # Batches and signing, as forms. Roles are (D, E1, E2). Piece A has the number of E2, B that of E1 and C that of D.
    def share(s, at, roles, role, batch=True):
        p = s.place(at)
        if not p.get("share") or roles[role] != p["num"]:
            raise Refused("base")
        marks = s.where("bar on disk").get("bars", {}).get(at, ())
        s.need(bar=not marks or not batch and set(marks) <= {roles[0]})
        return p["share"]

    def batches(s, at): return s.ram(at)["batches"] if s.keeps("own memory") else s.mem.setdefault(s.keyof(s.place(at)), {})

    @act("at", "roles", "role")
    def begin(s, at, roles, role):
        s.share(at, roles, role)
        s.ram(at)["string"] = H(s.fresh())
        s.out(kind="string", x=s.ram(at)["string"])

    @act("at", "roles", "role", "strings")
    def tags(s, at, roles, role, strings):
        sh, name = s.share(at, roles, role), H("request", roles, strings)
        if strings[role - 1] != s.ram(at).get("string"):
            raise Refused("base")
        s.out(kind="tags", dealer=s.net.F(sh["K"][roles[3 - role]], name, "request"), peer=s.net.F(sh["K"][roles[0]], name, "close", role))

    @act("at", "roles", "strings", "tags")
    def deal(s, at, roles, strings, tags):
        sh, name, n = s.share(at, roles, 0), H("request", roles, strings), s.net
        if tags != tuple(n.F(sh["K"][roles[3 - e]], name, "request") for e in (1, 2)):
            raise Refused("base")
        for e in (1, 2):      # the other signer checks the piece that signer e shares with the dealer
            J = roles[3 - e]
            n.tags[n.F(sh["K"][roles[e]], name, "check")] = (n.stream(sh["K"][J], C, name, "nonce"), sh["s"][J])
        s.out(kind="deal", macs=tuple(n.F(sh["K"][roles[3 - e]], name, "dealer") for e in (1, 2)))

    @act("at", "roles", "role", "strings", "mac", "close")
    def keep(s, at, roles, role, strings, mac, close):
        sh, name, n = s.share(at, roles, role), H("request", roles, strings), s.net
        J = roles[3 - role]
        if strings[role - 1] != s.ram(at).pop("string", None) or (mac, close) != (n.F(sh["K"][J], name, "dealer"), n.F(sh["K"][roles[0]], name, "close", 3 - role)):
            raise Refused("base")
        s.batches(at)[name] = dict(at=at, roles=roles, y={j: tuple(n.stream(sh["K"][j], C, name, "nonce")) for j in (J, roles[0])}, mk=n.F(sh["K"][roles[0]], name, "mk"), check=n.F(sh["K"][J], name, "check"), used=False)

    @act("sid", "msg")
    def consent(s, sid, msg):
        p = s.named(sid)
        for q in [p] if s.keeps("consent names") else [q for q in s.disk["places"].values() if q.get("share") and s.keyof(q) == s.keyof(p)]:
            s.ram(q["at"])["words"].append(msg)
            s.ram(q["at"])["approvals"].append(dict(q["share"]["K"]))

    @act("at", "name", "msg", "role", "psi?", "mac?")
    def sign(s, at, name, msg, role, psi=None, mac=None):
        """The first signer shows its response on piece A. The second tests it and releases."""
        b = s.batches(at).get(name)
        if not b or b["used"] or not s.corrupt and msg not in s.ram(at)["words"]:
            raise Refused("base")
        sh, c, (D, J) = s.share(at, b["roles"], role, False), int.from_bytes(H(name, msg), "big") % (PRIME - 1) + 1, (b["roles"][0], b["roles"][3 - role])
        answer = lambda y, x: tuple(u + w * c for u, w in zip(y, x))
        b["used"] = True
        if role == 2:
            if mac != H(b["mk"], psi, msg) or psi != answer(*s.net.tags[b["check"]]):
                raise Refused("base")
            s.ram(at)["words"].remove(msg), s.ram(at)["approvals"].pop()
            z = tuple(x + y + w for x, y, w in zip(psi, answer(b["y"][J], sh["s"][J]), answer(b["y"][D], sh["s"][D])))
            s.net.sigs.append((msg, c, [x - u - w - y for x, u, w, y in zip(z, b["y"][J], b["y"][D], s.net.tags[b["check"]][0])]))
            s.out(kind="release", psi=answer(b["y"][J], sh["s"][J]), z=z)
            b["y"] = {}
        else:
            if not s.corrupt:
                s.ram(at)["words"].remove(msg)
            s.out(kind="open", psi=answer(b["y"][J], sh["s"][J]), mac=H(b["mk"], answer(b["y"][J], sh["s"][J]), msg))
