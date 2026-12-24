"""Machines with their stores, the coordinator's side of a run, the judge and the user, for certificates_keys_inputs.py."""
from _cert_keys_steps import *


class Box(Party):
    """A machine: a signing key, a store on disk, and approvals and runs in memory."""

    def __init__(b, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        b.sk, b.vk = net.pair("sig")
        b.store, b.notes, b.keys, b.oks, b.runs = {}, set(), {}, [], []      # keys holds rho and t of each first file in the notes

    def approval(b, place, task=None):
        mine = [x for x in b.oks if x["me"] == place]
        must(mine)
        return ([x for x in mine if x.get("hash") == task] or mine)[-1]

    def spend(b, ok): b.oks = [x for x in b.oks if x is not ok or not b.keeps("approval once")]
    def line(b, F): return first(b.net, F), H(F["rho"], F["t"])
    def judge(b, rec, cert): return judge(b.net, rec, cert)
    def dead(b, F): return ("file", fid(b.net, F)) in b.notes or b.barred(F)

    def barred(b, F, me=None):
        """A note names the key of F, and an epoch that F does not pass. me is the place of a stored file."""
        reach = lambda e, o: not b.keeps("keep later") if F["epoch"] > e else b.keeps("erase earlier") if F["epoch"] < e else F["old"] == o or b.keeps("erase across lines")
        return any(x[0] == "key" and x[1] == b.line(F) and reach(*x[2:4]) and (me in (None, x[4]) or b.keeps("erase other places")) for x in b.notes)

    def keep(b, rec):
        name = fid(b.net, rec["file"])
        if not b.keeps("replace nothing"):
            b.store = {x: y for x, y in b.store.items() if b.corrupt or not y["file"]["old"] or y["file"]["old"] != rec["file"]["old"]}
        b.store.setdefault(name if rec["me"][0] == "new" or not b.net.has("store role") else ("lead", name), rec)
        if rec["file"]["old"]:
            F = rec["file"]
            ends = lambda x: x.get("first") == F["first"] and x["epoch"] < F["epoch"] and b.keeps("approval ends" if x["old"] == F["old"] else "approval ends across lines" if x["epoch"] == F["epoch"] - 1 else "approval ends earlier")
            b.oks = [x for x in b.oks if x["me"][0] not in ("new", "lead") or not ends(x) or x["me"] != rec["me"] and not b.keeps("approval ends elsewhere")]
        if b.corrupt:
            b.net.show(rec)
        return b.net.sign(b.sk, "file", name) if rec["me"][0] == "new" or not b.keeps("lead signs nothing") else None

    @step("task", "hashes", "nonces", "dg2", "watchers", "file", "sigs", "crash?")
    def erase(b, task, hashes, nonces, dg2, watchers, file, sigs, crash=False):
        t, rid = task, H("id", task, hashes, nonces)
        must(t["old"] in b.store)
        old, name, c = b.store[t["old"]]["file"], fid(b.net, file), file["com"]
        b.need(erase_vouched=len({p for p, m in watchers.items() if p[0] == "old" and p[1] in t["H"] and 1 <= p[1] <= len(old["com"]["keys"]) and signed(b.net, key_of(t, old, p), rid, m, step="loaded", by=p, to=None, dig=dg2)}) > old["com"]["f"],
               erase_names_old=file["old"] == t["old"], erase_same_committee=c == t["com"])
        good, note = signers(b.net, c, name, sigs), {("file", t["old"]), ("key", b.line(old), old["epoch"], old["old"], b.store[t["old"]]["me"])}
        b.need(erase_count=len(set(good) if b.keeps("erase distinct") else good) >= 2 * t["com"]["f"] + t["com"]["k"])
        key = {first(b.net, old): (old["rho"], old["t"])}
        if b.keeps("note first"):
            b.notes |= note
            b.keys |= key
        if crash:
            b.store[t["old"]].pop("row")
            return b.restart()
        b.notes |= note
        b.keys |= key
        b.sweep()
        return True

    def sweep(b):
        gone = set(b.notes)
        for name, rec in list(b.store.items()):
            if ("file", fid(b.net, rec["file"])) in b.notes or b.barred(rec["file"], rec["me"]) and b.keeps("erase siblings"):
                b.left = None if b.keeps("erase column") else rec.get("col")
                gone.add(("file", fid(b.net, rec["file"])))
                del b.store[name]
        for p in [p for p in b.runs if getattr(p, "old", None)]:      # an erased run keeps no old file
            if p.me[0] == "old":
                ends = b.keeps("erase runs") if ("file", p.t["old"]) in b.notes else b.barred(p.old) and b.keeps("erase runs beside")
            else:
                ends = b.barred(child(b.net, p.old, p.t["old"])) and b.keeps("erase waiting")
            if ends:
                p.erase()
        for p in [p for p in b.runs if hasattr(p, "pub") and b.keeps("erase waiting make")]:
            if any(p.gives(t) == x for x, (_, t) in b.keys.items()):
                p.erase()
        b.oks = [x for x in b.oks if ("file", x.get("old") or x.get("file")) not in gone or x["me"][0] == "new"]

    def restart(b):
        [p.erase() for p in b.runs if hasattr(p, "t")]
        b.oks, b.runs = [], []
        b.sweep()

    def read(b):
        """The adversary reads the machine, and runs it from now on."""
        b.corrupt = True
        for p in b.runs:
            p.corrupt = True
            b.net.show({x: y for x, y in p.__dict__.items() if x not in ("net", "box", "lie")})
        b.net.show([b.store, getattr(b, "left", None)])


ORDER = "join hashes nonces keys cts deal rows pairs dealt degree wait pieces opened lock go".split()


class Run(Party):
    """The coordinator's side. edit maps a step to a change of what goes to one place, and skip holds places that get nothing more."""

    def __init__(r, net, task, boxes, old=None, edit=None):
        r.lead = ("lead", task["lead"])
        super().__init__(net, "run", boxes[r.lead].corrupt)
        r.t, r.old, r.edit, r.out, r.skip, r.next, r.cert, r.failed = task, old, edit or {}, {}, set(), 0, None, False
        r.p, r.grp, r.replies = {p: Place(b, p) for p, b in boxes.items()}, groups(task), []
        [x.box.runs.append(x) for x in r.p.values()]

    def sign(r, p, name, body, dig, to=None):
        m = dict(step=name, by=r.lead, to=to, dig=dig, body=body)
        return r.net.show(m | dict(sig=r.net.sign(r.p[r.lead].box.sk, *text(r.net, r.p[p].id, m))))

    def bodies(r, name, part=None, g=None):
        ms = {p: m if g is None else m[g] for p, m in r.out[name].items() if m and (g is None or g in m)}
        return {p: m["body"] if part is None else m["body"][part] for p, m in ms.items()}

    def vals(r):
        V = {g: {x: {p: v[x] for p, v in b.items()} for x in list(b.values())[0]} for g in r.grp if (b := r.bodies("pieces", g=g))}
        return V | (dict(check=r.net.corrections(r.p[r.lead].id, matrix(r.p[r.lead].pub))) if r.t["kind"] == "make" else {})

    def fields(r, name, p):
        before, x = ORDER[ORDER.index(name) - 1], r.p[p]
        if name == "join":
            return dict(task=r.t, old=r.old)
        if name in ("deal", "rows"):
            return dict(reply=r.bodies(before, "hashes"), told={q: v[p] for q, v in r.bodies(before, "told").items() if p in v}, parts={q: m["parts"][p] for q, m in r.out[before].items() if p in m["parts"]})
        if name in ("dealt", "wait"):
            return dict(echoes={g: {q: m[g] for q, m in r.out[before].items() if m and g in m} for g in r.grp})
        if name in ("degree", "opened"):
            return dict(replies={g: r.bodies(before, g=g) for g in (x.mix if name == "degree" else x.sent)})
        if name == "lock":
            return dict(reply=dict(dl=x.dl, vals=r.vals(), echoes={q: m for q, m in r.out[before].items() if m}))
        return dict(sigs={q: m for q, m in r.out["lock"].items() if m}) if name == "go" else dict(reply=r.bodies(before))

    def go(r, name, who=None):
        """One step at some places. Gives True if all of them answer."""
        out = r.out.setdefault(name, {})
        for p in [q for q in who or r.p if q not in r.skip]:
            m, x = wire(r.fields(name, p)), r.p[p]
            m = (r.edit[name](p, m) if name in r.edit else None) or m
            if "reply" in m:
                m["reply"] = r.sign(p, dict(lock="dg", pieces="pieces").get(name) or reply_step(r.net, name), m["reply"], x.dl)
            if "replies" in m:
                m["replies"] = {g: r.sign(p, reply_step(r.net, name), v, x.gd[g], g) for g, v in m["replies"].items()}
            if p == r.lead or "replies" in m:
                r.replies += [m["reply"]] if "reply" in m else list(m.get("replies", {}).values())
            out[p] = getattr(x, name)(**m)
        return all(out[p] is not None for p in who or r.p if p not in r.skip)

    def to(r, last):
        while r.next <= ORDER.index(last):
            name = ORDER[r.next]
            if r.failed:
                return False
            if name == "pieces" and r.keeps("lead tests pieces"):
                use = "rho" if r.t["kind"] == "make" else "tie"
                for p, m in r.out["wait"].items():
                    if m and marks(r.net, r.p[r.lead].lists, p)[use] != r.p[r.lead].mark(p, use, m["body"]):
                        r.cert = r.head("piece", accused=m, chain=r.chain() + [("degree", r.bodies("dealt", g="H"))] * (use == "tie"))
                        return False
            r.next += 1
            r.failed = not r.go(name)
        return not r.failed

    def chain(r): return [(x, r.p[r.lead].lists[x]) for x in ORDER[3:8]]
    def head(r, kind, **more): return dict(kind=kind, task=r.t, old=r.old, hashes=r.bodies("join"), nonces=r.bodies("hashes"), **more)
    def replay(r, opened, m): return r.head("replay", opened=opened, accused=m, runs={p: x["run"] for p, x in r.bodies("nonces").items() if "run" in x})
    def ask(r, who=None): return {p: x.ask(reply=r.sign(p, "ask", None, None)) or getattr(x, "bared", None) for p, x in r.p.items() if p in (who or r.p)}

    def blame(r, rec):
        """All seeds are asked for. Gives the places that some signed message or reply names."""
        opened = r.ask()
        ms = [m for name in ORDER[2:-2] for v in r.out.get(name, {}).values() if v for m in ([v] if "sig" in v else v.values())]
        ms += [m for m in r.replies if m["step"] not in ("hashes", "nonces", "list of hashes", "list of nonces")]
        return {x for m in ms if (x := judge(r.net, rec, r.replay(opened, m)))} if all(opened.values()) else set()

    def sums(r):
        x, shares = r.p[r.lead], {p: m for p, m in r.out["go"].items() if m}
        for j, m in shares.items():
            v = flat(m["body"]["R"], m["body"]["tau"])
            K, B = r.net.mac(x.kappa, shares, len(v))
            if r.keeps("K0 test") and not same(m["body"]["tag"], mul(K, v) + B[j] - x.D["vals"]["check"][0][r.lead, j]):
                r.cert = r.head("key", kappa=r.net.show(x.kappa), accused=m, D=x.D)
                return False
        t = opened_value(r.net, r.t, x.D["vals"], "base", "hand") + total([m["body"]["R"] for m in shares.values()])
        for p in [q for q in r.grp["new"] if q not in r.skip]:
            m = dict(t=t, tag=total([y["body"]["tau"][p] for y in shares.values()]))
            r.out.setdefault("end", {})[p] = r.p[p].take(reply=r.sign(p, "sum", (r.edit["sum"](p, m) if "sum" in r.edit else None) or m, r.p[p].dg, p))
        return r.close()

    def close(r):
        done = [(p[1], m) for p, m in r.out.get("end", {}).items() if m and "file" in m]
        r.files = [(i, m["file"], m["sig"]) for i, m in done]
        for p in [q for q in r.p if q[0] == "lead" and q not in r.skip and done]:
            m = dict(t=done[0][1]["file"]["t"], shift=done[0][1]["file"]["shift"], sigs=[(i, x) for i, _, x in r.files])
            r.p[p].serve(**((r.edit["serve"](p, m) if "serve" in r.edit else None) or m))
        return len(done) == len([q for q in r.grp["new"] if q not in r.skip])

    def open_set(r, deltas, who=None):
        r.deltas, r.delta = deltas, total([v * lam(r.t["S"])[j] for j, v in deltas.items()])
        r.shown = {p: m["body"] for p in who or r.grp["H"] if (m := r.p[p].open_load(reply=r.sign(p, "set", (r.deltas, r.delta), r.p[p].dg)))}
        return len(r.shown) == len(who or r.grp["H"])

    def load(r, stop=False):
        if not (hasattr(r, "shown") or r.open_set({p[1]: m["body"] for p, m in r.out["go"].items() if m})):
            return False
        x, o = r.p[r.lead], r.old["com"]
        rows = {j: r.p["old", j].load_row(pieces=r.shown) for j in sorted(set(r.t["S"]))}
        if not all(rows.values()):
            return False
        chi = list(rows.values())[0]["body"]["chi"]
        for j, m in rows.items():
            if not r.corrupt and not same(row_slots(m["body"]["row"], o), slot_sums(chi, r.deltas[j], o["k"])):
                r.cert = r.head("slots", accused=m, delta=r.out["go"]["old", j])
                return False
        r.m = dict(pieces=r.shown, deltas=r.deltas, delta=r.delta, rows=rows)
        r.said = {p: r.p[p].watch(**r.m, sig=r.vouch(p, r.m, chi)) for p in r.grp["H"] if p not in r.skip}
        r.cert = next((r.head("complaint", accused=m, lists=x.lists, D=x.D) for m in r.said.values() if m and m["step"] == "complaint"), None)
        r.m["sigs"], r.chi = {p: m for p, m in r.said.items() if m and m["step"] == "loaded"}, chi
        return stop or r.give()

    def digest(r, m, chi): return H("dg2", r.p[r.lead].dg, m["deltas"], m["delta"], chi, {j: y["body"]["row"] for j, y in m["rows"].items()})
    def vouch(r, p, m, chi): return r.sign(p, "loaded", None, r.digest(m, chi))

    def give(r, who=None):
        r.dg2 = r.digest(r.m, r.chi)
        for p in [q for q in who or r.grp["new"] if q not in r.skip]:
            m = wire(r.m) | dict(chi=r.chi)
            m = (r.edit["load"](p, m) if "load" in r.edit else None) or m
            chi = m.pop("chi")
            r.out.setdefault("end", {})[p] = r.p[p].load(**m, sig=r.vouch(p, m, chi))
        return who is not None or r.close()

    def proof(r, **more):
        """What makes an old holder erase."""
        return dict(task=r.t, hashes=r.bodies("join"), nonces=r.bodies("hashes"), dg2=r.dg2, watchers=r.m["sigs"], file=r.files[0][1], sigs=[(i, x) for i, _, x in r.files]) | more


def judge(net, rec, c):
    """Names one place or none. rec is the record of the judge: the committee, the coordinators and the old file."""
    J, t, m = Party(net, "judge"), c["task"], c["accused"]
    old = rec.get("file") if J.keeps("judge keys") else c["old"]
    if J.keeps("judge keys") and ("com" in rec and (t["com"] != rec["com"] or t["leads"] != rec["leads"]) or t["old"] != (fid(net, old) if old else None)):
        return None
    N, f, o = len(t["com"]["keys"]), t["com"]["f"], old and old["com"]
    if not (picked(t["dealers"], f + 1, N) and (picked(t["S"], o["f"] + 1, len(o["keys"])) and picked(t["H"], (2 * o["f"] + o["k"] - len(t["certs"]), 128), len(o["keys"])) if t["old"] else picked(t["base"], 2 * f + 1, N) and picked(t["openers"], f + 1, N))):
        return None
    rid, by = H("id", t, c["hashes"], c["nonces"]), m["by"]
    ok = lambda x, **label: x["by"] in places(t) and signed(net, key_of(t, old, x["by"]), rid, x, **label)
    if not ok(m):
        return None
    if c["kind"] == "two":
        return by if ok(c["other"], step="delta", by=by, dig=m["dig"]) and m["step"] == "delta" and not same(m["body"], c["other"]["body"]) else None
    if c["kind"] == "piece":
        if m["dig"] != functools.reduce(lambda d, x: H(d, *x), c["chain"], rid) or m["step"] not in ("piece", "pieces"):
            return None
        c = c | dict(use="rho" if t["kind"] == "make" else "tie") if J.keeps("judge forms use") or "use" not in c else c
        who = [by] if m["step"] == "piece" else list(m["body"])
        mark = lambda p: H("piece", rid, p if net.has("piece names author") else None, c["use"], m["body"] if m["step"] == "piece" else m["body"][p])
        return by if any(marks(net, dict(c["chain"]), p)[c["use"]] != mark(p) for p in who) else None
    if c["kind"] == "slots":
        o = old["com"]
        return by if m["step"] == "row" and ok(c["delta"], step="delta", by=by, dig=m["dig"]) and not same(row_slots(m["body"]["row"], o), slot_sums(m["body"]["chi"], c["delta"]["body"], o["k"])) else None
    if c["kind"] in ("key", "complaint"):
        D = c["D"]
        if m["dig"] != H("dg", rid, D["dl"], D["vals"], sorted(D["echoes"])):
            return None
    if c["kind"] == "key":
        g, roots = D["vals"]["check"]
        v = m["to"] if m["step"] == "sum" else ("lead", t["lead"])
        if m["step"] not in ("sum", "share") or roots[v] != H("kappa", c["kappa"]):
            return None
        if m["step"] == "sum":
            K, B = net.mac(c["kappa"], [0], NT)
            return by if not same(m["body"]["tag"], mul(K, m["body"]["t"]) + B[0] - g[v]) else None
        x = flat(m["body"]["R"], m["body"]["tau"])
        K, B = net.mac(c["kappa"], [("new", i) for i in t["openers"]], len(x))
        return by if not same(m["body"]["tag"], mul(K, x) + B[by] - g[v, by]) else None
    if c["kind"] == "complaint":
        if m["step"] != "complaint":
            return None
        x, dl = m["body"], rid
        for name in ORDER[3:8]:
            dl = H(dl, name, c["lists"][name])
        j, h = ("old", x["j"]), by[1]
        if h not in t["H"] or j[1] not in t["S"] or J.keeps("judge roles") and by[0] != "old":
            return None
        if dl != D["dl"] or not ok(x["row"], step="row", by=j, dig=m["dig"]):
            return None
        if j == by:
            return by
        a, b = ("new", h), ("new", j[1])
        if old["pairs"][a][b][2] != H("cell", old["id"], b, a, x["salt"], x["cell"]) or c["lists"]["deal"][j][by] != H("told", rid, "deal", j, by, x["tsalt"], x["told"]):
            return by
        point = x["cell"] + shift_at(old, h) * int(J.keeps("judge shift")) - x["told"]["rho"]
        return by if same(at(x["row"]["body"]["row"], h), weigh(x["row"]["body"]["chi"], point)) else j
    o = c["opened"]
    if sorted(o) != sorted(places(t)) or any(c["hashes"][p] != (H("seed", p, c["nonces"][p], x["seed"]), H("kappa", x["kappa"])) for p, x in o.items()):
        return None
    if any(sorted(x["runkeys"]) != [q for q in sorted(o) if q[0] == p[0] == "old" and q != p] for p, x in o.items()):      # one run key for each pair
        return None
    cut = lambda y: {k: v for k, v in y["body"].items() if k != "run"} if y["step"] == "keys" and J.keeps("judge run keys") else y["body"]
    runs = c["runs"] if J.keeps("judge run keys") else {}      # inputs of the replay, which the digests of later steps bind
    if by[0] == "old" and J.keeps("judge key fit") and any((m["body"]["run"] if m["step"] == "keys" else c["runs"][by])[q] != H("run", rid, pair(q, by), x) for q, x in o[by]["runkeys"].items()):
        return None
    name = H(rid, o, runs)
    if name not in net.__dict__.setdefault("replays", {}):
        net.quiet, count = True, len(net.refused)
        boxes = {p: Box(net, "replay") for p in o}
        for p, b in boxes.items():
            b.oks, b.store = [dict(t, me=p, hash=H("task", t))], {t["old"]: dict(file=old)}
        r = Run(net, t, boxes, old)
        for p, x in r.p.items():
            x.preset, x.runkeys_set, x.runlist_set = (o[p]["seed"], o[p]["kappa"], c["nonces"][p]), o[p]["runkeys"], runs.get(p)
        r.to("opened")
        net.quiet, net.refused[count:] = False, []
        net.replays[name] = [y for step_ in ORDER[2:-2] for v in r.out.get(step_, {}).values() if v for y in ([v] if "sig" in v else v.values())]
    return by if any(all(y[k] == m[k] for k in ("step", "by", "to", "dig")) and repr(cut(y)) != repr(cut(m)) for y in net.replays[name]) else None


def user(net, rec, file, sigs, pk=None):
    """The public key that a user takes, or None. rec holds the committee and the origin, with the first file and the epoch that follow from it."""
    U, name = Party(net, "user"), fid(net, file)
    try:
        U.need(user_committee=file["com"] == rec["com"], user_origin=file["old"] == rec["old"])
        must(file["first"] == rec.get("first") and file["epoch"] == rec.get("epoch", 0))
        U.need(user_count=len(set(signers(net, file["com"], name, sigs))) > file["com"]["f"])
    except Refused as e:
        return net.refused.append(("user", "user", e.args[0]))
    return (file["rho"], file["t"]) if U.keeps("user bytes") or pk is None else pk


class Com:
    """A committee with its machines. C holds the numbers of corrupt ones, and boxes gives machines that exist already."""

    def __init__(K, net, name, N, f, k, C=(), boxes=None):
        K.net, K.C = net, sorted(C)
        K.b = {i: (boxes or {}).get(i) or Box(net, "%s%d" % (name, i), i in C) for i in range(1, N + 1)}
        K.com = dict(keys=tuple(b.vk for b in K.b.values()), f=f, k=k)
        K.good, K.N, K.f, K.k = [i for i in K.b if not K.b[i].corrupt], N, f, k

    def read(K, who): [K.b[i].read() for i in who]


def leads(net, honest=False): return [Box(net, "lead0", not honest), Box(net, "lead1")]


def start(B, Ls, A=None, name=None, told=None, boxes=None, old=None, edit=None, lies=None, approve=True, **task):
    """A run into B, from the file name of A if there is one. told changes the task against the approvals."""
    net, f = B.net, B.f
    t = dict(kind="move" if A else "make", com=B.com, leads=tuple(x.vk for x in Ls), old=name, lead=0, dealers=tuple(range(1, f + 2)), base=(), openers=(), S=(), H=(), certs=(), nonce=net.rng.bytes(32))
    t |= dict(S=tuple(sorted(A.C + A.good[:A.f + 1 - len(A.C)])), H=tuple(A.b)) if A else dict(base=tuple(range(1, 2 * f + 2)), openers=tuple(range(1, f + 2)))
    t |= task
    ok, F = {x: t[x] for x in ("kind", "com", "leads", "old")}, A and next((b.store[name]["file"] for b in A.b.values() if name in b.store), old)
    ok |= dict(first=first(net, F), epoch=F["epoch"]) if A else {}
    t |= told or {}
    ok["hash"] = H("task", t)      # the coordinator gives the hash of its task to the operators
    who = {p: (B.b if p[0] == "new" else A.b if p[0] == "old" else Ls)[p[1]] for p in places(t)} | (boxes or {})
    [b.oks.append(ok | dict(me=p)) for p, b in who.items() if approve or b.corrupt]
    r = Run(net, t, who, old or F, edit)
    for p, x in (lies or {}).items():
        r.p[p].lie = x
    return r


def born(net, N=5, f=1, k=2, C=(2,), honest=False, **more):
    K, Ls = Com(net, "a", N, f, k, C), leads(net, honest)
    r = start(K, Ls, **more)
    assert r.to("go") and r.sums(), net.refused
    K.name, K.key, K.run = fid(net, r.files[0][1]), net.runs[r.p[r.lead].id]["s"], r
    return K, Ls


def holds(K, name):
    """The value that the rows of honest holders give under a file, or None if they are too few or do not fit."""
    recs = {i: K.b[i].store[name] for i in K.good if name in K.b[i].store}
    F = next(iter(recs.values()))["file"] if recs else None
    if len(recs) <= (F["com"]["f"] if F else 0):
        return None
    c = F["com"]
    S = {i: row_slots({h: v + shift_at(F, h) for h, v in x["row"].items()}, c)[:NV] for i, x in recs.items()}
    return at(S, 0, c["f"]) if fits(S, c["f"]) and all(fits(x["row"], deg(c)) for x in recs.values()) else None


def true(K, name, key): return (v := holds(K, name)) is not None and same(v, key[:NV])
def false(K, name, key): return (v := holds(K, name)) is not None and not same(v, key[:NV])      # the rows fit one value, and it is not the key


def shows(*Ks, need=NV):
    """The view fixes all values of the key, or need sums on them. Under all rules one sum counts."""
    [K.read(K.C) for K in Ks]
    return Ks[0].net.fixes() >= (need if Ks[0].net.drop else 1)
