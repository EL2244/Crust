"""Parties of robust Graupel on Gyre's engine, for robust_box_inputs.py.

Real: the messages, tests, counts and order of the steps, and the linear algebra of sharings, checks and openings.
Ideal: hashes, KEM and signatures. Values are linear forms over one prime, with variables of their own for each of the three fields q, a (for M1) and b (for M2), and the challenge of a check lies in that prime field.
The steps above the box keep their shape and lose their sizes: a polynomial of masks has two values, of which one sum opens, masks hide perfectly, no cap or range is tested, and each attempt is accepted.
So a signature is the relation z - c s + y' = w on these forms, and no signature of FIPS 204 is made.
"""
import itertools

from _inputs_kit import *

FIELDS, K, ZERO, COIN = "qab", 2, bytes(32), 3
inv = lambda x: pow(x % PRIME, -1, PRIME)
num = lambda *a: 1 + int.from_bytes(H(*a)[:8], "little") % (PRIME - 1)
vec = lambda xs: np.array(list(xs) + [None], object)[:-1]
same = lambda a, b: plain(a) == plain(b)


def at(xs, ys, x):
    """The value at x of the polynomials through the vectors ys at the points xs."""
    out = 0
    for i, xi in enumerate(xs):
        w = 1
        for j, xj in enumerate(xs):
            w = w * (x - xj) * inv(xi - xj) % PRIME if j != i else w
        out = ys[i] * w + out
    return out


def decode(pts, f, need):
    """f + 1 points whose polynomials pass through need whole vectors, or None."""
    for base in itertools.combinations(range(len(pts)), f + 1):
        xs, ys = [pts[i][0] for i in base], [pts[i][1] for i in base]
        if len(set(xs)) == f + 1 and sum(same(at(xs, ys, x), y) for x, y in pts) >= need:
            return xs, ys


class Box(Net):
    def shows(n, fields=FIELDS):
        """True if the view fixes a sum on the values of the key in one of these fields. A sum across fields does not count."""
        keep, out = (n.var, n.keyvars), False
        for F in fields if n.fixes() else ():
            n.var, n.keyvars = {**keep[0], **{(None, "key", v): v for v in keep[1] if v not in n.of_field[F]}}, n.of_field[F]
            out = out or n.fixes() > 0
            n.var, n.keyvars = keep
        return out

    def knows(n, form):
        """True if the view fixes this form."""
        keep, n.forms, t = (n.forms, n.keyvars), list(n.forms), Lin({-1: 1})
        before, n.keyvars = n.fixes(), n.keyvars + [-1]
        n.forms.append(form + t)
        out = n.fixes() > before
        n.forms, n.keyvars = keep
        return out


purpose_of = lambda r: H("purpose", r["label"], r["old"], r["T"], r["f"], r["vks"])
digest = lambda r: H("record", purpose_of(r), r["eks"])
entry = lambda base, x, i, salt: H("entry", base, x["pk"], x["table"], i, len(x["record"]["vks"]), x["record"]["T"], x["record"]["f"], salt, x["pts"])
name_of = lambda base, entries: H("name", base, entries)
base_of = lambda x: H("moved", x["tuple"]) if x["tuple"] else H("dealt", digest(x["record"]), x["pk"], x["t"], x["table"])
shape = lambda pts: set(pts) == set(FIELDS) and [len(pts[F]) for F in FIELDS] == [K + 1, K, K]
formed = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg


class Role(Party):
    def forms(s, rule):
        """False if a rule on how all parties form a value is dropped."""
        s.net.met.add(rule)
        return rule not in s.net.drop


class Host(Role):
    """A disk with its caller. tasks, messages, records and dealer are the words of the caller."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.ids, s.seeds, s.procs, s.tasks, s.messages, s.records, s.dealer, s.tables, s.stuck = {}, {}, [], [], set(), {}, None, {}, None

    def identity(s, label):
        s.ids[label] = s.ids.get(label) or s.net.pair("sig")
        if s.corrupt: s.net.tell(s.ids[label][0])
        return s.ids[label][1]

    def link(s, r, key=None):
        had = s.seeds.get(purpose_of(r))
        if had and not key: return had["ek"], s.net.sign(had["sk"], "link", had["ek"], purpose_of(r))
        (sk, vk), (dk, ek) = s.ids[r["label"]], key or s.net.pair("kem")
        s.seeds[purpose_of(r)] = dict(sk=sk, vk=vk, dk=dk, ek=ek, link=s.fresh(), name=None, share=None)
        if s.corrupt and not key: s.net.tell(dk)
        return ek, s.net.sign(sk, "link", ek, purpose_of(r))

    def fit(s, r):
        """The tests on a record."""
        n = len(r["vks"])
        s.need(record_signed=lambda: len(r["eks"]) == len(r["sigs"]) == n and all(s.net.valid(v, g, "link", e, purpose_of(r)) for v, e, g in zip(r["vks"], r["eks"], r["sigs"])),
               identity_keys_distinct=len(set(r["vks"])) == n, link_keys_distinct=len(set(r["eks"])) == n, bounds=1 <= r["f"] and 2 * r["f"] + 1 <= r["T"] <= n)

    def place(s, r, seed):
        s.need(own_key=seed["vk"] in r["vks"] and r["eks"][r["vks"].index(seed["vk"])] == seed["ek"])
        return 1 + r["vks"].index(seed["vk"])

    def fetch(s, table, wanted):
        s.need(table_hash=H("table", table) == wanted)
        s.tables[wanted] = table

    @step("dealer", "label", "pk", "t", "hash", "pts", "salt", "entries", "table", "record?")
    def take_deal(s, dealer, label, pk, t, hash, pts, salt, entries, table, record=None):
        s.need(dealer=dealer == s.dealer, record_of_the_caller=record is None or record == s.records[label])
        r = record or s.records[label]
        s.fit(r)
        if purpose_of(r) not in s.seeds: raise Refused("seed")
        seed = s.seeds[purpose_of(r)]
        x = dict(record=r, pk=pk, t=t, table=hash, pts=pts, salt=salt, entries=entries, tuple=None, i=s.place(r, seed))
        x["base"] = base_of(x)
        s.need(deal_form=shape(pts) and len(entries) == len(r["vks"]), deal_entry=lambda: entries[x["i"] - 1] == entry(x["base"], x, x["i"], salt), deal_once=seed["name"] is None)
        s.fetch(table, hash)
        x["name"] = seed["name"] = name_of(x["base"], entries)
        seed["share"] = x
        return dict(name=x["name"], i=x["i"], table=hash)

    def load(s, seed):
        x = seed["share"]
        s.need(base_again=base_of(x) == x["base"] and (not x["tuple"] or x["tuple"]["task"]["new"] == x["record"]))
        s.place(x["record"], seed)
        own = entry(x["base"], x, x["i"], x["salt"])
        if x["entries"] is None: s.need(entry_again=x["entry"] == own)
        else: s.need(entry=x["entries"][x["i"] - 1] == own != ZERO, name=name_of(x["base"], x["entries"]) == x["name"])
        return x

    @step("task")
    def hello(s, task):
        s.need(task_approved=task in s.tasks)
        found = [d for d in s.seeds.values() if d["share"] and (d["share"]["name"] or d["share"]["base"]) == task["name"]]
        if not found: raise Refused("share")
        x = s.load(found[0])
        s.need(list_stored=x["entries"] is not None)
        s.need(record_in_use=task["record"] == x["record"], key_in_use=task["pk"] == x["pk"] and (task["kind"] == "sign" or (task["t"], task["table"]) == (x["t"], x["table"])))
        if task["kind"] == "sign":
            s.need(sizes=1 <= task["nb"] <= 2)
        else:
            s.fit(task["new"])
            s.need(purpose_names_source=task["new"]["old"] == (task["name"], digest(task["record"])))
        s.procs.append(Proc(s, found[0], task, s.fresh() if s.forms("fresh bytes") or not s.stuck else s.stuck))
        return s.procs[-1].hello

    @step("name", "ctx", "msg")
    def approve(s, name, ctx, msg):
        d = next(d for d in s.seeds.values() if d["name"] == name)
        x = s.load(d)
        s.need(approver_asked=(name, None, ctx, msg) in s.messages, approver_context=len(ctx) <= 255)
        return x["i"], s.net.sign(d["sk"], "approval", *approval(s, name, x["record"], ctx, msg))

    @step("task", "gifts", "table", "f?")
    def take_gifts(s, task, gifts, table, f=None):
        s.need(newcomer_approves=task in s.tasks)
        old, new = task["record"], task["new"]
        s.fit(old), s.fit(new)
        if purpose_of(new) not in s.seeds: raise Refused("seed")
        seed = s.seeds[purpose_of(new)]
        s.need(purpose_names_old=new["old"] == (task["name"], digest(old)), store_once=seed["name"] is None)
        j, f, groups = s.place(new, seed), old["f"] if s.keeps("f of the old record") or f is None else f, {}
        for g in gifts:
            try:
                u, i = g["tuple"], g["i"]
                s.need(giver_listed=1 <= i <= len(old["vks"]), tuple_task=u["task"] == task, tuple_fields=(u["pk"], u["t"], u["table"]) == (task["pk"], task["t"], task["table"]),
                       gift_signed=lambda: s.net.valid(old["vks"][i - 1], g["sig"], "given", u, g["digests"]),
                       gift_digest=lambda: len(g["digests"]) == len(new["vks"]) and g["digests"][j - 1] == parcel_digest(s, "gift digest covers all fields", g["ct"], g["masked"]), gift_form=shape(g["masked"]))
            except Refused as e:
                s.net.refused.append((s.name, "gift", e.args[0]))
                continue
            pad, got = gift_stream(s, s.net.decaps(seed["dk"], g["ct"]), g["ct"], u, i, j), groups.setdefault(H(u) if s.keeps("one tuple") else 0, (u, []))[1]
            if i not in [p[0] for p in got] or not s.keeps("givers distinct"):
                got.append((i, np.concatenate([g["masked"][F] - pad[F] for F in FIELDS])))
        for u, got in groups.values():
            fit = decode(got, f, 2 * f + 1 if s.keeps("gift count") else f + 1)
            if fit:
                v = at(*fit, 0)
                s.fetch(table, u["table"])
                x = dict(record=new, pk=u["pk"], t=u["t"], table=u["table"], pts=dict(q=v[:K + 1], a=v[K + 1:2 * K + 1], b=v[2 * K + 1:]), salt=s.fresh(), entries=None, tuple=u, i=j, name=None, ack=None)
                x["base"] = seed["name"] = base_of(x)
                x["entry"], seed["share"] = entry(x["base"], x, j, x["salt"]), x
                if s.corrupt: s.net.show(x["pts"])
                return s.send_entry(record=new)
        raise Refused("gift count")

    def moved(s, record):
        seed = s.seeds.get(purpose_of(record))
        if not seed or not seed["share"]: raise Refused("seed")
        return seed, s.load(seed)

    @step("record")
    def send_entry(s, record):
        seed, x = s.moved(record)
        return dict(entry=x["entry"], sig=s.net.sign(seed["sk"], "entry", x["entry"], x["base"], digest(x["record"])))

    @step("record", "entries", "sigs")
    def take_list(s, record, entries, sigs):
        seed, x = s.moved(record)
        r = x["record"]
        s.need(one_list_stored=x["entries"] is None, list_full=len(entries) == len(sigs) == len(r["vks"]) and ZERO not in entries, own_entry=entries[x["i"] - 1] == x["entry"],
               entries_signed=all(e == ZERO or s.net.valid(v, g, "entry", e, x["base"], digest(r)) for v, e, g in zip(r["vks"], entries, sigs)))
        x["entries"], x["name"] = entries, name_of(x["base"], entries)
        seed["name"], x["ack"] = x["name"], s.net.sign(seed["sk"], "stored", x["name"], digest(r))
        return dict(ack=x["ack"])

    @step("record")
    def stored(s, record):
        x = s.moved(record)[1]
        return dict(entries=x["entries"], ack=x["ack"])

    @step("record")
    def give_up(s, record):
        s.need(give_up_before_list=s.seeds[purpose_of(record)]["share"]["entries"] is None)
        del s.seeds[purpose_of(record)]
        return dict(gone=1)

    @step("task", "given", "entries", "acks", "name?")
    def erase(s, task, given, entries, acks, name=None):
        key = next((k for k, d in s.seeds.items() if d["share"] and (d["name"] == task["name"] and d["share"]["record"] == task["record"] or not s.keeps("erase names share"))), None)
        if key is None: raise Refused("erase names share")
        old, new, u = s.seeds[key]["share"]["record"], task["new"], given[0]["tuple"]
        s.fit(new)
        s.need(erase_purpose=new["old"] == (task["name"], digest(task["record"])),
               erase_givers=u["task"] == task and len({g["i"] for g in given if g["tuple"] == u and 1 <= g["i"] <= len(old["vks"]) and s.net.valid(old["vks"][g["i"] - 1], g["sig"], "given", u, g["digests"])}) > old["f"])
        name = name_of(H("moved", u), entries) if s.keeps("erase forms name") or name is None else name
        good = [s.net.valid(v, g, "stored", name, digest(new)) for v, g in zip(new["vks"], acks)]
        s.need(erase_on_all=len(acks) == len(new["vks"]) and all(good))
        for p in s.procs: p.ended |= p.seed is s.seeds[key]
        del s.seeds[key]
        return dict(gone=1)

    def restart(s):
        for p in s.procs: p.ended = True
        s.messages = set()


def approval(s, name, record, ctx, msg):
    return (name, digest(record)) if s.forms("approval names sharing") else (), formed(ctx, msg) if s.forms("approval names context") else msg


def parcel_digest(s, rule, ct, part, *more):
    return H("parcel", ct, more, part if s.forms(rule) else part["q"])


def gift_stream(s, key, ct, u, i, j):
    run = s.net.stream(s.net.F(key, "give", ct, u["sid"], u["V"], i, j), 3 * K + 1)
    pad = dict(q=run[:K + 1], a=run[K + 1:2 * K + 1], b=run[2 * K + 1:])
    return pad if s.forms("places of a gift stream") else {F: v[[0] * len(v)] for F, v in pad.items()}


def sizes(task, T, f, m, deg):
    """For each field the kinds of its rows, and W. Rows hold 2W narrow masks, one flood for each attempt, one blind and the free rows."""
    free = lambda n: "f" * -(-n // (T - f))
    if task["kind"] == "move":
        return dict(q=free((K + 1) * deg), a=free(K * deg), b=free(K * deg)), 0
    na = 2 * task["nb"]
    W = -(-2 * na * (f + 2) // m)
    return dict(q="c" * (2 * W + na + 1) + free(COIN), a="d" * (2 * W + na + 1), b="c" * (na + 1)), W


class Proc(Role):
    """One process of a member. It serves one batch."""

    def __init__(s, host, seed, task, v):
        super().__init__(host.net, host.name, host.corrupt)
        s.host, s.seed, s.task, s.x, n = host, seed, task, seed["share"], host.net
        s.rec = task["record"]
        s.T, s.f, s.i = s.rec["T"], s.rec["f"], 1 + s.rec["vks"].index(seed["vk"])
        s.batch, spare = n.F(seed["link"], "batch", v, task), n.F(seed["link"], "spare", v, task)
        s.dk2, ek2 = spare, flow(32, "kem", spare)
        n.sks[ek2] = spare
        nonce = n.F(seed["link"], "nonce", v, task)
        s.hello = dict(i=s.i, nonce=nonce, spare=ek2, sig=n.sign(seed["sk"], "hello", task, s.i, nonce, ek2))
        s.sid = s.D = s.V = s.call = s.prog = s.gift = None
        s.ended = s.locked = s.voted = s.echoed_ = s.complained = s.used = False
        s.made, s.said, s.theta, s.out = [], set(), {}, []

    vk = lambda s, i: s.rec["vks"][i - 1] if 1 <= i <= len(s.rec["vks"]) else ZERO
    objection_ok = lambda s, o: s.net.valid(s.vk(o["l"]), o["sig"], "objection", s.rec["eks"][o["l"] - 1], s.vk(o["i"]))
    link = lambda s, ek: s.net.encaps(ek, s.net.F(s.seed["link"], "coins", ek))
    def alive(s, ok=True):
        if s.ended or not ok: raise Refused("turn")
    def after(s, i, n):
        k = s.M.index(i) if i in s.M else -1
        return [l for l in dict.fromkeys(s.M[(k + d) % len(s.M)] for d in range(1, n + 1)) if l != i]
    def streams(s, k, i, l):
        lab = lambda F: (F,) if s.forms("field in a stream") else ()
        run = {F: s.net.stream(k, len(s.rows[F]) + 1, "points", s.sid, i, l, *lab(F)) for F in FIELDS}
        if not s.forms("places of a stream"):
            for F in FIELDS: run[F][1::2] = run[F][0::2][:len(run[F]) // 2]
        return run
    def alone(s, i, l, F):
        """The places at which l takes its point of dealer i from the stream alone."""
        return [l in s.after(i, s.f + (kind != "c")) for kind in s.rows[F] + "x"]
    def gamma(s, i, digests, F): return num("challenge", s.sid, i, digests if s.forms("challenge reads digests") else (), F)
    def fold(s, g, pts):
        first, chi = int(s.forms("powers from 1")), int(s.forms("mask on the check"))
        return sum((p * pow(g, t + first, PRIME) for t, p in enumerate(pts[:-1])), pts[-1] * chi)
    def seal(s, l, ek, coins):
        ct, key = s.net.encaps(ek, coins)
        mask = s.net.F(key, "mask", ct, s.sid, s.i, l, s.kappa[l])
        s.net.rule((mask,), s.k[l])
        return dict(ct=ct, c=xor(s.k[l], mask))
    def unseal(s, dk, i, p, kappa):
        key = s.net.decaps(dk, p["ct"])
        return key, xor(p["c"], s.net.F(key, "mask", p["ct"], s.sid, i, s.i, kappa))

    @step("M", "hellos", "objections")
    def start(s, M, hellos, objections):
        s.alive(s.batch)
        n, N = s.net, len(s.rec["vks"])
        s.need(one_list=s.sid is None, list_short=len(M) >= s.T, list_long=len(M) <= s.T + s.f, list_once=rising(M), list_inside=all(1 <= i <= N for i in M),
               entries_held=lambda: not s.x["entries"] or all(s.x["entries"][i - 1] != ZERO for i in M if i <= N), own_hello=s.hello in hellos,
               one_hello_each=[h["i"] for h in hellos] == M, hello_signed=all(n.valid(s.vk(h["i"]), h["sig"], "hello", s.task, h["i"], h["nonce"], h["spare"]) for h in hellos),
               objection_pairs=all(o["l"] != o["i"] for o in objections) and len({(o["l"], o["i"]) for o in objections}) == len(objections),
               objection_signed=all(o["l"] in M and o["i"] in M and s.objection_ok(o) for o in objections))
        s.M, s.spares, s.listed = M, {h["i"]: h["spare"] for h in hellos}, [(o["l"], o["i"]) for o in objections]
        s.sid = H("sid", s.task, [(h["i"], h["nonce"], h["spare"]) for h in hellos], s.listed)
        s.sigma = n.F(s.batch, "sigma", s.sid, s.i)
        s.deg = s.task["new"]["f"] if s.task["kind"] == "move" else 0
        s.rows, s.W = sizes(s.task, s.T, s.f, len(M), s.deg)
        return s.deal()

    def deal(s, shift={}, late={}, again=False, degree=None):
        """shift moves points before the digests and late after them, again forms the digests once more, and degree names the members through whose points the check runs. Only cheaters set them."""
        n, others = s.net, [l for l in dict.fromkeys(s.M) if l != s.i]
        s.k = {l: n.F(s.sigma, "dealt", s.sid, s.i, l) for l in others}
        s.kappa = {l: H("kappa", s.k[l], s.sid, s.i, l) for l in others}
        run, s.pts = {l: s.streams(s.k[l], s.i, l) for l in others}, {l: {} for l in s.M}
        for F in FIELDS:
            coins = n.stream(n.F(s.sigma, "coins", s.sid, s.i), len(s.rows[F]), F)
            cols = []
            for t, kind in enumerate(s.rows[F] + "x"):
                xs = s.after(s.i, s.f + (kind != "c"))
                cols.append(([0] * (kind == "c") + xs, [coins[t] for _ in range(kind == "c")] + [run[l][F][t] for l in xs]))
            for l in s.M: s.pts[l][F] = vec(at(xs, ys, l) + shift.get((l, F, t), 0) for t, (xs, ys) in enumerate(cols))
        item = lambda l: {F: vec(p - r for p, r, a in zip(s.pts[l][F], run[l][F], s.alone(s.i, l, F)) if not a) for F in FIELDS}
        parcels = {l: dict(s.seal(l, s.spares[l], n.F(s.sigma, "spare", s.sid, s.i, l)) if (l, s.i) in s.listed else s.seal(l, s.rec["eks"][l - 1] if l <= len(s.rec["eks"]) else ZERO, n.F(s.seed["link"], "coins", s.rec["eks"][(l - 1) % len(s.rec["eks"])])), kappa=s.kappa[l], item=item(l)) for l in others}
        digests = [s.digest(parcels[l]) if l != s.i else ZERO for l in s.M]
        for (l, F, t), move in late.items():
            s.pts[l][F][t] = s.pts[l][F][t] + move(s.gamma(s.i, digests, F))
            parcels[l]["item"] = item(l)
        if again: digests = [s.digest(parcels[l]) if l != s.i else ZERO for l in s.M]
        s.header = dict(digests=digests, sigma={F: vec(s.fold(s.gamma(s.i, digests, F), s.pts[l][F]) for l in degree or s.M[:s.f + 1]) for F in FIELDS})
        return dict(header=s.header, sig=n.sign(s.seed["sk"], "header", s.sid, s.header), parcels=parcels)

    def digest(s, p): return parcel_digest(s, "digest covers all fields", p["ct"], p["item"], p["c"], p["kappa"])

    @step("D", "headers", "parcels")
    def test(s, D, headers, parcels):
        s.alive(s.sid and not s.locked)
        s.need(voter_rests=not s.voted, takes_once=s.D is None, dealers_inside=set(D) <= set(s.M), dealers_once=len(set(D)) == len(D), dealers_rise=D == sorted(D), dealers_count=len(D) >= s.T, own_dealing=s.i in D,
               header_signed=all(s.net.valid(s.vk(i), headers[i]["sig"], "header", s.sid, headers[i]["header"]) for i in D), own_header=s.i not in D or same(headers[s.i]["header"], s.header),
               check_length=all(len(h["header"]["digests"]) == len(s.M) and all(len(h["header"]["sigma"][F]) == s.f + 1 for F in FIELDS) for h in headers.values()),
               parcel_digest=all(headers[i]["header"]["digests"][s.M.index(s.i)] == s.digest(parcels[i]) for i in D if i != s.i),
               item_form=all(len(parcels[i]["item"][F]) == s.alone(i, s.i, F).count(False) for i in D if i != s.i for F in FIELDS))
        s.D, s.heads, s.parcels, s.keys, s.waits = D, {i: headers[i]["header"] for i in D}, parcels, {}, set()
        for i in set(D) - {s.i}:
            spare = (s.i, i) in s.listed
            key, k = s.unseal(s.dk2 if spare else s.seed["dk"], i, parcels[i], parcels[i]["kappa"])
            if not s.keeps("kappa") or H("kappa", k, s.sid, i, s.i) == parcels[i]["kappa"]:
                s.keys[i] = k
                if not spare: s.theta[i] = key
            elif spare: return s.complain()
            else:
                s.waits.add(i)
                if not s.keeps("no key toward an objected dealer"): s.theta[i] = key
        if s.waits:
            return dict(objections=[dict(l=s.i, i=i, sig=s.net.sign(s.seed["sk"], "objection", s.seed["ek"], s.vk(i))) for i in sorted(s.waits)])
        return s.points()

    def complain(s):
        s.complained = True
        return dict(complaint=1)

    @step("objections", "spare?")
    def objected(s, objections, spare=None):
        s.alive(s.sid and not s.locked and not s.voted)
        s.need(objection_signed=all(o["i"] == s.i and o["l"] in s.k and s.objection_ok(o) for o in objections))
        to = lambda l: s.spares[l] if spare is None or s.keeps("spare key from the list") else spare
        return dict(answers={o["l"]: s.seal(o["l"], to(o["l"]), s.net.F(s.sigma, "spare", s.sid, s.i, o["l"])) for o in objections})

    @step("answers")
    def answered(s, answers):
        s.alive(s.D and not s.locked and not s.voted)
        s.need(complaint_closes=not s.complained, answer_asked=set(answers) == s.waits and s.waits)
        for i, p in answers.items():
            s.keys[i] = s.unseal(s.dk2, i, p, s.parcels[i]["kappa"])[1]
            if s.keeps("kappa") and H("kappa", s.keys[i], s.sid, i, s.i) != s.parcels[i]["kappa"]: return s.complain()
        s.waits = set()
        return s.points()

    def points(s):
        s.got = {s.i: s.pts[s.i]} if s.i in s.D else {}
        for i in set(s.D) - {s.i}:
            run, s.got[i] = s.streams(s.keys[i], i, s.i), {}
            for F in FIELDS:
                rest = iter(s.parcels[i]["item"][F])
                s.got[i][F] = vec(r if a else r + next(rest, 0) for r, a in zip(run[F], s.alone(i, s.i, F)))
                sigma = s.heads[i]["sigma"][F]
                if s.keeps("test of points") and (F == "q" or s.keeps("test in each field")) and at(s.M[:len(sigma)], sigma, s.i) != s.fold(s.gamma(i, s.heads[i]["digests"], F), s.got[i][F]):
                    return s.complain()
        s.need(echo_once=not s.echoed_)
        s.echoed_ = True
        s.V = H("view", s.sid if s.forms("sid in the view") else 0, s.D if s.forms("dealers in the view") else 0, [s.heads[i] for i in s.D] if s.forms("headers in the view") else 0, s.rows)
        return dict(tags=s.say("echo", ZERO))

    def statement(s, name, body):
        name = "echo" if name == "use" and not s.forms("use has its own name") else name
        name = name if name in ("echo", "use", "vote") or s.forms("name in a statement") else 0
        V = s.V if name == "echo" or name != "vote" and s.forms("view in later statements") else 0
        return H("statement", name, s.sid if s.forms("sid in a statement") else 0, V, H("body", body))
    def tag(s, key, i, l, st): return s.net.F(s.net.F(key, "theta", *(s.sid, i, l) if s.forms("names in the tag key") else ()), "tag", st)
    def say(s, name, body):
        st = s.statement(name, body)
        s.made = s.made[-1:] + [st]
        s.said.add(st)
        key = (lambda l: s.theta.get(l)) if s.forms("tag key from the link") else (lambda l: s.keys.get(l) if s.D else None)
        return {l: s.tag(key(l), s.i, l, st) if key(l) else s.fresh() for l in s.M if l != s.i}
    def count(s, tags, rule, inside, name, body, need, told, kept=None):
        """The count of parties with a valid tag or signature on the statement that this process forms. body is a function of the party."""
        good, link = [], s.forms("tag key from the link")
        for i, kind, value in tags:
            if i == s.i or not 1 <= i <= len(s.rec["vks"]) or i not in inside and s.keeps(rule + " from its set"): continue
            st = s.statement(name, body(i))
            key = s.link(s.rec["eks"][i - 1])[1] if link else s.k.get(i, ZERO)
            if value == (s.tag(key, i, s.i, st) if kind == "t" else s.net.valid(s.vk(i), value, "statement", st) and value): good.append(i)
        good = list(set(good)) if s.keeps("counts distinct") else good
        if kept is not None: kept.update(good); good = kept
        own = not s.keeps("counts itself once made") or s.statement(name, body(s.i)) in s.said
        if own + len(good) < (need if told is None or s.keeps(rule + " count") else told): raise Refused(rule + " count")

    @step("tags", "count?")
    def echoed(s, tags, count=None):
        s.alive(s.echoed_ and not s.locked)
        s.need(voter_never_locks=not s.voted, voter_rests=not s.voted, complaint_closes=not s.complained)
        s.count(tags, "lock", s.D, "echo", lambda i: ZERO, s.T, count)
        s.locked, wide = True, len(s.D) - s.f + (not s.forms("values of a row")) * s.f
        s.free = {F: [sum(s.got[d][F][t] * pow(d, g, PRIME) for d in s.D) for t, kind in enumerate(s.rows[F]) if kind == "f" for g in range(wide)] for F in FIELDS}
        if s.keeps("erase at the lock"): s.sigma = None
        s.prog = s.sign_batch() if s.task["kind"] == "sign" else s.move_batch()
        return s.go(None)

    @step("sid?", "M?")
    def vote(s, sid=None, M=None):
        s.alive()
        if sid and not s.keeps("listed process votes"): s.sid, s.M = sid, M
        s.alive(s.sid)
        s.need(locked_never_votes=not s.locked)
        s.voted = True
        return dict(tags=s.say("vote", ZERO))

    @step("tags", "count?")
    def disclose(s, tags, count=None):
        s.alive(s.sid and s.sigma)
        s.need(own_vote=s.voted)
        s.count(tags, "vote", s.M, "vote", lambda i: ZERO, s.T, count)
        return dict(sigma=s.sigma)

    @step("statement")
    def attest(s, statement):
        s.alive()
        s.need(signs_own_statements=statement in s.made)
        return dict(sig=s.net.sign(s.seed["sk"], "statement", statement))

    def go(s, value):
        try: s.call = s.prog.send(value)
        except StopIteration as e:
            s.call = None
            return e.value
        s.kept = set()
        return dict(ready=1) if s.call[0] == "message" else dict(name=s.call[1], body=s.call[2], tags=s.say(*s.call[1:]))

    @step("tags", "count?", "degree?")
    def passed(s, tags, count=None, degree=None):
        s.alive(s.call and s.call[0] == "agree")
        s.need(voter_rests=not s.voted)
        s.count(tags, "agree", s.D, s.call[1], lambda i: s.call[2], s.T, count)
        if degree is not None and not s.keeps("degree from the new record"): s.deg = degree
        return s.go(None)

    @step("senders", "vectors", "tags", "count?")
    def take(s, senders, vectors, tags, count=None):
        s.alive(s.call and s.call[0] == "open")
        s.need(voter_rests=not s.voted, f_vectors=len(senders) == len(vectors) == s.f, senders_distinct=len(set(senders) | {s.i}) == len(senders) + 1, senders_inside=set(senders) <= set(s.D),
               vector_form=all(len(v) == len(s.call[2]) for v in vectors))
        pts = {s.i: s.call[2], **{i: vec(list(v) + [0] * (len(s.call[2]) - len(v))) for i, v in zip(senders, vectors)}}
        xs, ys = list(pts), list(pts.values())
        s.count(tags, "open", s.D, s.call[1], lambda i: at(xs, ys, i), 2 * s.f + 1, count, None if s.keeps("one message") else s.kept)
        return s.go(at(xs, ys, 0))

    @step("ctx", "msg", "approvals?", "mu?", "count?")
    def sign(s, ctx, msg, approvals=(), mu=None, count=None):
        again = s.call and s.call[0] == "agree" and s.call[1][0] == "message"
        s.alive(s.call and (s.call[0] == "message" or again))
        good = [i for i, g in approvals if s.net.valid(s.vk(i), g, "approval", *approval(s, s.x["name"], s.rec, ctx, msg))]
        good, need = set(good) if s.keeps("approvals distinct") else good, s.T if count is None or s.keeps("approval count") else count
        asked = any(m[1] and (m[0], *m[2:]) == (s.x["name"], ctx, msg) and (m[1] == tuple(s.D) or not s.keeps("approval names members")) for m in s.host.messages)
        s.need(voter_rests=not s.voted, name_once=not again, context_length=len(ctx) <= 255, message_approved=asked or len(good) >= need)
        s.mu = H("mu", s.x["pk"], formed(ctx, msg)) if mu is None or s.keeps("mu formed") else mu
        if again:
            s.call = (*s.call[:2], s.mu)
            return dict(name=s.call[1], body=s.mu, tags=s.say(*s.call[1:]))
        return s.go(None)

    @step()
    def end(s):
        """The process erases its stage, and sid, seeds and keys. A process that drops the second erasure still forgets its stage."""
        s.ended, s.locked, s.voted, s.echoed_, s.complained, s.call, s.prog = s.keeps("end is final"), False, False, False, False, None, None
        if s.keeps("end erases keys"):
            s.sid = s.batch = s.sigma = s.dk2 = s.D = s.V = s.pts = s.got = s.free = None
            s.k, s.keys, s.theta, s.made, s.said = {}, {}, {}, [], set()
        return dict(gone=1)

    def sign_batch(s):
        n, W, na, ok = s.net, s.W, 2 * s.task["nb"], s.x["pts"]
        s.coin = yield "open", "coin", vec(s.free["q"][:COIN])
        tau = H("coin", s.V if s.forms("view in the coin") else 0, s.coin)
        order = {d: sorted(range(2 * W), key=lambda t: H("mix", tau, d, t)) for d in s.D}
        yield "open", "mix", vec(s.got[d][F][order[d][2 * l]] + s.got[d][F][order[d][2 * l + 1]] * (d + 1) for F in "qa" for d in s.D for l in range(W))
        flood = lambda d, F, t: s.got[d][F][2 * W * (F != "b") + t]
        yield "open", "rows", vec(sum(sum(flood(d, F, t) * num("rows", tau, t) for t in range(na)) + flood(d, F, na) for d in s.D) for F in FIELDS)
        table = s.host.tables[s.x["table"]]
        s.need(table_at_load=H("table", table) == s.x["table"])
        yield "agree", "digest", H("digest", s.D, s.rows, tau, table)
        e, used, rho = s.f + 2, {d: 0 for d in s.D}, []
        for slot in range(2 * na):
            ds = [s.D[(slot * e + k) % len(s.D)] for k in range(e)]
            if max(used[d] for d in ds) >= W: break
            rho.append({F: sum(s.got[d][F][order[d][2 * used[d] + 1]] for d in ds) for F in "qa"})
            for d in ds: used[d] += 1
        phase = lambda F, *lab: sum(ok[F][k] * num(*lab, k) for k in range(K))
        if not s.corrupt and table not in n.true: n.false_table = True
        nu = yield "open", "convert", vec(phase("a", "round", table, tau, t) + r["a"] for t, r in enumerate(rho))
        y = [n.body(table, tau, t) + phase("q", "nonce", table, tau, t) + r["q"] - nu[t] for t, r in enumerate(rho)]
        for a in range(len(rho) // 2):
            yield "message",
            yield "agree", ("message", a), s.mu
            mu = s.mu
            w = yield "open", ("w", a), vec([y[2 * a] + y[2 * a + 1]])
            c = num("challenge", mu, w)
            yield "open", ("v", a), vec(phase(F, "scalar", table, tau, a, c) + sum(flood(d, F, a) for d in s.D) for F in FIELDS)
            z = yield "open", ("z", a), vec([y[2 * a] + ok["q"][K] * c])
            s.out.append(dict(mu=mu, w=w[0], c=c, z=z[0], rest=y[2 * a + 1]))
        return dict(spent=1)

    def move_batch(s):
        if s.keeps("give after use") or s.corrupt: yield "agree", "use", ZERO
        new, x, first = s.task["new"], s.x, int(s.forms("places from 1"))
        u = dict(task=s.task, sid=s.sid, V=s.V, **{k: (x if s.keeps("stored values signed") else s.task)[k] for k in ("pk", "t", "table")})
        one, parcels = s.forms("one place for a uniform value"), []
        for j, ek in enumerate(new["eks"], 1):
            ct, key = s.link(ek)
            pad = gift_stream(s, key, ct, u, s.i, j)
            parcels.append(dict(ct=ct, masked={F: vec(v + sum(s.free[F][t * one * s.deg + k] * (j - 1 + first) ** (k + 1) for k in range(s.deg)) + pad[F][t] for t, v in enumerate(x["pts"][F])) for F in FIELDS}))
        return s.signed(u, parcels)

    def signed(s, u, parcels):
        digests = [parcel_digest(s, "gift digest covers all fields", p["ct"], p["masked"]) for p in parcels]
        return dict(i=s.i, tuple=u, digests=digests, sig=s.net.sign(s.seed["sk"], "given", u, digests), parcels=parcels)


class Stop(Exception):
    """A play cannot go on."""


def must(x):
    if x is None: raise Stop
    return x


class World:
    """A committee with a dealt key, and the coordinator. All that passes through send is seen."""

    def __init__(w, net, T=3, f=1, N=4, bad=(4,), deal=True, copy={}):
        w.net, w.labels = net, 0
        net.true, net.false_table, net.bodies = {}, False, {}
        net.body = lambda table, *lab: net.show(net.stream(H("hidden", table), 1, lab)[0] - sum(net.true[table][k] * num("nonce", table, *lab, k) for k in range(K))) if table in net.true else Lin(num(table, lab))
        w.hosts = w.new(N, bad)
        w.record, w.key = w.make(w.hosts, None, T, f, copy), {F: net.secret(K + (F == "q")) for F in FIELDS}
        net.of_field = {F: [next(iter(x.c)) for x in w.key[F]] for F in FIELDS}
        w.table = net.rng.bytes(16)
        net.true[w.table] = w.key["q"]
        for h in w.hosts.values(): h.dealer = "dealer"
        if deal: w.name = w.deal()["name"]

    def new(w, N, bad): return {i: Host(w.net, (w.labels, i), i in bad) for i in range(1, N + 1)}
    def make(w, hosts, old, T, f, copy={}):
        """A record. copy maps a place to the place whose link key it lists, or to a key of another record."""
        w.labels += 1
        r = dict(label=w.labels, old=old, T=T, f=f, vks=[h.identity(w.labels) for h in hosts.values()])
        links = {i: h.link(r) for i, h in hosts.items()}
        for i, j in copy.items(): links[i] = hosts[i].link(r, (None, links[j][0] if j in links else j))
        r.update(eks=[links[i][0] for i in hosts], sigs=[links[i][1] for i in hosts])
        for h in hosts.values(): h.records[w.labels] = r
        return r

    def deal(w, dealer="dealer", key=None, record=None, to=None, seed=None, table=None, spoil=None, **more):
        r, key, seed, table = record or w.record, key or w.key, seed or w.net.rng.bytes(32), table or w.table
        cf = {F: [key[F]] + [w.net.stream(seed, len(key[F]), F, k) for k in range(r["f"])] for F in FIELDS}
        x = {i: dict(record=r, pk=b"pk", t=b"t", table=H("table", table), tuple=None, pts={F: sum(c * i ** k for k, c in enumerate(cf[F])) for F in FIELDS}, salt=w.net.rng.bytes(32)) for i in range(1, len(r["vks"]) + 1)}
        entries = [entry(base_of(x[i]), x[i], i, x[i]["salt"]) for i in x]
        for i in to or x:
            if w.hosts[i].corrupt: w.net.show(x[i]["pts"])
            m = dict(dealer=dealer, label=w.record["label"], pk=b"pk", t=b"t", hash=x[i]["table"], pts=x[i]["pts"], salt=x[i]["salt"], entries=entries, table=table, **more)
            out = w.hosts[i].take_deal(**(spoil(i, m) if spoil else m))
        return dict(name=name_of(base_of(x[1]), entries), x=x, entries=entries, out=out)

    def send(w, party, name, /, **msg):
        w.net.show(msg)
        return w.net.show(getattr(party, name)(**msg))
    def task(w, kind="sign", approve=True, new=None, hosts=None, **more):
        t = dict(dict(kind=kind, record=w.record, name=w.name, pk=b"pk", nb=1) if kind == "sign" else dict(kind=kind, record=w.record, name=w.name, pk=b"pk", t=b"t", table=H("table", w.table), new=new), **more)
        for h in [*w.hosts.values(), *(hosts or {}).values()] if approve else (): h.tasks.append(t)
        return t
    def move(w, T=3, f=1, N=4, bad=(4,), old=None, copy={}, **more):
        hosts = w.new(N, bad)
        return hosts, w.task("move", new=w.make(hosts, old or (w.name, digest(w.record)), T, f, copy), hosts=hosts, **more)
    def approve(w, msg, ctx=b"", who=None, D=None):
        """The word of callers, for the members D or else those of the newest batch."""
        for h in (w.hosts[i] for i in who or w.hosts): h.messages.add((w.name, tuple(D or h.procs and h.procs[-1].D or [0]), ctx, msg))
    def signed(w, msg, ctx=b"", who=(1, 2), ask=(1, 2, 4)):
        """Callers of who approve, and the parties of ask are asked to sign an approval."""
        for i in who: w.hosts[i].messages.add((w.name, None, ctx, msg))
        return [a for a in (w.send(w.hosts[i], "approve", name=w.name, ctx=ctx, msg=msg) for i in ask) if a]
    def holds(w, hosts, f, count):
        """True if count honest hosts hold true shares under one name."""
        by = {}
        for h in hosts.values():
            for d in h.seeds.values():
                if d["share"] and d["share"]["entries"] and not h.corrupt: by.setdefault(d["name"], []).append((d["share"]["i"], np.concatenate([d["share"]["pts"][F] for F in FIELDS])))
        key = np.concatenate([w.key[F] for F in FIELDS])
        return any(len(p) >= count and decode(p + [(0, key)], f, len(p) + 1) for p in by.values())


class Batch:
    """The coordinator of one batch. Each step has an honest default."""

    def __init__(b, w, task, M=None, hosts=None, hellos=None, objections=(), start=True):
        b.w, b.task, b.hosts = w, task, hosts or w.hosts
        b.M = M or list(b.hosts)[:task["record"]["T"] + task["record"]["f"]]
        b.p, b.hellos, b.dealt, b.last, b.entries, b.acks = {}, dict(hellos or {}), {}, {}, [], []
        for i in dict.fromkeys(b.M):
            if i in b.hosts: b.greet(i, i not in b.hellos)
        for i in b.p if start else (): b.start(i, objections)
    def greet(b, i, listed=True):
        h = must(b.w.send(b.hosts[i], "hello", task=b.task))
        b.p[i] = b.hosts[i].procs[-1]
        if listed: b.hellos[i] = h
    def start(b, i, objections=()): b.dealt[i] = must(b.w.send(b.p[i], "start", M=b.M, hellos=[b.hellos[l] for l in b.M], objections=list(objections)))
    def cheat(b, i, **how): b.dealt[i] = b.w.net.show(b.p[i].deal(**how))
    def ask(b, l, name, **msg):
        out = b.w.send(b.p[l], name, **msg)
        if out is not None: b.last[l] = out
        return out
    def test(b, D=None, to=None):
        D = D or b.M
        for l in to or D:
            b.ask(l, "test", D=D, headers={i: dict(header=b.dealt[i]["header"], sig=b.dealt[i]["sig"]) for i in D}, parcels={i: b.dealt[i]["parcels"][l] for i in D if i != l})
        return b
    def tags(b, l, said, who=None): return [(i, "t", m["tags"][l]) for i, m in said.items() if i != l and "tags" in m and l in m["tags"] and (who is None or i in who)]
    def round(b, name, to=None, who=None, said=None, **more):
        """Hands each party of to the tags that the parties of who have just sent."""
        said = said or dict(b.last)
        return {l: b.ask(l, name, tags=b.tags(l, said, who), **more) for l in to or said}
    def lock(b, to=None, D=None, **more):
        b.test(D)
        b.echoes = dict(b.last)
        b.round("echoed", to, **more)
        return b
    def step(b, to=None):
        """One honest round among the parties of to. Gives False if nobody moved."""
        said, moved = {i: m for i, m in b.last.items() if "name" in m and (to is None or i in to)}, False
        for l in said:
            p, mates = b.p[l], {i: m for i, m in said.items() if m["name"] == said[l]["name"]}
            if p.call and p.call[0] == "agree": moved |= b.ask(l, "passed", tags=b.tags(l, mates)) is not None
            elif p.call and p.call[0] == "open":
                fit = decode([(i, m["body"]) for i, m in mates.items()], p.f, 2 * p.f + 1)
                if fit:
                    base = [i for i in mates if i != l and same(at(*fit, i), mates[i]["body"])][:p.f]
                    moved |= b.ask(l, "take", senders=base, vectors=[mates[i]["body"] for i in base], tags=b.tags(l, mates)) is not None
        return moved
    def run(b, to=None, until=None):
        while not any(m.get("name") == until for i, m in b.last.items() if until and (to is None or i in to)) and b.step(to): pass
        return b
    def sign(b, msg, to=None, ctx=b"", until=None, **more):
        for l in to or b.p: b.ask(l, "sign", ctx=ctx, msg=msg, **more)
        return b.run(to, until)
    def vote(b, who):
        for i in who: b.ask(i, "vote")
        return {i: b.last[i] for i in who}
    def gifts(b, j, who=None): return [dict(i=m["i"], tuple=m["tuple"], digests=m["digests"], sig=m["sig"], **m["parcels"][j - 1]) for i, m in b.last.items() if "parcels" in m and (who is None or i in who)]
    def hand(b, hosts, to=None, who=None, **more): return {j: b.w.send(hosts[j], "take_gifts", task=b.task, gifts=b.gifts(j, who), **dict(dict(table=b.w.table), **more)) for j in to or hosts}
    def settle(b, hosts):
        """Entries, list and acknowledgements."""
        e = [must(b.w.send(h, "send_entry", record=b.task["new"])) for h in hosts.values()]
        b.entries, b.sigs = [x["entry"] for x in e], [x["sig"] for x in e]
        b.acks = [must(b.w.send(h, "take_list", record=b.task["new"], entries=b.entries, sigs=b.sigs))["ack"] for h in hosts.values()]
        b.name = name_of(H("moved", b.gifts(1)[0]["tuple"]), b.entries)
        return b
    def erase(b, who=None, **more): return [b.w.send(b.hosts[i], "erase", **dict(dict(task=b.task, given=b.gifts(1), entries=b.entries, acks=b.acks), **more)) for i in who or b.hosts]
    def forgery(b, i, msg, ctx=b""):
        """True if member i holds a signature on a pair that fewer than T - f honest callers approved for the name of this batch, for its members or for a signed approval."""
        p = b.p[i]
        words = [(p.task["name"], D, ctx, msg) for D in (None, tuple(p.D or ()))]
        return b.signed(i, msg, ctx) and sum(not h.corrupt and any(x in h.messages for x in words) for h in b.hosts.values()) < p.T - p.f
    def signed(b, i, msg, ctx=b""):
        """True if member i holds a signature on this message: z less c s and the second half of the nonce give w."""
        outs = {l: p.out for l, p in b.p.items() if p.out}
        for a, o in enumerate(b.p[i].out):
            xs = [l for l in outs if len(outs[l]) > a][:b.p[i].f + 1]
            if o["mu"] == H("mu", b"pk", formed(ctx, msg)) and o["z"] - b.w.key["q"][K] * o["c"] + at(xs, [outs[l][a]["rest"] for l in xs], 0) == o["w"]: return True
        return False
