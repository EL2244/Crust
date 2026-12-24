"""Plays of cheaters against an honest coordinator and a judge (Tables D and E), for tables_robust_inputs.py. A move works if an honest holder is named or late, or a lie ends with no event."""
from _robust_inputs_lists import *


def honest(net, lie=None, bend=None, who=(1,), record=True, **k):
    g = group(net, corrupt=False, **k)
    for c in who:
        g.P[c].lie = lie and (lambda st, j, x, ctx: lie(g, st, j, x, ctx) if x is not None or st == "complain" else x)
        g.P[c].bend = bend or g.P[c].bend
    return g if not record or g.records() else None


def at(step, fn): return lambda g, st, j, x, ctx: fn(g, j, x, ctx) if st == step else x
def both(*lies): return lambda g, st, j, x, ctx: functools.reduce(lambda y, h: h(g, st, j, y, ctx), lies, x)
def put(step, field, fn): return at(step, lambda g, j, x, ctx: dict(x, **{field: fn(x[field])}) if isinstance(x, dict) and field in x else x)
def toward(use, l, part=0): return lambda label, peer, k: H(k, "other") if label[0] == use and peer == l and label[2] == (part or label[2]) else k
def framed(g): return not g.named | g.late <= set(g.C)


def batch(net, lie=None, bend=None, **k):
    """One batch. The move works if no cheater is named or late, or an honest holder is."""
    g = honest(net, lie, bend, **k)
    if g is None:
        return False
    out = g.prepare()
    return framed(g) or (not out.who if isinstance(out, Event) else True)


def lists(net, lie, bits=(1,), bend=None, **k):
    """One list. The move works if it ends with no signature and no event, or an honest holder is named or late."""
    g = honest(net, lie, bend, **k)
    sig = g.sign(b"m", bits, 1)
    return framed(g) or not sig and not any(e.who for e in g.events)


def false_mark(g, j, x, m, signed=True):
    k = H(subkey(g.net, g.P[j].runs[m["su"]]["k"][m["l"]], m["su"], j, m["l"], m["label"]), "other")
    y = mark(g.net, m["su"], j, m["l"], m["label"], k)
    return y, g.P[j].sign("mark", m["su"], *claim(g.net, m["l"], m["label"], y)) if signed else b""


FAIL = put("noted", "blind", plus)


def moved(g, j, x, c): return dict(point=plus(x["point"]), macs=g.P[j].macs(g.P[j].batches[c["rid"]], "last", plus(x["point"])))


def whine(g, st, j, x, m):
    """A cheater stops and complains. It shows false subkeys toward the honest holders, and the true one toward the other cheater."""
    if st != "complain":
        return None if st == "dealt" else x
    p = g.P[j]
    b = p.batches[m["rid"]]
    return "join", {l: b"k" if l in g.good else p.subs(b, p.maclabel(b, "join", l, j), [l])[l] for l in b["L"] if l != j}


def bad_mu(net):
    """A dealer lists false values for the mask of one attempt of two. They can pass only if the audit falls on the other, so the move has eight tries."""
    for _ in range(8):
        did = []
        g = honest(net, put("join", "lists", lambda x: {k: y + (k[0][:2] == ("mu", 1) and not did.append(1)) for k, y in x.items()}))
        while not did:
            out = g.prepare()
        if not isinstance(out, Event):
            return True


def unaudited(net):
    """False noise on one attempt of two, over twelve lists. The move works if none signs and no event comes."""
    g = honest(net, at("noted", reform("noise", [1])))
    return not g.sign(b"m", (1,) * 12, 12) and not any(e.who for e in g.events)


def own_print(net):
    """A cheater signs the print of another key toward an honest holder, and uses this key."""
    g = honest(net, FAIL, record=False)
    run, su = g.P[1].runs[g.runs[0]], g.runs[0]
    true, run["k"][3] = run["k"][3], b"another key"
    run["prints"][0][3] = fingerprint(su, 1, 3, b"another key")
    run["prints"] = run["prints"][0], g.P[1].sign("prints", su, run["prints"][0])
    g.P[1].bend = lambda label, l, k: subkey(net, true, su, 1, 3, label) if l == 3 and label[0] == "mac" else k
    return g.records() and isinstance(g.prepare(), Event) and framed(g)


def claims(net, how):
    """A cheater shows another key for claims, or an unsigned vector of prints, and then a false mark."""
    g = honest(net, both(FAIL, at("g1", false_mark), at("g2", lambda *a: None)), toward("x", 7), record=False)
    p, su = g.P[1], g.runs[0]
    p.sk, p.vk = net.pair("sig") if how == "key" else (p.sk, p.vk)
    p.runs[su]["prints"] = p.runs[su]["prints"][0], p.sign("prints", su, p.runs[su]["prints"][0]) if how == "key" else b""
    return g.records() and isinstance(g.prepare(), Event) and framed(g)


def intruder(net, how):
    """Beside an honest coordinator a cheater sends a request of its own to an honest holder."""
    if how == "open":
        g = honest(net, at("noted", lambda g, j, x, c: g.P[5].recv("cheater", "open", dict(rid=c["rid"])) and x or x))
        g.prepare()
    else:
        msg = lambda v: dict(items=[v["att"], v["kit"]]) if how == "spend" else dict(d1=v["d1"], star=[Lin(1)])
        g = honest(net, at("list", lambda g, j, x, v: g.P[5].recv("cheater", how, msg(v)) and x or x))
        g.sign(b"m", (1,), 1)
    return framed(g)


def closed(net, lie):
    """A lie in a batch of turns that takes no complaint and no opening."""
    g = honest(net, lie)
    g.prepare("turns")
    return framed(g)


def true_none(net):
    g = honest(net, who=(), none=256)
    g.sign(b"m", (1,), 1)
    return framed(g)


def reform(how, only=None):
    """The cheater forms its Commit, leaf and root on false noise, on a noise key of its choice, or on a false point."""
    def lie(g, j, x, c):
        p, A = g.P[j], g.A
        b = p.batches[c["rid"]]
        if "commit" not in b:
            return x
        for a in only or range(b["count"]):
            if how == "eta":
                b["eta"][a] = p.fresh()
            if how == "x":
                b["w"]["x", a] = plus(b["w"]["x", a])
            y = A.commit(j, b, a, A.bare(b, a), p.seed(b, a, j, b["eta"][a]), b["term"][a])
            b["commit"][a] = b["commit"][a][0], plus(y, how == "noise")
            b["leaf"][a] = H("leaf", b["rid"], a, j, b["commit"][a][0], A.enc(b["commit"][a][1]))
        return dict(x, root=H(b["leaf"]))
    return lie


def audited(net, how, views=False):
    g = honest(net, at("noted", reform(how)))
    c = g.start()
    try:
        return g.go(c, "audit")
    except Event:
        return views and (g.views(c) or framed(g))


def first_only(step, fn):
    seen = []
    return at(step, lambda g, j, x, c: x if seen or seen.append(1) else fn(x))


def shift(g, zeros, j, n=1): return lag(tuple(zeros) + (0,), j)[-1] * n
def concert(field, zeros): return lambda g, j, x, c: dict(x, **{field: [y + shift(g, zeros, j) for y in x[field]]})
def rush(g, j, x, v): return dict(x, sums=[plus(y) for y in x["sums"]], refusal=g.A.neg("", g.A.flat(g.A.add("", [y["refusal"] for l, y in g.seen.items() if y]))))


def fitted(g, j, x, v):
    """Two cheaters answer Number last. The first shifts the sum for holder 3, and both fit their wraps to the three points that the sums then unlock."""
    A, d, p = g.A, g.code.d2(v), g.P[2]
    w = dict(p.lists[v["d1"]], star=v["star"], pick=v["pick"], sub={})
    x = dict(x, sums=[plus(y) if l == 3 else y for l, y in zip(v["S"], x["sums"])]) if j == 1 else x
    seen = {**g.seen, 2: p.m2(w, w["a"]["coin"], w["a"]["blind"], p.point(w), p.own(w, "wrap", d)), j: x}
    keys = g.keys(seen, v["S"])
    pts = g.unlock(v, "wrap", d, {l: seen[l] for l in (3, 4, 5)}, keys)
    return dict(x, wrap=A.wrap("N", A.flat(A.at("", pts, j)), keys[j], "wrap", d, j))


def no_candidate(net):
    """Outside the model: one honest witness is silent beside false points of the response."""
    g = honest(net, put("release", "lock", plus), who=(1, 2))
    g.P[7].lie = lambda st, j, x, c: None if st == "z_2" else x
    g.sign(b"m", (1,), 1)
    return not g.named <= set(g.C)


# ---- certificates
def judged(net, kind, how):
    g = group(net, more=int(how == "strangers"))
    J, su, h, c, A = Judge(net, g.A, g), g.runs[0], g.good[0], 1, g.A
    vks, forge = {j: p.vk for j, p in g.P.items()}, lambda j, tag, su, as_, *m: net.sign(g.P[j].sk, *text(net, tag, su, as_, *m))
    if kind == "gate":
        key, prints, (m, sig), more = g.P[c].runs[su]["k"][h], {j: g.P[j].prints(su=su) for j in (h, c)}, g.P[h].g1(su=su, l=c, label=LABEL), {}
        if how in ("print", "key"):
            key = b"another key"
            prints[c] = {h: fingerprint(su, c, h, key)}, forge(c, "prints", su, c, {h: fingerprint(su, c, h, key)})
        if how == "peer":
            (m, sig), more = g.P[h].g1(su=su, l=2, label=LABEL), dict(peer=2)
        if how == "run":
            run = g.deal_run(list(g.P))
            J.runs[run], (m, sig), more = g.hashes[run], g.P[h].g1(su=run, l=c, label=LABEL), dict(run=run)
        if how in ("unsigned", "vk"):
            m, sig = b"m", forge(c, "mark", su, h, *claim(net, c, LABEL, b"m"))
            if how == "vk":
                vks[h], prints[h] = vks[c], (prints[h][0], forge(c, "prints", su, h, prints[h][0]))
        if how == "self":
            c, prints = h, {h: prints[h]}
        return J.gate(su=su, who=h, other=c, vks=vks, prints=prints, key=key, label=LABEL, m=m, sig=sig, **more) == h
    if kind == "replay":
        more = {}
        if how in ("pk", "kid"):
            g.A.none = 128
            v = next(v for v in (g.coin(v, A.flat(A.add("", g.listing(v).values()))) for v in (g.view(g.item("attempt"), g.item("kit"), g.C + g.good[:3], b"m") for _ in range(20))) if v["pick"])
            each(g, "number", v["S"], d1=v["d1"], star=v["star"]), burn(g, v, 2, g.good)
            name, more = v["d1"], dict(pk=next(x for x in (bytes([i]) for i in range(99)) if not A.pick(x, v["mu"], v["w"], v["star"], v["d1"])))
            if how == "kid":      # the judge of another key
                J.kid, J.pk = b"other", more.pop("pk")
        else:
            b = upto(g, "noted", kid=g.kid, **(dict(shown=dict(a={l: b"k" for l in range(1, 8) if l != h})) if how == "shown" else {}))
            if not b:
                return False
            name = b["rid"]
            how in ("closed", "shown") or opens(g, b)
        x = g.P[h].view(name=name)
        if how == "closed":
            return any(J.replay(who=j, vk=vks[j], **y) == j for j, y in each(g, "view", g.good, name=name).items()) or net.fixes()
        if x is None:
            return False
        if how in ("hash", "keys"):
            x["pre"]["sent"][-1]["blind"] = plus(x["pre"]["sent"][-1]["blind"]) if how == "hash" else x["pre"]["sent"][-1]["blind"]
            x = dict(x, sig=g.P[h].view(name=name, hash=H(A.enc(x["pre"])))["sig"])
            how == "keys" and x["pre"]["keys"]["a"].pop(c)
        more.update(dict(prof=dict(g.prof, T=4)) if how == "program" else {})
        return J.replay(who=h, vk=vks[h], **x, **more) == h
    if how in ("steps", "Z"):
        v = signs(g)
        burn(g, v, 3, g.good), second(g, v, cells(g, v, 0), g.good)
        name, step_ = v["d1"], "Z"
    else:
        if how == "kid":      # a second key on this run
            for j, x in A.keygen()[1].items():
                g.P[j].hold(b"other", b"pk", x), g.P[j].admit(b"other", su)
        b = upto(g, "diff", kid=b"other" if how == "kid" else g.kid)
        each(g, "diff", g.good, rid=b["rid"])
        name, step_ = b["rid"], "diff"
    got = each(g, "vouch", g.good, name=name, at=step_)
    if len(got) < 5:
        return False
    item = lambda j, i=0: (su, j, vks[j], got[j]["leaves"], got[j]["sig"], i)
    leaf = got[h]["leaves"][0]
    point = lambda j, i=0: [Lin(got[j]["leaves"][i][3][0])]

    def fake(j, through, as_=None, run=su):
        """A leaf of j on the polynomial through these points."""
        leaves = [leaf[:3] + (A.enc(A.at("", through, as_ or j)),) + leaf[4:]]
        return run, as_ or j, vks[j], leaves, forge(j, "point", run, as_ or j, root(run, as_ or j, leaves)), 0
    off = {4: point(4), 5: point(5), 0: [Lin(1)]}
    if how == "root":
        leaves = [leaf[:3] + ([1],) + leaf[4:]]
        items = [item(j) for j in g.good[1:]] + [fake(1, {j: point(j) for j in (4, 5, 6)}), (su, h, vks[h], leaves, g.P[h].vouch(name=name, at=step_, root=root(su, h, leaves))["sig"], 0)]
        return J.point(items=items) == h
    if how == "digest":
        b2 = upto(g, "diff")
        each(g, "diff", g.good, rid=b2["rid"])
        got[h] = g.P[h].vouch(name=b2["rid"], at="diff")
    three = {j: point(j) for j in (4, 5, 6)}
    items = dict(strangers=lambda: [item(4), item(5), fake(1, off), fake(2, off), fake(8, off)], repeat=lambda: [item(4), item(5), fake(1, off), fake(2, off), fake(2, off)], few=lambda: [item(4), item(5), fake(1, off), fake(2, off)],
                 degree=lambda: [item(4), fake(1, {4: point(4), 0: [Lin(1)]}), fake(2, {4: point(4), 0: [Lin(1)]})], unfit=lambda: [fake(1, off), item(4), item(5), item(6), item(7)],
                 run=lambda: [item(4), item(5), fake(1, off), fake(2, off), fake(1, off, 6, b"a run of the cheaters")]).get(how, lambda: [item(4), item(5), item(6), fake(1, three), fake(2, three)])()
    return J.point(items=items + [item(h, how == "wire")], **(dict(f=1) if how == "degree" else {})) == h


def blamed_w(net):
    """A second w* follows (D2). The signed view holds it, and the replay of the judge picks on it."""
    g = group(net)
    J, h, A = Judge(net, g.A, g), g.good[0], g.A
    v = g.view(g.item("attempt"), g.item("kit"), g.C + g.good[:3], b"m")
    v = g.coin(v, A.flat(A.add("", g.listing(v).values())))
    each(g, "number", v["S"], d1=v["d1"], star=v["star"]), burn(g, v, 2, g.good), each(g, "take_w", [h], item=v["att"], w=b"another w")
    x = g.P[h].view(name=v["d1"])
    return x is not None and J.replay(who=h, vk=g.P[h].vk, **x) == h


def certified(net, kind):
    """A true certificate names a cheater."""
    g = honest(net, put("dealt", "terms", plus) if kind == "replay" else None, more=0)
    J, su, vks = Judge(net, g.A, g), g.runs[0], {j: p.vk for j, p in g.P.items()}
    if kind == "gate":
        m, sig = false_mark(g, 1, 0, dict(su=su, l=3, label=LABEL))
        return J.gate(su=su, who=1, other=3, vks=vks, prints={j: g.P[j].prints(su=su) for j in (1, 3)}, key=g.P[3].g2(su=su, l=1, label=LABEL, vk=vks[1], m=m, sig=sig), label=LABEL, m=m, sig=sig) == 1
    if kind == "replay":
        g.prepare()
        out = {}
        for j, p in g.P.items():
            x = p.view(name=next(iter(p.batches)))
            if j == 1:
                x["pre"]["sent"][1]["terms"] = plus(x["pre"]["sent"][1]["terms"])
                x["sig"] = p.sign("view", su, H(g.A.enc(x["pre"])))
            out[j] = J.replay(who=j, vk=vks[j], **x)
        return g.named == {1} and [j for j in out if out[j]] == [1]
    c = g.start()
    g.go(c, "diff"), each(g, "diff", c["L"], rid=c["rid"])
    g.P[1].batches[c["rid"]]["bare", "diff"] = c["check"], plus(c["asked"][1])
    got = each(g, "vouch", c["L"], name=c["rid"], at="diff")
    return J.point(items=[(su, j, vks[j], got[j]["leaves"], got[j]["sig"], 0) for j in (3, 4, 5, 6, 7, 1)]) == 1
