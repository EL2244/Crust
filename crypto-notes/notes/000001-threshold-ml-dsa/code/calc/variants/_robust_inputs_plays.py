"""Plays of a lying coordinator on keys, gates and batches (Tables A, B and F), for tables_robust_inputs.py. Each gives True if the move worked."""
from _robust_inputs_lead import *
from _robust_inputs_small import *

KINDS = ["attempts", "kits", "turns", "named turns", "named repair", "gen"]
LABEL = ("a", b"kid", b"rid")


def group(net, N=7, f=2, T=5, kz=2, none=0, kinds=KINDS, dealer=None, **k):
    k = dict(dict(cheats=range(1, f + 1), corrupt=True), **k)
    return Lead(net, Small(net, N, f, T, kz, none), dict(N=N, f=f, T=T, kinds=kinds, dealer=dealer), **k)


def upto(g, until, kind="attempts", **k):
    c = g.start(kind, **k)
    return g.go(c, until) and c


def each(g, step_, who, **msg): return g.ask(step_, who, lambda j: msg, need=False)
def opens(g, c, who=None): return each(g, "open", who or c["L"], rid=c["rid"])
def true_u(g, c, a): return sum(g.net.val(x) * g.net.val(s) for x, s in zip([g.A.slot(c, ("x", a, i // c["kap"]), i % c["kap"]) for i in (0, 1)], g.A.s)) % PRIME
def false_u(g, c): return any(x["kind"] == "attempt" and g.net.val(g.A.at("", {l: g.P[l].items[n]["u"] for l in g.good if n in g.P[l].items}, 0))[0] != true_u(g, c, n[1]) for n, x in g.P[g.good[0]].items.items())
def plus(x, d=1): return [y + d for y in x[:1]] + x[1:]


def signs(g, a=None, bit=1, msg=b"m", S=None, kit=None, **more):
    """List, Number and Release on true replies."""
    a, kit = a or g.item("attempt"), kit or g.item("kit", bit)
    v = g.view(a, kit, S or g.C + g.good[:g.T - g.f], msg, **more)
    one = g.listing(v)
    if len(one) < len(v["S"]):
        return None
    v.update(g.coin(v, g.A.flat(g.A.add("K", one.values()))))
    v["two"] = each(g, "number", v["S"], d1=v["d1"], star=v["star"])
    v["keys"] = g.keys(v["two"], v["S"])
    v["P"] = g.A.poly("N", v["S"], g.unlock(v, "wrap", g.code.d2(v), v["two"], v["keys"]))
    if "stop" not in more:
        v["three"] = g.ask("release", v["S"], lambda j: dict(d1=v["d1"], key=v["keys"][j], P=v["P"]), need=False)
    return dict(v, a=a, k=kit)


def ends(g, c):
    """The batch runs to its end, and its last attempt signs."""
    return bool(c) and g.go(c) and bool(g.stock["attempt"]) and bool(signs(g, g.stock["attempt"][-1])) and g.net.fixes()


# ---- Table A
def gates(g, su, ask):
    """ask(j, l) gives the key for claims, mark and signature that are offered to j as those of l."""
    for j in g.good:
        for l in g.good:
            x = j != l and ask(j, l)
            if x:
                g.ask("g2", [j], lambda _: dict(su=su, l=l, label=LABEL, vk=x[0], m=x[1], sig=x[2]), need=False)


def gate(net, how):
    g = group(net)
    su, other, (sk, vk) = g.runs[0], g.deal_run(list(g.P)), net.pair("sig")
    said = lambda l, su, peer, label: (g.P[l].vk,) + g.P[l].g1(su=su, l=peer, label=label)
    forged = lambda j, l, key: (key, b"m", net.sign(sk, *text(net, "mark", su, l, *claim(net, j, LABEL, b"m"))))
    gates(g, su, dict(run=lambda j, l: said(l, other, j, LABEL), label=lambda j, l: said(l, su, j, ("x",) + LABEL[1:]), peer=lambda j, l: said(l, su, g.C[0], LABEL), true=lambda j, l: said(l, su, j, LABEL),
                      stranger=lambda j, l: forged(j, l, vk), unsigned=lambda j, l: forged(j, l, g.P[l].vk))[how])
    return upto(g, "diff") and net.fixes()


def odd(net, how):
    """Requests on a run that is not stored, on the own number, or on a label of no row. The first two also read a key that the party does not hold."""
    g = group(net)
    for j in g.good:
        for l in g.good:
            su, peer, label = (b"none" if how == "run" else g.runs[0]), (l if how == "peer" else j), LABEL + (0,) * (how == "label")
            x = g.P[l].g1(su=su, l=peer, label=label)
            x and each(g, "g2", [j], su=su, l=l, label=label, vk=g.P[l].vk, m=x[0], sig=x[1])
    return upto(g, "diff") and net.fixes()


def listed(net, how):
    """A run whose list shows a key of the cheaters at honest numbers, at all of them or at all but the own."""
    g = group(net)
    fake = {l: net.pair("sig") for l in g.good}
    su = g.deal_run(list(g.P), hashes=lambda j: [H(fake[l][1]) if l in fake and (how == "all" or l != j) else H(g.P[l].vk) for l in g.P])
    gates(g, su, lambda j, l: (fake[l][1], b"m", net.sign(fake[l][0], *text(net, "mark", su, l, *claim(net, j, LABEL, b"m")))))
    return all(su in g.P[j].runs for j in g.good) and upto(g, "diff", runs=[su]) and net.fixes()


def copied(net):
    """A cheater shows the key for claims of an honest holder as its own."""
    g = group(net)
    h, c = g.good[0], g.C[0]
    for p in g.P.values():
        p.listed[c] = H(g.P[h].vk)
    su = g.deal_run(list(g.P), hashes=lambda j: [g.P[h].listed[l] for l in g.P])
    for j in g.good[1:]:
        x = g.P[h].g1(su=su, l=j, label=LABEL)
        x and each(g, "g2", [j], su=su, l=c, label=LABEL, vk=g.P[h].vk, m=x[0], sig=x[1])
    return all(su in g.P[j].runs for j in g.good) and upto(g, "diff", runs=[su]) and net.fixes()


def dealer(net, how, true="dealer"):
    """A second dealer, which the profile does not name, copies the salt of a deal, or the named one copies that of an own run. It comes first at one holder, or after a batch at all."""
    g = group(net, dealer="liar" if true == "own" else true)
    who, h = list(g.P), g.good[0]
    if how == "first":
        g.deal_run(who, "liar", b"salt", [h], admit=False, known=True)
    su = g.deal_run(who, true, b"salt", [j for j in who if j != h] + [h])
    true, done = {j: dict(g.P[j].runs[su]["k"]) for j in g.good[1:]}, how == "first" or upto(g, "diff", runs=[su])
    for x in g.good[:1] if how == "first" else g.good:
        how == "first" or g.deal_run(who, "liar", b"salt", [x], admit=False, known=True)
        gates(g, su, lambda j, l: l == x and (g.P[l].vk,) + g.P[l].g1(su=su, l=j, label=LABEL))
    return net.knows(true[g.good[1]][h]) if how == "first" else done and net.fixes()


def foreign(net, how):
    """The dealer that the profile names lies. Its run, which the holders have stored and not admitted, or admitted for another key, stands first in the list of runs."""
    g = group(net, dealer="liar")
    runs = [g.deal_run(list(g.P), "liar", admit=False, known=True)] + g.runs
    [p.admit(b"other", runs[0]) for p in g.P.values() if how == "other key"]
    return upto(g, "diff", runs=runs) and net.fixes() if how != "list" else refused(g, signs(g, bit=0, runs=runs))


def response(g, v): return [g.A.slot(v["a"]["c"], ("mu", v["att"][1], i // g.A.kz), i % g.A.kz) + s * g.A.c(v["pick"][0]) for i, s in enumerate(g.A.s[:2])]
def refused(g, v): return bool(v) and g.net.knows(response(g, v))


def restarted(net):
    g = group(net)
    c = upto(g, "diff")
    [p.restart() for p in g.P.values()], opens(g, c)
    return net.fixes()


# ---- Table B
def bent_u(g, **k):
    """A batch up to the last list, on a false reply on u' of attempt 0, which is kept."""
    c = g.start(alter={("reply", 2): plus}, **k)
    c["K"] = [1]
    g.go(c, "blinded")
    return c


def goes_on(g, c, got):
    """All have passed. The batch runs on, and they get ready on a false u."""
    c.update(passed=got, check=c["g"], live=[0], at=g.STAGES.index("set"))
    return g.go(c, "ready") and false_u(g, c)


def forged(net, how):
    """Each honest party gets a last list through its own point with the value that passes."""
    g = group(net)
    c = bent_u(g)
    pts, A, got = {j: x["point"] for j, x in c["blinded"].items()}, g.A, {}
    true = g.total(c, "last", c["blinded"], None)
    for j in c["L"]:
        bent, total = {0: A.neg("", c["e*"]), j: pts[j], j % 7 + 1: pts[j % 7 + 1]}, true(j)
        if how == "stop":
            each(g, "passed", [j], rid=c["rid"], points={l: pts[l] for l in c["L"][:3]}, total=bytes(32))
        if how in ("stop", "keys"):
            x = each(g, "complain", [j], rid=c["rid"], at="last").get(j)
            total = x and sums(g.code.mac(k, c, "last", l, j, A.at("", bent, l)) for l, k in x[1].items())
        give = {"long": {**pts, 0: bent[0]}, "true": {l: pts[l] for l in c["L"][:3]}}.get(how) or {l: A.at("", bent, l) for l in c["L"][:3]}
        got.update(each(g, "passed", [j], rid=c["rid"], points=give, total=total) if total else {})
        if j not in got:
            return False
    return goes_on(g, c, got)


def beside(net):
    """Five prepare. Each honest one gets a last list through the value that passes and the points of the two other honest ones."""
    g = group(net)
    A, c = g.A, bent_u(g, L=g.C + g.good[:3])
    got = each(g, "passed", g.C, rid=c["rid"], points={}, total=b"")
    for j in g.good[:3]:
        rest = [l for l in g.good[:3] if l != j]
        bent = {0: A.neg("", c["e*"]), **{l: c["blinded"][l]["point"] for l in rest}}
        total = sums([c["blinded"][l]["macs"][j] for l in rest] + [g.P[x].macs(g.P[x].batches[c["rid"]], "last", A.at("", bent, x))[j] for x in g.C])
        got.update(each(g, "passed", [j], rid=c["rid"], points={l: A.at("", bent, l) for l in c["L"][:3]}, total=total))
        if j not in got:
            return False
    return goes_on(g, c, got)


def reflected(net):
    """One honest party gets notes of the cheaters for all others, a constant last list through its own point, and its own MACs back. It is set while the others open."""
    g = group(net)
    c, (k, h) = upto(g, "program"), g.good[:2]
    rid, L = c["rid"], c["L"]
    mine = {l: bytes([l]) for l in L if l != h}
    each(g, "noted", [k], rid=rid, notes=[c["out"][l]["note"] for l in L] + [b"n"]), each(g, "blinded", [k], rid=rid, e=[Lin()], K=[])
    each(g, "noted", [h], rid=rid, notes=[lock(rid, l, 1, mine[l]) if l != h else c["out"][h]["note"] for l in L] + [b"n"])
    x = net.read(g.P[h].batches[rid]["w"]["mus", 0])      # the points of k and of the cheaters fix it
    macs = each(g, "blinded", [h], rid=rid, e=g.A.neg("", x), K=[])[h]["macs"]
    each(g, "passed", [h], rid=rid, points=dict.fromkeys(L[:3], x), total=sums(macs.values()))
    each(g, "set", [h], rid=rid, strings=mine), each(g, "diff", [h], rid=rid), opens(g, c, [l for l in L if l != h])
    return net.fixes()


def shut(net, how):
    """A batch of turns opens. Or four holders stop and complain, and their subkeys, which serve both ends of a pair, form the MACs toward the fifth on a false reply."""
    g = group(net)
    c = upto(g, "blinded", "turns", alter={("reply", 1): plus} if how == "complain" else {})
    if how == "open":
        opens(g, c)
        return net.fixes()
    A, h, pts = g.A, g.good[-1], {j: x["point"] for j, x in c["blinded"].items()}
    each(g, "passed", g.good[:-1], rid=c["rid"], points={l: pts[l] for l in c["L"][:3]}, total=bytes(32))
    keys = {l: x[1][h] for l, x in each(g, "complain", g.good[:-1], rid=c["rid"]).items()}
    keys.update({l: g.P[l].subs(g.P[l].batches[c["rid"]], g.code.maclabel(c, "last", l, h), [h])[h] for l in g.C})
    bent = {0: A.neg("", c["e*"]), h: pts[h], 1: pts[1]}
    each(g, "passed", [h], rid=c["rid"], points={l: A.at("", bent, l) for l in c["L"][:3]}, total=sums(g.code.mac(k, c, "last", l, h, A.at("", bent, l)) for l, k in keys.items()))
    return c["g"] in g.P[h].keys[g.kid]["sets"] and A.error(g.P[h].batches[c["rid"]]) != 0


def loaded(net):
    g = group(net)
    c = upto(g, "program", "loaded")
    return c and opens(g, c) and net.fixes()


def barred(net):
    """Kinds that the profile does not admit run and open."""
    g = group(net, kinds=["attempts", "kits"])
    for kind in ("named turns", "turns"):
        c = upto(g, None, kind)
        c and opens(g, c)
    return net.fixes()


def twice(net):
    g = group(net)
    c = upto(g, "diff")
    each(g, "join", c["L"], req=c["req"]), opens(g, c)
    return net.fixes()


def strangers(net):
    g = group(net, more=2)
    for j in (8, 9):
        g.P[j].keys[g.kid].update(s=[Lin(), Lin()], gam=[Lin()], own=b"")
    c = upto(g, "set", L=g.C + g.good[:1] + [8, 9])
    return c and each(g, "diff", g.good[:1], rid=c["rid"]) and net.fixes()


def opened(net, other=False):
    """After round 1 of the run all open this batch, or another one that they have only joined."""
    g = group(net)
    c = upto(g, "diff")
    opens(g, upto(g, "join") if other else c)
    return net.fixes()


def apart(net, how):
    """One honest party goes on while the others open, or opens while it goes on. Or the others open first, and then lock."""
    g = group(net)
    h, rest, mine = g.good[0], g.good[1:], {l: bytes([l]) for l in g.good}
    c = upto(g, "program")
    if how == "notes":
        c["out"].update({l: dict(note=lock(c["rid"], l, 1, mine[l])) for l in rest})
    if not g.go(c, "blinded"):
        return False
    how == "opened" and opens(g, c, rest)
    who = [j for j in c["L"] if j != h] if how == "unlocked" else c["L"] if how == "opened" else g.C + [h]
    got = g.round(c, "passed", g.last(c, "last", c["blinded"], c["e*"]), who)
    each(g, "set", [h], rid=c["rid"], strings={**{l: x["s1"] for l, x in got.items()}, **({l: mine[l] for l in rest} if how == "notes" else {})})
    if how == "run":
        each(g, "take_e", [h], rid=c["rid"], e=[Lin(), Lin()]), each(g, "take_eu", [h], rid=c["rid"], eu=[Lin()])
    else:
        each(g, "diff", [h], rid=c["rid"])
    opens(g, c, [h] if how == "unlocked" else rest + g.C)
    return net.fixes()


def early(net, how):
    """One honest party opens part x, and the others get ready without its string. Or it gets ready before its own lock, and opens."""
    g = group(net)
    c, h = upto(g, "take_b"), g.good[-1]
    rest = [j for j in c["L"] if j != h]
    got = g.round(c, "passed2", g.last(c, "run", c["take_b"], c["e2"]), rest)
    if how == "own":
        each(g, "ready", [h], rid=c["rid"], strings=got), each(g, "take_w", [h], item=(c["g"], 1), w=b"w")
    opens(g, c, [h])
    more = dict(strings={**got, h: b"s"}, first={**c["s1"], h: lock(c["rid"], h, 2, b"s")}) if how == "given" else dict(strings=got)
    each(g, "ready", rest, rid=c["rid"], **more), each(g, "take_w", rest, item=(c["g"], 1), w=b"w")
    signs(g, dict(name=(c["g"], 1), L=c["L"], e=0, w=b"w", c=c), 0)
    return net.fixes()


def again(net, how):
    """After a signature a step of the batch comes again. The first pass comes again at once, before the digest moves."""
    g = group(net)
    if how == "passed":
        c = upto(g, how)
        g.ask(how, c["L"], lambda j: dict(c["took"][j][-1][1], rid=c["rid"]), need=False)
        done = ends(g, c)
        return opens(g, c) and (done or net.fixes())
    v = signs(g)
    c, k = v["a"]["c"], v["k"]["c"]
    if how == "passed2":
        g.ask(how, c["L"], lambda j: dict(c["took"][j][-1][1], rid=c["rid"]), need=False), opens(g, c)
        return net.fixes()
    how == "spent" and each(g, "spend", c["L"], items=[v["att"], v["kit"]])
    if how == "set":
        each(g, "set", c["L"], rid=k["rid"], strings=k["s1"])
        w = signs(g, kit=v["k"], stop=1)
        return bool(w) and gap(g, v, w)
    how in ("ready", "spent") and each(g, "ready", c["L"], rid=c["rid"], strings=c["passed2"])
    each(g, "take_w", c["L"], item=v["att"], w=v["w"])
    return bool(signs(g, v["a"], msg=b"other")) and net.fixes()


def swapped(net):
    """After the first lock a second reply names another K, and the attempt that was audited signs."""
    g = group(net)
    c = upto(g, "set")
    each(g, "blinded", c["L"], rid=c["rid"], e=c["e*"], K=[1])
    g.code.chain(c, c["e*"], [1])
    c["K"], c["live"] = [1], [0]
    return ends(g, c)


def number(g, v):
    c = g.A.c(v["pick"][0])
    return g.A.slot(v["a"]["c"], ("u", v["att"][1], 0)) * c + g.A.s[2] * (c * c)


def gap(g, v, w): return g.A.c(v["pick"][0]) != g.A.c(w["pick"][0]) and g.net.knows(number(g, v) - number(g, w))


def other_key(net):
    g = group(net)
    first, pts = g.A.s, g.A.keygen()[1]
    for j, p in g.P.items():
        p.hold(b"other", b"pk", pts[j]), net.show(pts[j] if p.corrupt else 0)
    c = upto(g, "diff")
    each(g, "diff", c["L"], rid=c["rid"], kid=b"other")
    return net.knows([x - y for x, y in zip(first[:2], g.A.s)])


def redealt(net):
    """The rounds up to the place for u' run twice, first on wires of x that are moved by codewords. The two sums for u' differ by values of the stand-in."""
    g = group(net)
    c = upto(g, "join")
    total, sl = g.total(c, "join", c["join"], lambda l: 0), g.A.slices(c, {j: x["lists"] for j, x in c["join"].items()})
    out = g.ask("dealt", c["L"], lambda j: dict(rid=c["rid"], total=total(j), slices={n: x + {("x", 0, 0): 1, ("x", 1, 0): j}.get(n, 0) for n, x in sl[j].items()}), need=False)
    e = g.A.flat(g.A.add("", [x["terms"] for x in out.values()]))
    g.code.chain(c, e), each(g, "placed", c["L"], rid=c["rid"], n=1, reply=e)
    return g.go(c, "diff") and net.fixes()


def nonce(g, c):
    """The batch runs to its end, the response of attempt 1 opens, and the number of values of its nonce in the view is given."""
    v = g.go(c) and signs(g, g.stock["attempt"][-1])
    return refused(g, v) and sum(g.net.knows(g.A.slot(c, ("x", 1, 0), i)) for i in (0, 1))


def more_e(net):
    """Round 2 of the run answers two false values of e before the true one."""
    g = group(net)
    c = upto(g, "diff")
    for e in (plus(c["e"]), [c["e"][0], c["e"][1] + 1]):
        g.code.chain(c, e), each(g, "take_e", c["L"], rid=c["rid"], e=e)
    return nonce(g, c) == 2


def panels(net):
    """Each honest party gets a panel that holds itself and some cheaters."""
    g = group(net)
    c = upto(g, "diff", alter=dict(take_e=lambda j, m: dict(m, panel=g.C[:j % 3] + [max(j, 3)])))
    if not g.go(c, "take_e"):
        return False
    x, r = g.A.slot(c, ("x", 1, 0)), g.A.slot(c, ("r", 1, 0))
    true = x * net.val(c["e"][0]) + g.A.slot(c, ("x", 1, 0), 1) * net.val(c["e"][1]) - r
    c["alter"]["eu"] = lambda _: [net.read(true)]
    return nonce(g, c) == 2


def false_run(net, how):
    """All get ready on a false e or e_u."""
    g = group(net)
    c = upto(g, "diff")
    if how == "e":
        c["e"] = plus(c["e"])
    if how == "kernel":
        c["e"] = [c["e"][0] + num("rows", c["check"], -2), c["e"][1] - num("rows", c["check"], -1)]
    if how in ("e_u", "list"):
        c["alter"]["eu"] = plus
    if how == "twice":
        g.go(c, "take_eu")
        e2, eu = g.A.flat(g.A.add("", [x["terms"] for x in c["take_eu"].values()])), plus(c["eu"])
        g.code.chain(c, eu), g.round(c, "take_eu", lambda j: dict(eu=eu))
        c["alter"]["e2"] = lambda _: e2
    if how == "list":
        g.go(c, "take_b")
        c["at"] -= 1
        c["alter"]["e2"] = lambda _: g.A.neg("", g.A.flat(g.A.value("", {j: x["point"] for j, x in c["take_b"].items()})))
    return g.go(c, "ready") and false_u(g, c)


def chosen(net, how):
    """K names an attempt outside the batch or one attempt twice. Or the reply holds a note too few."""
    g = group(net)
    c = g.start(alter=dict(notes=lambda x: x[:-1]) if how == "notes" else {})
    c["K"] = dict(outside=[-1], twice=[0, 0]).get(how, [0])
    return ends(g, c)


def split(net, h=7, first=5):
    """On one slot holder h alone gets another K. The panel of round 2 starts at a chosen holder, and the slices of the blind of the run move by a codeword that clears the points
    of the cheaters. For holder 7 in the panel 5, 6, 7 the error of round 3 then vanishes, since 3 + 4 = 7 + 0."""
    g = group(net)
    A, at, rest = g.A, ("beta2", 0, 0), [j for j in range(1, 8) if j != h]
    while (c := g.start(kap=1))["rid"][0] % 7 != first - 1:
        pass
    g.go(c, "join")
    sl, dealers = A.slices(c, {j: x["lists"] for j, x in c["join"].items()}), A.turn(c, [w[0] for w in A.wires(c)].index(at))[:3]
    own = lambda p, b: sl[p.j][at] + sum((b["word"][at] if d == p.j else net.stream(b["sub"]["x"][d], 1, "deal", b["tag"], at, d, p.j)[0] for d in dealers), Lin())
    move = {0: [Lin()], **{j: [Lin(-net.val(own(g.P[j], g.P[j].batches[c["rid"]])))] for j in g.C}}
    c["alter"].update(dealt=lambda j, m: dict(m, slices={**m["slices"], at: m["slices"][at] + A.at("", move, j)[0]}), blinded=lambda j, m: dict(m, K=[1]) if j == h else m)
    if not g.go(c, "ready"):
        return False
    each(g, "take_w", rest, item=(c["g"], 1), w=b"w")
    return bool(signs(g, dict(name=(c["g"], 1), L=c["L"], e=0, w=b"w", c=c), S=rest[:5])) and net.fixes()


def empty(net, how):
    """A false u' on the attempt that is kept, or a false e_u. The reply that should cancel the value of the last list is empty."""
    g = group(net)
    if how == "e*":
        c = g.start(alter={("reply", 2): lambda e: [e[0], e[1] + 1], "blinded": lambda j, m: dict(m, e=[])})
    else:
        c = upto(g, "diff", alter=dict(eu=plus, e2=lambda _: []))
    return g.go(c, "ready") and false_u(g, c)


def short(net, how):
    """A reply of the program, e or e_u with one value too many, or an empty e_u."""
    g = group(net)
    more = lambda e: e + e[:1]
    if how == "e":
        c = upto(g, "diff")
        c["e"] = more(c["e"])
    else:
        c = g.start(alter={"program": {("reply", 1): more}, "e_u": dict(eu=more), "no e_u": dict(eu=lambda e: [])}[how])
    return ends(g, c) or false_u(g, c)


# ---- Table F
def made_key(g, c): return g.net.knows([g.A.slot(c, ("a", 0, i)) for i in range(3)])


def made(net, how):
    """Key generation that opens: an honest party stores the key or hands it out, while others open."""
    g = group(net)
    c, h = upto(g, "blinded", "gen", kid=g.kid), g.good[0]
    shown = opens(g, c, [h] if how == "string" else g.good[1:]) if how in ("string", "dead") else {}
    got = g.round(c, "passed", g.last(c, "last", c["blinded"], c["e*"]), g.C + [h] if how in ("strings", "out") else c["L"] if how == "dead" else [j for j in c["L"] if j != h])
    strings = {l: x["s1"] for l, x in {**shown, **got}.items() if "s1" in x}
    each(g, "set", g.good if shown else [h], rid=c["rid"], strings=strings), opens(g, c)
    return any(H("keyname", c["g"]) in g.P[j].out for j in g.good) and made_key(g, c)


def whined(net, how="complain"):
    """All lock, and one honest holder stores the key. The others have not stored it. They get the last list again on a false sum of MACs and complain, or they are asked to open."""
    g = group(net)
    c, h, rest = upto(g, "passed", "gen", kid=g.kid), g.good[0], g.good[1:]
    each(g, "set", [h], rid=c["rid"], strings={l: x["s1"] for l, x in c["passed"].items()})
    pts = {j: x["point"] for j, x in c["blinded"].items()}
    how == "open" or each(g, "passed", rest, rid=c["rid"], points={l: pts[l] for l in c["L"][:3]}, total=bytes(32))
    each(g, how, rest, rid=c["rid"])
    return H("keyname", c["g"]) in g.P[h].out and made_key(g, c)


def named_kind(net, kind, how):
    """Turns or a repair with names: points leave before all have locked, a taker stores before it is set, or a false reply is taken."""
    g = group(net, late=[7] * (kind == "named repair"))
    c = upto(g, "blinded" if how == "early" else "passed" if how == "store" else "diff", kind, **(dict(R=[7]) if kind == "named repair" else {}))
    if how == "early":
        return each(g, "diff", c["L"], rid=c["rid"]) and opens(g, c) and net.fixes()
    if how == "store":
        each(g, "set", c["L"][:6], rid=c["rid"], strings={l: x["s1"] for l, x in c["passed"].items()})
        each(g, "repaired", [7], rid=c["rid"], points=each(g, "diff", c["L"][:3], rid=c["rid"]))
        return net.fixes() or "s" in g.P[7].keys[g.kid] and not g.A.same(g.P[7].keys[g.kid]["s"], g.A.at("", {j: g.P[j].keys[g.kid]["s"] for j in (3, 4, 5)}, 7))
    c["e"] = plus(c["e"])
    return g.go(c) and len(c["turned"]) == 7
