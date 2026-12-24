"""Plays for local_cores_inputs.py on keys, profiles and batches. A play gives True if the move worked."""
from _local_inputs_run import *


def bare(play):
    """The play with numbers only."""
    def run(net):
        net.sym = False
        return play(net)
    return run


def full(play):
    """The play at the size of ML-DSA-65."""
    def run(net):
        net.size, net.sym = Size(True), False
        return play(net)
    return run


def strangers(G, u, how):
    """Holder u runs pair keys with strangers, who stand at the numbers of the others. It gives the set-up."""
    them = {j: Signer(G.net, j, set(G.all) - {u}) for j in G.all if j != u} | {u: G.p[u]}
    other = {j: p.ek for j, p in them.items()}
    run = pairs(them, G.record if how == "keys" else other, {j: other for j in them}).get(u)
    return run and G.p[u].setup(other if how in ("list", "salt", "named") else G.record, run, b"x")


def alone(net, how):
    """One holder signs in a batch on a set-up that the adversary knows."""
    G = Group(net)
    u = G.good[0]
    su = strangers(G, u, how)
    if su and how in ("keys", "run", "named"):
        G.p[u].admit(G.kid, su, G.record)      # an own set-up, on the true list but for "named"
    return signs_alone(G, u, su, how == "salt")


def signs_alone(G, u, su, other_salt=False):
    G.approve(b"m")
    for _ in range(9 if su else 0):
        rid = G.batch(su=su, who=[u], salts={u: G.p[u].salt(kid=G.kid, su=G.su)} if other_salt else None, S=G.all) if other_salt or G.p[u].salt(kid=G.kid, su=su) else None
        if rid and (rid, 0) in G.p[u].atts:
            G.sign((rid, 0), who=[u], stop="open0")
    return G.net.key()


def unequal(net):
    G = Group(net, key=False)
    a, b = G.good[:2]
    got = pairs(G.p, G.record, change={(a, b): net.rng.bytes(32)})
    return bool(got[a] and got[b]) and G.p[a].runs[got[a]]["keys"][b] != G.p[b].runs[got[b]]["keys"][a]


def replayed_run(net):
    """Two runs on one list of salts. One honest holder stores the first, and another the second."""
    G, old = Group(net, key=False), {}
    a, b = G.good[:2]
    name = pairs(G.p, G.record, old=old, skip=set(G.all) - {a})[a]
    return pairs(G.p, G.record, old=old, skip=set(G.all) - {b}).get(b) == name and G.p[a].runs[name]["keys"][b] != G.p[b].runs[name]["keys"][a]


def answered_twice(net, late):
    """An honest holder also gets a false ciphertext for another, before or after the true list. The move works if the two store unequal keys."""
    G = Group(net, key=False)
    a, b = G.good[:2]
    salts = {j: p.hello(G.record) for j, p in G.p.items()}
    cts = {j: p.encaps(salts=salts) for j, p in G.p.items()}
    to = lambda j, sent: {l: m[j] for l, m in sent.items() if l != j}
    lie = lambda: G.p[b].confirm(cts=to(b, cts) | {a: net.encaps(G.p[b].ek, net.rng.bytes(32))[0]})
    first = late or lie()
    macs = {j: p.confirm(cts=to(j, cts)) for j, p in G.p.items()}
    if not macs[b] or late and not lie():
        return False
    got = {j: G.p[j].keep(macs=to(j, macs)) for j in (a, b)}
    return bool(got[a] and got[b]) and G.p[a].runs[got[a]]["keys"][b] != G.p[b].runs[got[b]]["keys"][a]


def dealt_run(net, origin="own", said="own"):
    """A dealer of another key has dealt pair keys to the true list. A set-up is made on them and is then named for this key. The callers name an origin at each of the two steps, the true one or a false one."""
    G = Group(net)
    keys = {(a, b): net.rng.bytes(32) for a, b in combinations(G.all, 2)}
    net.tell(*keys.values())
    su = [p.setup(G.record, p.take_run(b"liar", G.record, {l: keys[min(j, l), max(j, l)] for l in G.all if l != j}), b"new", origin) for j, p in G.p.items()][0]
    [p.admit(G.kid, su, G.record, said) for p in G.p.values()]
    G.approve(b"m")
    return su and (G.until(9, lambda: False, lambda: G.batch(su=su), stop="open0") or net.key())


def no_salt(net):
    """One request, whose salts are empty, comes to parties that hold no salt."""
    G = Group(net)
    for msg in (b"m", b"another") * 6:
        G.approve(msg)
        rid = G.batch(salts=dict.fromkeys(G.all))
        rid and (G.sign((rid, 0), stop="open0"), G.close((rid, 0)))
    return net.key()


def two_replies(net):
    """Each party gets a second reply to the terms."""
    G = Group(net)
    for p in G.p.values():
        p.rounded = functools.partial(lambda f, **m: (f(**m | dict(J=[x ^ 1 for x in m["J"]])), f(**m))[1], p.rounded)
    G.approve(b"m")
    return G.until(9, lambda: G.false() or net.more())


def keygen(net, how):
    G = Group(net, key=False)
    if how == "few":      # one honest holder and the cheaters make the key
        kid = G.generate(G.P, prep=tuple([G.good[0]] + sorted(G.C)))
        return bool(kid)
    kid = G.generate(G.P, spoil=True, target=how == "stored")
    if how == "stored":
        return bool(kid) and any(G.p[j].report(kid) for j in G.good)
    old = {j: G.p[j].piece.n for j in G.good}
    return bool(G.generate(G.P)) and all((G.p[j].piece.n == old[j]).all() for j in G.good)


def publish(net, record, reports):
    """An outsider takes a key on the reports that come on the links of the holders."""
    judge = Party(net, 0)
    try:
        judge.need(all_reports={j for j, _ in reports} == set(record["holders"]), one_name=len({(r["kid"], r["tr"]) for _, r in reports}) == 1, own_record=all(r["P"] == record["P"] for _, r in reports))
    except Refused as e:
        return net.refused.append((0, "publish", e.args[0]))
    return reports[0][1]


def published(net, how):
    G = Group(net, key=False)
    record = dict(holders=G.all, P=H(G.P))
    if how == "profile":
        kid = G.generate(other := profile(net.size, b=[7, 7]))
        return bool(publish(net, record, [(j, p.report(kid)) for j, p in G.p.items()]))
    kid = G.generate(G.P, word=lambda j: "fail" if how == "few" and j in G.good[1:] else "pass")
    own = dict(kid=b"theirs", tr=b"a key that the cheaters know", P=H(G.P))
    got = [(j, own if how == "name" and j in G.C else r) for j, p in sorted(G.p.items(), reverse=True) for r in [p.report(kid)] if r]
    return bool(out := publish(net, record, got)) and (how == "few" or out == own)


def strings(G):
    """The strings of an honest dealer of a key, by holder."""
    [p.take(P=G.P) for p in G.p.values()]
    x, seed = {j: p.draw_piece(G.P, True) for j, p in G.p.items()}, G.net.rng.bytes(32)
    K = G.net.make_key((seed, G.C), b"deal", {j: ml.centred(v.n) for j, v in x.items()}, G.P["f"], RINGS[3], True)
    return lambda j: dict(salt=b"salt", P=G.P, rho=K["rho"], t=K["t"], x=x[j], odd=K["point"](j), kid=H("dealt", b"dealer", b"salt", G.P, K["rho"], K["t"]))


def copied_run(net):
    """A second dealer copies the name of a dealt run and comes first at one holder. The caller names the true dealer and the true name, for the first set-up of a dealt key."""
    G = Group(net, key=False)
    string, u, name = strings(G), G.good[0], H("dealt run", b"dealer", G.record)
    G.kid = [p.deal(b"dealer", string(j)) for j, p in G.p.items()][-1]
    theirs, true = ({l: net.rng.bytes(32) for l in G.all if l != u} for _ in range(2))
    net.tell(*theirs.values(), *(true[l] for l in G.C))
    G.p[u].take_run(b"liar", G.record, theirs, name), G.p[u].take_run(b"dealer", G.record, true, name)
    su = G.p[u].setup(G.record, name, b"x", b"dealer")
    G.p[u].admit(G.kid, su, G.record, b"dealer")
    return signs_alone(G, u, su)


def foreign_first(net):
    """The caller of one holder gives the true dealer as origin, and names a set-up on the run of another dealer as the first one of a dealt key."""
    G = Group(net, key=False)
    string, u = strings(G), G.good[0]
    G.kid = [p.deal(b"dealer", string(j)) for j, p in G.p.items()][-1]
    theirs = {l: net.rng.bytes(32) for l in G.all if l != u}
    net.tell(*theirs.values())
    su = G.p[u].setup(G.record, G.p[u].take_run(b"liar", G.record, theirs), b"x", b"liar")
    G.p[u].admit(G.kid, su, G.record, b"dealer")
    return signs_alone(G, u, su)


def other_list(net):
    """The true dealer of a key has also dealt pair keys to a list in which strangers stand at the numbers of the others. The caller of one holder names this run, under its true origin, for the first set-up of the key."""
    G = Group(net, key=False)
    string, u = strings(G), G.good[0]
    G.kid = [p.deal(b"dealer", string(j)) for j, p in G.p.items()][-1]
    them = {j: Signer(net, j, set(G.all) - {u}).ek for j in G.all if j != u} | {u: G.p[u].ek}
    theirs = {l: net.rng.bytes(32) for l in G.all if l != u}
    net.tell(*theirs.values())
    su = G.p[u].setup(G.record, G.p[u].take_run(b"dealer", them, theirs), b"x", b"dealer")
    if su:
        G.p[u].admit(G.kid, su, G.record, b"dealer")
    return signs_alone(G, u, su)


def dealt(net, how):
    """A second dealer plants false points at one holder, under the name of the true deal or after it."""
    G = Group(net, key=False)
    string, u = strings(G), G.good[0]
    false = lambda: G.p[u].deal(b"liar", string(u) | dict(odd=string(u)["odd"] * 0))
    how == "first" and false()
    G.kid = [p.deal(b"dealer", string(j)) for j, p in G.p.items()][-1]
    how == "late" and false()
    [p.admit(G.kid, G.su, G.record) for p in G.p.values()]
    G.approve(b"m")
    return G.until(8, lambda: False, inside=True) or net.key()


def grind(G, want):
    """A false top whose challenge the coordinator picks."""
    def on(step, view, at, v):
        A = next(iter(G.views[view].values())).atts[G.att] if step == "bit" else None
        while A:
            v = G.net.rng.integers(0, 16, len(at))
            if want(G.net.size.ball(A["mu"], (v + (A["J"][at] >> G.P["r"] - 4)) % 16)[1]):
                break
        return at, v
    return on


def long_shift(net, loose=False, **more):
    for _ in range(12):
        G = Group(net, **more)
        if not G.kid:
            return False
        G.approve(b"m")
        rid = G.batch(12)
        for a in range(12):
            G.att = (rid, a)
            G.sign(G.att, on=grind(G, lambda c: net.size.energy(c) > 3 if loose else net.size.energy(c) == 3), stop="bit") if G.att in G.p[5].atts else None
        if "long shift" in net.events:
            return True


def lifts(net, n=40, how={}, **more):
    """Attempts until a release follows on values that are not those of the functionality, or on a false lift."""
    G = Group(net, **more)
    return G.kid and (G.approve(b"m"), G.until(n, G.false, **how))[1]


def shift_one(step, view, at, v): return (at, v + (np.arange(len(at)) == 0) * (1 - 2 * (v == Q - 1))) if step == "low" and len(at) and at[0] == 0 else (at, v)


def fitted(how):
    """Lists of step 8 in which the cheaters, and the coordinator, fit the points to the value that passes."""
    def lists(step, view, j, told):
        p = view[j]
        A, L, C = p.atts.get(getattr(p, "now", None)), dict(told["lists"]), sorted(p.C & set(view))
        if p.corrupt or not A or A["step"] != "points" or step != "judge" or L.keys() != set(A["S"]):
            return told
        good = [l for l in A["S"] if l not in C]
        fix = dict(degree=[], few=[j] + C[1:], own=[l for l in good if l != j], macs=[j] + C[1:])[how]
        O, g = tuple([0] + sorted(fix)), A["K"]["g"]
        for l in dict(degree=C[:1], few=C[:1], own=C + [j], macs=[l for l in A["S"] if l not in fix])[how]:
            if how == "degree":
                L[l] = [(L[l][0] - sum(weight(i, A["S"]) * L[i][0] % Q for i in A["S"]) % Q * pow(weight(l, A["S"]), -1, Q)) % Q] + L[l][1:]
            else:
                L[l] = [sum(weight(i, O, l) * told["lists"][i][0] % Q for i in fix) % Q] + [sum(g.mul(g.weight(i, O, l), told["lists"][i][1]) for i in fix) % 16 for _ in L[l][1:]]
        L = {l: v for l, v in L.items() if how != "few" or l in C + [j]}
        return dict(told, lists=L, macs=told["macs"] | {c: p.mac(A, c, j, 2, L[c]) for c in C})      # the cheaters know these keys
    return lists


def small_set(net, how):
    """A profile or a request with one honest signer beside the cheaters."""
    if how == "profile":
        return lifts(net, 9, dict(on=shift_one, lists=fitted("few")), N=3, f=2, run=2, dealers=3, C={2, 3})
    G = Group(net)
    G.approve(b"m")
    S = tuple([G.good[0]] + sorted(G.C)) if how == "few" else tuple([G.good[0]] + sorted(G.C) * 2)
    return G.until(9, net.more, lambda: G.batch(S=S, run=3))


def carried(net, how):
    """A block that has opened comes again, under a second challenge."""
    G = Group(net, parts=how == "part")
    G.approve(b"m")
    stop = "part0" if how == "part" else "open0"
    for _ in range(9):
        rid = G.batch()
        req, names = G.req, G.names(rid)
        near = lambda step, view, at, v: (at, (-16 * (Q - 1 >> G.P["r"]) * G.p[5].atts[rid, 0]["J"][at] % Q) >> CUT) if step == "part" else (at, v)
        G.sign((rid, 0), stop=stop, on=near)
        G.close((rid, 0))
        if how == "restart":
            [p.restart() for p in G.p.values()], G.approve(b"m")
        G.approve(b"another")
        again = G.batch(req=req, salts=req["salts"]) if how in ("replay", "again") else G.batch([names])
        if how == "replay":
            [p.salt(kid=G.kid, su=G.su) for p in G.p.values()]
            again = again or G.batch(req=req, salts=req["salts"])
        if again:
            rid = again
            G.sign((again, 0), stop=stop, on=near)
        G.approve(b"m")
    return net.key()


def pushed(net, **more):
    """Signer 3 is left out, so that the blocks of the openers 3, 4, 5 stay shut up to step 8. These blocks come again, under a second challenge."""
    G = Group(net, **more)
    for _ in range(4):
        G.approve(b"m")
        rid = G.batch()
        names, bl = G.names(rid), G.p[1].atts[rid, 0]["bl"]
        G.sign((rid, 0), who=[1, 2, 4, 5], push=True, inside=True, stop="points"), G.close((rid, 0)), G.approve(b"another")
        again = G.batch([[x if O == (3, 4, 5) else None for x, (_, _, O) in zip(names, bl)]])
        again and (G.sign((again, 0), push=True, inside=True), G.close((again, 0)))
    return net.key() or net.more() or G.false()


def moved(net, how):
    """A block with a wide range serves under a narrow window: at other places, or under another key."""
    G = Group(net, b=[5, 14] if how == "places" else [14, 14])
    wide = G.generate(profile(net.size, b=[5, 5]), False) if how == "kid" else G.kid
    G.approve(b"m")

    def make():
        names = [G.names(G.batch(kid=wide)) for _ in range(2)]
        return G.batch([[None] * 5 + names[0][:5]] if how == "places" else [names[0]])
    return G.until(90, G.false, make)


def helped(net):
    """A block opens under one set of signers, and comes again under a set with its former helpers."""
    G = Group(net, N=7, T=5)
    G.approve(b"m")
    for _ in range(6):
        rid = G.batch(S=(3, 4, 5, 6, 7))
        names = G.names(rid)
        G.sign((rid, 0), stop="open0", who=[5, 6, 7], push=True), G.close((rid, 0))      # the block of 5, 6 and 7 opens
        again = G.batch([[None, None, names[2]] + [None] * 7], S=(1, 2, 4, 6, 7))
        again and G.sign((again, 0), stop="open0")
    return net.key()


def twice(net, how):
    """One block in two attempts: of one batch, of two batches in work, after a failed batch, or beside the attempt that held it before."""
    G = Group(net)
    G.approve(b"m")
    for _ in range(4):
        first = G.batch()
        names = G.names(first)
        if how == "named":
            rids = [(r, a) for r in [G.batch([names, names])] for a in (0, 1) if r]
        elif how == "locked":
            rids = [(G.finish(r), 0) for r in [G.batch([names], stop="join") for _ in range(2)] if r]
        elif how == "failed":
            G.batch([names], word=lambda j: "fail")
            rids = [(r, 0) for r in [G.batch([names])] if r]
        else:
            rids = [(first, 0)] + [(r, 0) for r in [G.batch([names])] if r]
        [G.sign(att, push=True, inside=True, who=who) for att in rids for who in [None] if att in G.p[5].atts]
    return net.more()


def voided(net, how):
    """The list hides the void of an honest signer, or the blocks of a void attempt come again."""
    G = Group(net)
    G.approve(b"m")
    if how == "hidden":
        net.lie.add(("void", G.good[0]))
        G.until(4, lambda: False, lambda: G.batch(void=lambda v: {j: [False] for j in v}), push=True, inside=True)
    else:
        G.until(4, lambda: False, lambda: G.batch([G.names(G.batch(void=lambda v: v | {5: [True]}))]), push=True, inside=True)
    return net.more() or G.false()
