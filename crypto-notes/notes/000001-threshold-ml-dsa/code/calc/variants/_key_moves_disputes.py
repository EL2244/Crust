"""Plays on named devices, disputes and certificates in a move (Tables D and E), for key_moves_inputs.py."""
from _key_moves_move import *
from _key_moves_plays import cheat, finish, other, pair, split
from _key_moves_world import *


def public_q(r, kind, owner, peer, a, items=None, **change):
    """The question as the coordinator forms it from public values."""
    mv = run_name(r.net, r.req, r.nonces)
    q = dict(kind=kind, kids=r.req["kids"], mv=mv, dm=digest(mv, r.req["dif"], items or r.items), S=r.req["S"], owner=owner, other=peer, a=a)
    if kind == "proof":
        q.update(item=r.items[owner], O=r.O[owner], g0=r.out[owner]["g0"])
    elif owner[0] != peer[0]:
        old, new = sorted((owner, peer))
        q.update(key=r.B.d["keys"][new[1]][3], ct=r.lists[old]["cts"][new])
    return q | change


def forge(x, q, who, dev=0): return dict(dev=dev, sig=x.sign("claim", "claim", q["kind"], who, dev, asked(x.net, q)))
def named(r, cert, joins=None): return Taker(r.net, "judge").names(at="chain", kid0=r.A.file["kid0"], docs=[r.A.docs, r.B.docs], cert=cert, joins=joins or {})
def good(r, side): return [m for m in r.ms if m[0] == side and m[1] not in (r.A, r.B)[side].C]
def bad(r, side): return (side, min((r.A, r.B)[side].C))
def opened(r, m, kind, peer, claim, run=True, **k): return r.net.show(must(r.who.get(m, (r.A, r.B)[m[0]].p[m[1]]).opens(run=r.id[m] if run else None, kind=kind, peer=peer, claim=claim, joins=k.pop("joins", {}), **k)))


def self_named(r, m):
    """A true certificate on a cheater: it owns a false tag toward a cheater of the other side."""
    c, e = bad(r, 0), bad(r, 1)
    cn = r.who[c].mem["runs"][r.id[c]]["across"][e]["coins"]
    q = public_q(r, "echo", m, e if m == c else c, ZERO)
    return dict(q=q, who="owner", claim=forge(r.who[m], q, "owner"), coins=cn)


def blame(net, N, C, kind, inside):
    """Honest disputes with a cheater end in its name, and the trigger leaves it out."""
    A, B = pair(net, N, C)
    r = Run(A, B).ahead()
    c, h = bad(r, 0), good(r, 0 if inside else 1)[0]
    if kind == "proof":
        r.out[c]["poly"] = [v + 1 for v in r.out[c]["poly"]]
        r.passes()
        x = A.p[h[1]]
        claim = must(x.complain(run=None, kind=kind, owner=c))
        q = x.mem["check"]["q"]
        out = opened(r, h, kind, c, forge(r.who[c], q, "owner"), False)
        last = out["last"] | dict(term=Lin(7), dev=0)
        last["sig"] = r.who[c].sign("claim", "last", 0, asked(net, q), last["G"], last["term"])
        return named(r, dict(q=q, who="owner", last=last, path=out["path"])) == c and not any(named(r, dict(q=q, who="other", last=out[k], path=out["path"])) for k in ("last", "last_row"))
    if kind == "term":
        o, p = sorted((c, h))
        a = Lin(3) if o == c else r.who[h].terms(run=r.id[h])[c]
        q = public_q(r, kind, o, p, a)
    else:
        q = public_q(r, kind, h, c, r.tags[h][c])
    mine = "owner" if q["owner"] == c else "other"
    lie = forge(r.who[c], q, mine)
    x = r.who[h]
    must(x.complain(run=r.id[h], kind=kind, owner=c, a=q["a"]) if mine == "owner" else x.owns(run=r.id[h], kind=kind, other=c, claim=lie, joins={}))
    leaf = opened(r, h, kind, c, lie) if inside else dict(coins=r.who[c].mem["runs"][r.id[c]]["across"][h]["coins"])
    cert = dict(q=q, who=mine, claim=lie) | leaf
    if named(r, cert) != c:
        return False
    r.passes([(k, j, x) for k, K in enumerate((A, B)) for j, x in K.p.items() if (k, j) != c])
    finish(r, certs=[cert])
    return kept(B) and all(A.p[j].gone for j in A.good)


def stand_in(net, N, C, how):
    """A false request of step 6 names a device of the cheaters for an honest owner. A true complaint follows, and this device signs as the owner."""
    A, B = pair(net, N, C, C2=other(N, C))
    x, ap, rp = newcomer(*((A, min(C)) if how == "seat" else (B, min(B.C))), 1, True)
    joins = forged_join(x, ap)
    for p in [min(B.C)] if how == "kid" else A.good:
        S = tuple(sorted({p} | set(sorted(set(seats(A.row)) - {p}, key=lambda u: (u < p and u not in C, u))[:A.T - 1])))      # only cheaters stand before p, where that is possible
        f = Run(A, B, S=(S, pick(B)), dev={(0, p): rp}, joins=joins)
        items, nonces = {m: (const([0] * D), Lin(0)) for m in f.ms}, [ZERO] * len(f.ms)
        r = dict(req=f.req, kids=f.req["kids"], kid=A.kid, items=items, mv=run_name(net, f.req, nonces))
        for j in (j for j in A.good if j != p):
            fit = lambda m: A.p[m[1]].true(r, m, Lin(0), Lin(0), j, digest(r["mv"], f.req["dif"], items)) * inv(j) if m[1] in C else Lin(0)
            A.p[j].passes(req=f.req, nonces=nonces, items=items, O={m: Lin(0) for m in f.ms}, polys={m: (Lin(0), [fit(m)] + [Lin(0)] * (2 * A.f - 1)) for m in f.ms if not m[0]})
            if A.p[j].mem.get("check", {}).get("failed", {}).get("m") == (0, p) and A.p[j].complain(run=None, kind="proof", owner=(0, p)):
                net.show(A.p[j].opens(run=None, kind="proof", peer=(0, p), claim=forge(x, A.p[j].mem["check"]["q"], "owner", rp), joins=joins))


def crossed(net, N, C):
    """A cheater of the new side complains on a move proof of the old side, at the number of an honest old seat."""
    A, B = pair(net, N, C, C2=other(N, C))
    r = Run(A, B).ahead()
    e = bad(r, 1)
    p = next(m for m in good(r, 0) if m[1] != e[1])
    lie = forge(r.who[e], public_q(r, "proof", p, e, value(r.out[p]["poly"], e[1])), "other")
    must(r.who[p].owns(run=r.id[p], kind="proof", other=e, claim=lie, joins={}))
    opened(r, p, "proof", e, lie)


def copied(net, N, C, how):
    """An exposed seat lists the key for links of an honest one, and gets the coins toward it. The signed list is shown again at the place of the honest seat."""
    A, B = pair(net, N, C)
    c = max(C)
    S2 = tuple(range(1, B.T + 1))
    later = tuple(sorted(set(S2) - {c} | {B.T + 1}))
    j = later[S2.index(c)]
    if how == "approval":
        x = net.Device(net, "x", True)
        x, ap, rp = (x,) + newcomer(B, c, 1, True, keys=x.keys()[:3] + (B.d["keys"][j][3],))[1:]
        r = Run(A, B, S=(pick(A), S2), dev={(1, c): rp}, joins=forged_join(x, ap)).hello().open().echo()
    else:
        B = must(Com(net, A.row, C, A, 1))
        B.d["keys"][c] = B.d["keys"][c][:3] + (B.d["keys"][j][3],)
        A.file["moves"].clear(), must(B.run()), must(approve(A, B))
        x, rp, r = B.p[c], 0, Run(A, B, S=(pick(A), S2)).hello().open().echo()
    for i in good(r, 0):
        lie = forge(x, public_q(r, "echo", i, (1, c), r.tags[i][1, c], key=B.d["keys"][j][3]), "other", rp)
        must(r.who[i].owns(run=r.id[i], kind="echo", other=(1, c), claim=lie, joins={})), opened(r, i, "echo", (1, c), lie)
    s = Run(A, B, S=(pick(A), later)).hello([(1, j)])
    must(B.p[j].links(run=s.id[1, j], nonces=s.nonces))
    B.p[j].open_new(run=s.id[1, j], got={a: dict(ct=v["cts"][1, c], hashes=v["hashes"], sig=v["sig"]) for a, v in r.lists.items()})


def two_digests(net, N, C):
    """Two honest members of one side hold two digests, and one complains truly on the tag of the other."""
    A, B = pair(net, N, C)
    r = Run(A, B).hello().open()
    p, j = good(r, 0)[:2]
    r.echo({j: split(r)[r.ms[-1]]}).prove(False)
    claim = must(r.who[j].complain(run=r.id[j], kind="echo", owner=p))
    opened(r, j, "echo", p, must(r.who[p].owns(run=r.id[p], kind="echo", other=j, claim=claim, joins={})))


def both_honest(net, N, C, how):
    """Claims between two honest ends."""
    A, B = pair(net, N, C)
    r = Run(A, B).ahead()
    if how == "failed":
        p, j = good(r, 0)[:2]
        claim = must(r.who[j].complain(run=r.id[j], kind="echo", owner=p))
        must(r.who[p].owns(run=r.id[p], kind="echo", other=j, claim=claim, joins={}))
        return opened(r, p, "echo", j, claim)
    if how == "role":
        i, j = good(r, 0)[0], good(r, 1)[0]
        return must(r.who[i].complain(run=r.id[i], kind="term", owner=j, a=Lin(1))), r.who[j].owns(run=r.id[j], kind="term", other=i, claim=dict(dev=0, sig=ZERO), joins={})
    if how == "across":
        r = Run(A, B).hello().open().echo()
        i, j = good(r, 0)[0], good(r, 1)[0]
        r.tags[j][i] = ZERO
        r.prove(False)
        return must(r.who[i].complain(run=r.id[i], kind="echo", owner=j)), opened(r, i, "echo", j, dict(dev=0, sig=ZERO))
    if how == "gate":
        p, j = good(r, 0)[:2]
        r.out[p]["poly"] = [v + 1 for v in r.out[p]["poly"]]
        r.passes()
        return must(A.p[j[1]].complain(run=None, kind="proof", owner=p)), opened(r, j, "proof", p, dict(dev=0, sig=ZERO), False)
    for i in good(r, 0):
        for j in good(r, 1):
            claim = must(r.who[j].owns(run=r.id[j], kind="echo", other=i, claim=dict(dev=0, sig=ZERO), joins={}))
            opened(r, i, "echo", j, claim, a=r.tags[j][i])


def toward(net, N, C):
    """A new cheater complains on a question that holds the ciphertext of an honest new member."""
    A, B = pair(net, N, C)
    r = Run(A, B).ahead()
    e = bad(r, 1)
    for i in good(r, 0):
        for j in good(r, 1):
            ct = r.lists[i]["cts"][j]
            lie = forge(r.who[e], public_q(r, "echo", i, e, r.tags[i][e], key=B.d["keys"][j[1]][3], ct=ct), "other")
            must(r.who[i].owns(run=r.id[i], kind="echo", other=e, claim=lie, joins={}, ct=ct)), opened(r, i, "echo", e, lie)


def secret(net, N, C, how):
    """An old cheater signs a ciphertext that it copied, from an honest old member or from Birth, and draws a dispute with the new end."""
    A, B = pair(net, N, C, C2=other(N, C))
    r = Run(A, B, S=(pick(A), tuple(sorted(B.C | set(sorted(set(B.good), key=lambda j: j not in C)[:B.f + 1]))))).hello()
    c, i = bad(r, 0), good(r, 0)[0]
    j = (1, c[1])

    def change(m, got):
        if m == j:
            ct = got[i]["ct"] if how == "run" else net.born[B.rec["did"], next(a for a in B.good if a != j[1] and any(B.dealer[G] == a and j[1] in G and not set(G) & B.C for G in B.seeds)), j[1]]
            hs = [H("ciphertext", ct)] * B.T
            got[c] = dict(ct=ct, hashes=hs, sig=r.who[c].sign("id", "ciphertexts", run_name(net, r.req, r.nonces) if forms(net, "mv in list") else None, c[1], hs))
            r.lists[c]["cts"][j] = ct
        return got
    r.open(change=change).echo()
    r.tags[c][j] = r.tags[j][c]      # the tag of the new end comes back to it
    r.prove(False)
    kind, a = ("term", Lin(1)) if r.out[j] else ("echo", r.tags[c][j])
    must(r.who[j].complain(run=r.id[j], kind=kind, owner=c, a=a))
    opened(r, j, kind, c, forge(r.who[c], public_q(r, kind, c, j, a), "owner"))


def frame(net, N, C, how):
    """A certificate on an honest end."""
    A, B = pair(net, N, C)
    r = Run(A, B).hello()
    c, e, i, j = bad(r, 0), bad(r, 1), good(r, 0)[0], good(r, 1)[0]
    mv = run_name(net, r.req, r.nonces)
    cn, key = r.who[c].fresh(), B.d["keys"][e[1] if how == "key" else j[1]][3]
    ct, ss = net.encaps(key, cn)

    def change(m, got):
        """The old cheater signs and delivers a ciphertext under the key of a new cheater."""
        if how == "key" and m == j:
            hs = [H("ciphertext", ct) if n == r.req["S"][1].index(j[1]) else h for n, h in enumerate(got[c]["hashes"])]
            got[c] = dict(ct=ct, hashes=hs, sig=r.who[c].sign("id", "ciphertexts", mv, c[1], hs))
        return got
    r.open(change=change).echo()
    dm = digest(mv, r.req["dif"], r.items)
    if how in ("ct", "key"):
        r.tags[c][j] = tag(net, link(net, ss, r.req["kids"], mv, c, j, ct), r.req["kids"], mv, dm, c, j)
        r.prove(False)
        claim = must(r.who[j].complain(run=r.id[j], kind="echo", owner=c))
        return named(r, dict(q=public_q(r, "echo", c, j, r.tags[c][j], ct=ct, key=key), who="other", claim=claim, coins=cn))
    if how == "forms":
        r.prove()
        lie = forge(r.who[c], public_q(r, "proof", i, c, value(r.out[i]["poly"], c[1])), "other")
        must(r.who[i].owns(run=r.id[i], kind="proof", other=c, claim=lie, joins={}))
        out = opened(r, i, "proof", c, lie)
        return named(r, dict(q=public_q(r, "proof", i, c, value(r.out[i]["poly"], c[1])), who="owner", last=out["last"], path=out["path"], chi=5))
    q = public_q(r, "echo", i, e, r.tags[i][e])
    lie = forge(r.who[e], q, "other")
    claim = must(r.who[i].owns(run=r.id[i], kind="echo", other=e, claim=lie, joins={}))
    named(r, dict(q=q, who="owner", claim=claim, coins=ZERO if how == "coins" else opened(r, i, "echo", e, lie)["coins"]))


def sided(net, N, C, how):
    """A true claim of an honest member is shown with its kid on the other side, and excuses its seat beside a false message."""
    A, B = pair(net, N, C, (2, 4, 4))
    if how == "across":
        h = A.good[0]
        r, c = cheat(A, B, 0, [j for j in A.good if j != h])
        i, e = (0, h), bad(r, 1)
        q = public_q(r, "echo", i, e, r.tags[i][e])
        lie = forge(r.who[e], q, "other")
        claim = must(r.who[i].owns(run=r.id[i], kind="echo", other=e, claim=lie, joins={}))
        cert = dict(q=q | dict(kids=(B.kid, A.kid), owner=(1, h), other=(0, e[1])), who="owner", claim=claim, coins=opened(r, i, "echo", e, lie)["coins"])
        return finish(r.passes(), certs=[cert])
    r, h = Run(A, B).ahead(), B.good[0]
    i, c = (1, h), bad(r, 1)
    q = public_q(r, "proof", i, c, value(r.out[i]["poly"], c[1]))
    lie = forge(r.who[c], q, "other")
    must(r.who[i].owns(run=r.id[i], kind="proof", other=c, claim=lie, joins={}))
    out = opened(r, i, "proof", c, lie)
    finish(r.passes())
    E = must(child(B, C, 2))
    must(approve(B, E))
    s, _ = cheat(B, E, 0, [j for j in B.good if j != h])
    finish(s.passes(), certs=[dict(q=q | dict(kids=(B.kid, E.kid), owner=(0, h), other=(0, c[1])), who="owner", last=out["last_row"], path=out["path"])])


def leaf(net, N, C, how):
    """A judge is shown a false leaf, with a record whose root fits it or with no true path."""
    A, B = pair(net, N, C)
    r = Run(A, B).hello().open().echo()
    i, c = good(r, 0)[0], bad(r, 0)
    q = public_q(r, "echo", i, c, r.tags[i][c])
    claim = must(r.who[i].owns(run=r.id[i], kind="echo", other=c, claim=forge(r.who[c], q, "other"), joins={}))
    both_ = tuple(sorted((i[1], c[1])))
    path = [H("anchor", A.rec["sid"], both_, ZERO), ZERO]
    rec = dict(A.rec, roots={**A.rec["roots"], both_: H("node", A.rec["sid"], both_, path)}) if how == "record" else A.rec
    Taker(net, "judge").names(at="chain", kid0=A.file["kid0"], docs=[dict(rec=rec, desc=A.d), B.docs], cert=dict(q=q, who="owner", claim=claim, chi=ZERO, path=path), joins={})


def altered(net, N, C):
    """The coordinator changes the entry of an honest member in all lists. An honest party complains truly on its polynomial."""
    A, B = pair(net, N, C)
    r = Run(A, B).hello().open()
    h, j = good(r, 0)[0], (0, N)
    r.items = r.items | {h: (r.items[h][0] + const([1, 2]), r.items[h][1])}
    r.echo().prove().passes()
    claim = must(A.p[N].complain(run=None, kind="proof", owner=h))
    must(r.who[h].owns(run=r.id[h], kind="proof", other=j, claim=claim, joins={}))
    opened(r, h, "proof", j, claim)


def repeated(net, N, C):
    """Claims and terms are asked for again."""
    A, B = pair(net, N, C)
    r = Run(A, B).ahead()
    for i in good(r, 0) * 2:
        for e in (bad(r, 0), bad(r, 1)):
            lie = forge(r.who[e], public_q(r, "echo", i, e, r.tags[i][e]), "other")
            net.show([r.who[i].terms(run=r.id[i]), r.who[i].owns(run=r.id[i], kind="echo", other=e, claim=lie, joins={}), r.who[i].opens(run=r.id[i], kind="echo", peer=e, claim=lie, joins={})])


def excused(net, N, C, how):
    """A true certificate on a cheater excuses the one honest new seat whose point a false message misses."""
    A = must(born(net, N, C, w=(2, 4, 4)))
    if how == "kid":
        Z = must(child(A, C))
        must(approve(A, Z))
        z = Run(A, Z).ahead()
        cert = self_named(z, bad(z, 1)) | dict(docs={0: A.docs, 1: Z.docs})
    B = must(child(A, other(N, C), 2))
    must(approve(A, B))
    r, c = cheat(A, B, 1, [j for j in B.good if j != min(C)])
    finish(r.passes(), certs=[cert if how == "kid" else self_named(r, bad(r, 0))])


def first_kid(net, N, C, how):
    """An old cheater signs a claim for the honest new seat of its number."""
    A, B = pair(net, N, C, C2=other(N, C))
    h = min(C)
    S = (pick(A), tuple(sorted(sorted(B.C) + ([h] + [j for j in B.good if j != h])[:B.f + 1])))
    if how == "link":
        r = Run(A, B, S=S).ahead()
        i = good(r, 0)[0]
        lie = forge(A.p[h], public_q(r, "echo", i, (1, h), r.tags[i][1, h]), "other")
        return must(r.who[i].owns(run=r.id[i], kind="echo", other=(1, h), claim=lie, joins={})), opened(r, i, "echo", (1, h), lie)
    r, c = cheat(A, B, 1, [j for j in B.good if j != h], S=S)
    o = bad(r, 0)
    q = public_q(r, "echo", (1, h), o, ZERO)
    finish(r.passes(), certs=[dict(q=q, who="owner", claim=forge(A.p[h], q, "owner"), coins=r.who[o].mem["runs"][r.id[o]]["across"][1, h]["coins"])])


def carried(net, N, C):
    """A true certificate of the first move excuses the same cheater in the second, where its kid is the old one."""
    A, B = pair(net, N, C, (2, 4, 4))
    r = Run(A, B).ahead()
    e = bad(r, 1)
    cert = self_named(r, e)
    finish(r.passes([(k, j, x) for k, K in enumerate((A, B)) for j, x in K.p.items() if (k, j) != e]), certs=[cert])
    E = must(child(B, C, 2))
    must(approve(B, E))
    s = Run(B, E, S=(tuple(B.good[:B.T]), pick(E))).ahead()
    finish(s.passes([(k, j, x) for k, K in enumerate((B, E)) for j, x in K.p.items() if (k, j) != (0, e[1])]), certs=[cert])
    return kept(E) and all(B.p[j].gone for j in B.good)


def two_devices(net, N, C):
    """A request names a second device of an exposed seat to some members, and another device to the member itself."""
    A, B = pair(net, N, C)
    x, ap, rp = newcomer(B, min(C), 1, True)
    r = Run(A, B, joins=forged_join(x, ap))
    h = good(r, 0)[0]
    r.reqs[h] = r.req | dict(dev=r.req["dev"] | {bad(r, 1): rp})
    r.ahead()
    y, bp, rq = newcomer(A, min(C), 1, True)
    Run(A, B, dev={bad(r, 0): rq}, joins=forged_join(y, bp)).ahead()


MORE = [("device seat", "a named device is valid for its seat: rows open and the key shows", both(stand_in, "seat")), ("device kid", "and for its kid: rows and seeds open", both(stand_in, "kid")),
        ("mv in list", "mv in the signed list: a hidden link shows", both(copied, "approval")), ("ends", "both ends of a move proof under the own kid: hidden seeds open", both(crossed)),
        ("run in D", "mv and dm in D: the check seed of an honest pair opens", both(two_digests)), ("failed test, second test", "a complaint follows a failed test and the second test: the same", both(both_honest, "failed")),
        ("gate", "the gate: hidden seeds and a row open", both(both_honest, "gate")), ("gate across", "the claim of the new end before coins open: a hidden link shows", both(both_honest, "across")),
        ("own claim, complaint first", "coins past an own claim, and an owner after the complaint: the key shows", both(both_honest, "coins")),
        ("own ciphertext in D", "the ciphertext in D comes from the own run: a hidden link shows", both(toward)), ("no ss", "a new end shows no ss: a hidden link shows", both(secret, "run")),
        ("no ss, link key", "the same, and a key for links apart from Birth: seeds of Birth open", both(secret, "birth")),
        ("ct in D", "D holds the ciphertext: an honest new end is named", both(frame, "ct")), ("key in D", "D holds the key for links: the same", both(frame, "key")),
        ("coins fit", "coins give the ciphertext: an honest old end is named", both(frame, "coins")),
        ("judge role", "a judge reads the role: the same", both(frame, "role")), ("judge forms", "a judge forms chi: an honest owner is named", both(frame, "forms")),
        ("certificate side", "a certificate excuses its own side only: a false difference is shown", both(excused, "side")), ("certificate kid", "it names one of the two kids: the same", both(excused, "kid")),
        ("kids in D", "both kids in D: an honest member is named, and a false difference is shown", both(sided, "across") + both(sided, "row")),
        ("kid of the end", "a claim counts under the kid of its end: a hidden link shows, or an honest seat is named and excused", both(first_kid, "link") + both(first_kid, "excuse")),
        ("judge docs", "a judge tests the record: an honest owner is named", both(leaf, "record")), ("judge path", "a judge tests the path: the same", both(leaf, "path")),
        ("own entry, zero, second test", "the own entry, an owner shows only a zero, and its second test: hidden seeds and a row open", both(altered))]
MORE_IDLE = [("distinct, all distinct", "distinct keys in descriptions", both(copied, "description")), ("own device, devices in mv", "the own device and the devices in mv", both(two_devices)),
             ("names with kid, link key", "names with kid and a key for links, beside a closed ss", both(secret, "birth")), ("own claim", "the own claim alone", both(both_honest, "coins")),
             ("complaint first", "the complaint before the owner's claim alone", both(both_honest, "coins")), ("roles", "the owner of a term", both(both_honest, "role")),
             ("claim once", "one claim for each question", both(repeated)), ("own entry, zero", "the own entry and the test of zero, beside the second test", both(altered)), ("own entry, second test", "the own entry and the second test, beside the test of zero", both(altered)),
             ("zero, second test", "the test of zero and the second test, beside the own entry", both(altered)), ("failed test", "the failed test alone", both(both_honest, "failed")), ("second test", "the second test alone", both(both_honest, "failed"))]
MORE_HONEST = [p for kind, inside in (("proof", True), ("echo", True), ("echo", False), ("term", True), ("term", False)) for p in well(blame, kind, inside)] + well(carried)
