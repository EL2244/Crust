"""Plays of attacks on the move, and on Table A, for enrol_signers_inputs.py. Each gives True if the move worked."""
from _enrol_signers_lead import *

D = vec([Lin(5), Lin(7), Lin(11)])
def most(T): return set(range(1, T))
def ends(A, N=4, T=3, **more): B = move(A, N, T, (), **more); erase(A); C = B.again(); C.name = C.name or B.name; return lost(A, B, C)


def unfit(A, forged=None, **more):
    """A description whose entries are all corrupt. No application consents to it."""
    cands = candidates(A, A.T, range(1, 9))
    d = describe(A, cands, A.T)
    approve(A, d)
    if forged:
        A.net.post(dict(kind="approve", j=forged[0], desc=d, sig=forged[1].sign("approve", forged[0], d)))
    deals(A, **({"desc": d} if more else {}))
    return A.net.falls()


def no_consent(n, sg, N, T, named=0): return unfit(born(n, sg, N, T, most(T)), **(dict(desc=1) if named else {}))


def stranger(n, sg, N, T):
    x = Place(n, "x", "first", True)
    A = first(n, sg, N, T, most(T), swap={T: x.vk})
    return keygen(A) and unfit(A, (T, x))


def copied_signer(n, sg, N, T):
    h = Place(n, "h", "first")
    A = first(n, sg, N, T, most(T), places={T: h}, swap={1: h.vk})
    return keygen(A) and unfit(A, (1, A.p[1]))


def reused(n, sg, N, T):
    """Two candidates that have not claimed are told a key generation on the keys of their places. The other committee moves on, and they erase."""
    A = born(n, sg, N, T, {1})
    c, data = candidates(A, 4, {1}), A.some()
    approve(A, d := describe(A, c, 3)), deals(A), erase(A)
    Z = first(n, sg, 4, 3, {1, 2}, places={3: c[2], 4: c[3]})
    if keygen(Z):
        move(Z, 4, 3, ()), erase(Z)
    return lost(A, claims(A, d, c, data))


def forged_committee(n, A, K, cands):
    """Cheaters play all places of K, on a record of their own."""
    seed = n.rng.bytes(32)
    n.tell(seed)
    Z, data = Com(n, K, {i: Place(n, "z", "first", True) for i in A.p}), A.some()
    for i, m in deal_out(n, K, D, data["public"], data["table"], seed).items():
        x = Z.p[i]
        x.ek, x.lie["ss"] = K["keys"][i - 1][0], {c.cand["post"]["cts"][i]: c.cand["ss"][i] for c in cands if c.corrupt}
        x.sk = next((s for v, s in n.sks.items() if v == K["keys"][i - 1][1] and s in n.known), x.sk)
        Z.name = x.hold(K, i, m["body"], m["share"], [[n.pad(m["secret"], ("first", hashed(n, K), i, m["body"]["sid"]))]], m["public"], m["table"], {}, sid=m["body"]["sid"], crs=None)
    return Z


def relisted(n, sg, N, T, how):
    """Candidates are shown a record of the cheaters, under other signing keys or with one honest approval."""
    A = born(n, sg, N, T, most(T))
    cands = candidates(A, 4, {1, 2} if how != "leave" else {1})
    K = dict(A.K, keys=[(e, Place(n, "v", "first", True).vk) for e, _ in A.K["keys"]]) if how == "keys" else A.K
    Z = forged_committee(n, A, K, cands)
    if how == "leave":      # candidates leave on a description of the false record, and the true move then names them
        approve(A, d := describe(Z, candidates(A, 4, (), (2,)), 3, 2), A.good[:1]), approve(Z, d, A.bad)
        [x.leave(view=n.board, K=A.K, body=Z.some()["body"]) for x in cands[1:]]
        return ends(A, o=2, cands=cands)
    d = describe(Z, cands, 3)
    approve(A, d, A.good), approve(Z, d), deals(Z, desc=d)
    B = claims(Z, d, cands, Z.some())
    return any(B.h(k) for k in B.good)


def replayed(n, sg, N, T):
    """The source of one honest party repeats. The coordinator replays the first rounds to it on shifted points."""
    A = first(n, sg, N, T, most(T))
    x = A.p[T]
    n.repeat[x.name] = n.rng.bytes(64)
    def hook(at, v):
        for r in range(14 if at == "rooted" else 0):
            f, fb = A.run["got"][T]
            x.consents.append(("keygen", A.c["hash"]))
            x.kg_start(run=(r, "again"), K=A.K, i=T), x.kg_nonces(run=(r, "again"), nonces=A.run["nonces"])
            n.show(x.kg_points(run=(r, "again"), commits=A.run["commits"], f=f + D * (r + 1), fb=fb))
        return v
    return keygen(A, hook) and n.falls()


def false_tree(n, sg, N, T, how):
    """One receiver commits to a false share and passes key generation. Its first deal moves the false share."""
    A = first(n, sg, N, T, {1})
    x = A.p[1]
    def hook(at, v):
        r = x.runs.get(A.run["run"]) if at in ("roots", "lists") else None
        if at == ("points", 1):
            A.truth, sid = v, next(iter(x.runs.values()))["sid"]
            x.lie["spare"] = how == "weights"
            if how == "faces":
                a = x.first_tree(A.c["hash"], 1, sid, *v)[1]
                d = list(D) + [Lin(1), Lin(2), Lin(0)]
                b = [[u + w for u, w in zip(a[0], d)], a[1]]
                x.lie |= {"other": b, "pin on": b, "deal on": [b], "false": True}
                return v
            return v if how == "late" else (v[0] + D, v[1])
        if at == "roots" and how == "late":
            return [None] + v[1:]
        if at == "lists" and "other" not in x.lie:
            e = [dot(w[0], D) for w in r["weights"]]
            if how == "late":
                r["f"], r["fb"] = r["f"] + D, r["fb"] - vec(e)
                x.root(r)
                return v
            own, r["lists"] = r["lists"], [y - z for y, z in zip(r["lists"], e)]
            if how == "root":
                lb, t = x.first_tree(A.c["hash"], 1, r["sid"], *A.truth)
                root = n.commit(lb, word(t))
                x.lie |= {"prove on": t, "copies": dict(root=(root, pin(t, point(lb, root))))}
            x.lie |= dict(copies=dict(lists=own)) if how == "lists" else dict(copies=dict(weights=[[w[0], w[1][:2] + [-z.c[0] % PRIME]] for w, z in zip(r["weights"], e)])) if how == "weights" else {}
            return [r["lists"]] + v[1:]
        return v
    if not keygen(A, hook):
        return False
    if "false" in x.lie:
        x.lie["share"] = A.h(1)["share"] + D
    return ends(A)


def num(v): return v.c.get(0, 0)


def point_in_proof(n, sg, N, T):
    """A tree with two faces. The pin is on the false face at the formed point, and the proof on the true face names another point."""
    A, z = first(n, sg, N, T, {1}), 2000
    x, lam = A.p[1], lag((1, 2, 3, 4, 5, 6), z)
    b, tree = [[Lin(v) for v in (5, 7, 11, 1, 2, 3)], [Lin(v) for v in (4, 6, 0, 8, 9, 10)]], x.first_tree
    def true_face(*a):      # the last blinds put both rows at 1 in z
        lb, t = tree(*a)
        return lb, [r[:5] + [(Lin(1) - dot(lam[:5], r[:5])) * inv(lam[5])] for r in t]
    def hook(at, v):
        if at == "rooted":
            x.lie["copies"] = dict(point=((num(v[0][1]) - 1) % PRIME, z))
        return v
    x.first_tree = true_face
    x.lie |= {"other": b, "pin on": b, "deal on": [b]}
    if not keygen(A, hook):
        return False
    x.lie["share"] = A.some()["body"]["off"][0] + vec(b[0][:ELL])
    return ends(A)


def point_in_deal(n, sg, N, T):
    """A tree with two faces. Pin and proof are on the true face at the formed point, and the first deal on the false face names another point."""
    A, n.fixed = first(n, sg, N, T, {1}), True
    x = A.p[1]
    def true_face(h, i, sid, f, fb, code):
        a = [list(f) + [Lin(1), Lin(2), Lin(3)], list(fb) + [Lin(0), Lin(4), Lin(5), Lin(6)]]
        x.lie["other"] = [list(f + D) + a[0][ELL:], a[1]]
        return ("first", h, i, sid), a
    x.first_tree = true_face
    if not keygen(A):
        return False
    b, y = x.lie["other"], A.some()["body"]["roots"][0][1]
    x.lie |= {"deal on": [b], "share": A.h(1)["share"] + D, "deal at": (num(y - at(b[0], 2000)) * inv(num(at(b[1], 2000))) % PRIME, 2000)}
    return ends(A)


def kernel(n, sg, N):
    """Two receivers choose their lists after the weights of their proofs, at T = N."""
    A = first(n, sg, N, N, {1, 2})
    def hook(at, v):
        if at in (("points", 1), ("points", 2)):
            return v[0] + D * (at[1] == 1), v[1]
        if at != "lists":
            return v
        rows = []
        for c in (1, 2):
            x, r = A.p[c], A.p[c].runs[A.run["run"]]
            st = x.statement(r, c, r["lists"], {})
            m = list(n.stream(x.hk, 2 * kappa(CODE), "mask", x.ek, x.stated(st, False))[:kappa(CODE)])
            psi = numbers(LISTS, "psi", x.weighed(st), n.commit(x.masked(x.ek, st), word([m, [Lin()] * len(m)])))
            V, e = lag((0,) + tuple(A.good) + (1,), c)[-1], [dot(w[0], D).c[0] * (c == 1) for w in r["weights"]]
            rows.append((psi[0] * V, psi[1] * V, psi[0] * e[0] + psi[1] * e[1], V, e, r))
        (a, b, u, *_), (c, d, w, *_) = rows
        lam = [(u * d - b * w) * inv(a * d - b * c), (a * w - u * c) * inv(a * d - b * c)]
        for *_, V, e, r in rows:
            r["lists"] = [y + (l * V - z) for y, l, z in zip(r["lists"], lam, e)]
        return [r["lists"] for *_, r in rows] + v[2:]
    return keygen(A, hook) and ends(A)


def plain_run(n, sg, N, T): move(born(n, sg, N, T, most(T)), 4, 3, {1, 2}); return n.falls(False)
def no_cheater(n, sg, N, T): return ends(born(n, sg, N, T, ()))


def all_deal(n, sg, N):
    """All N - 2 honest places deal at T = 3, each before it sees the deals of the others."""
    A = born(n, sg, N, 3, most(3))
    approve(A, describe(A, candidates(A, 4, {1, 2}), 3))
    [deals(A, [i], list(n.board)) for i in A.good]
    return n.falls()


def outsider(n, sg, N, T, times):
    A = born(n, sg, N, T, most(T))
    body = dict(A.some()["body"], off=[D] * N)
    name = H64("name", body)
    posts = [dict(j=j, sig=A.p[j].sign("record", A.c["hash"], j, name)) for j in A.bad] * times + [A.p[j].post_record(name=A.name) for j in A.good]
    return Place(n, "reader", "candidate").take_record(K=A.K, body=body, posts=posts) == name


def dealt(n, N, T, C, before=lambda A: 0, swap={}, code=CODE):
    A = first(n, "graupel", N, T, C, swap=swap, code=code)
    key, public, table = n.made(b"dealt")
    before(A)
    if not Dealer(n, "dealer").admit(K=A.K):
        return A
    for i, m in deal_out(n, A.K, key, public, table, n.rng.bytes(32)).items():
        A.p[i].take_deal(deal=n.show(m) if i in C else m, tag=H("link", A.p[i].link, m))
        A.name = m["name"]
    return A


def dealt_stranger(n, sg, N, T):
    """The dealer publishes once all places report their record."""
    x = Place(n, "x", "first", True)
    A = dealt(n, N, T, most(T), swap={T: x.vk})
    return all(A.h(i) for i in A.p) and unfit(A, (T, x))


def liar(A, to):
    n, (_, public, table) = A.net, A.net.made(b"dealt")
    n.tell(seed := n.rng.bytes(32))
    out = deal_out(n, A.K, D, public, table, seed)
    for i in to:
        A.p[i].take_deal(deal=out[i], tag=H("link", A.p[i].link if A.p[i].corrupt else ZERO, out[i]))
    return out[1]["name"]


def second_dealer(n, sg, N, T, how):
    if how == "first":
        return not alive(dealt(n, N, T, {1}, lambda A: liar(A, range(2, N - T + 3))))
    A = dealt(n, N, T, most(T))
    names, cands = [A.name, liar(A, range(1, T + 1))], candidates(A, 4, ())
    for A.name in names:
        if A.h(T):
            approve(A, describe(A, cands, 3), range(1, T + 1)), deals(A, [T])
    return n.falls()


def opened(n, sg, N, T, how):
    """Honest candidates are told other keys or another code, so that honest dealers open their entries."""
    A = born(n, sg, N, T, most(T))
    K = dict(A.K, keys=[(Place(n, "v", "first", True).ek, v) for _, v in A.K["keys"]])
    move(A, 4, 3, {1, 2}, told=lambda x: {} if x.corrupt else dict(K=K) if how == "keys" else dict(code=2))
    return n.falls()


def short_code(n, sg, N, T, how, whole=True):
    """A code whose blinding does not cover its openings, in a first committee or in a message to a holder."""
    A = dealt(n, N, T, most(T), code=0) if how == "dealt" else first(n, sg, N, T, most(T), code=0 if how == "made" else CODE)
    if not (all(A.h(i) for i in A.p) if how == "dealt" else keygen(A)):
        return False
    A, more = (move(A, 4, 3, {1, 2}), dict(code=0)) if how == "told" else (A, {})
    for o in (2, 3):
        approve(A, describe(A, candidates(A, 4, {1, 2}, (o,), lambda x: dict(code=0)), 3, o), **more), deals(A, A.good[:1], **more)
    return n.falls(whole and how != "told")


def swapped_posts(n, sg, N, T):
    B = move(born(n, sg, N, T, most(T)), 4, 3, {1, 2})
    K = dict(B.K, posts=[dict(p, ek=Place(n, "v", "first", True).ek) for p in B.K["posts"]])
    move(B, 4, 3, {1, 2}, o=2, told=lambda x: {} if x.corrupt else dict(K=K))
    return n.falls()


def false_pin(n, sg, N, T):
    """One candidate signs true roots with false pins. A description of honest candidates follows."""
    A = born(n, sg, N, T, ())
    c = candidates(A, 4, {1})
    p = wire(c[0].posted)
    p["roots"] = {o: {j: (r, y + 1) for j, (r, y) in v.items()} for o, v in p["roots"].items()}
    p["sig"] = c[0].sign("enrol", body_of(p))
    c[0].posted, n.makers[H64("post", p)] = n.post(p), c[0]
    for o, cands in ((1, c), (2, candidates(A, 4, ()))):
        approve(A, describe(A, cands, 3, o)), deals(A), deals(A)
    return not any(erase(A))


def first_enrols(n, sg, N, T):
    """Holders of a first committee enrol for another one on their keys, and leave."""
    A, Z = born(n, sg, N, T, ()), born(n, sg, 4, 3, ())
    for x in (ps := [A.p[i] for i in range(1, N - T + 2)]):
        n.post(x.enrol(told=Z.c["hash"], K=Z.K, code=CODE, orders=(1,)))
    approve(Z, describe(Z, candidates(Z, 4, ()), 3, 2))
    [x.leave(view=n.board, K=Z.K, body=Z.some()["body"]) for x in ps]
    return not alive(A)


def made_up_leave(n, sg, N, T):
    A = born(n, sg, N, T, ())
    c = candidates(A, 4, (), (1,))
    Z = first(n, sg, N, T, range(1, 9))
    keygen(Z)
    approve(Z, describe(Z, candidates(Z, 4, range(1, 9)), 3, 2))
    [x.leave(view=n.board, K=Z.K, body=Z.some()["body"]) for x in c]
    return ends(A, cands=c)


def held_back(n, sg, N, T):
    """The last reply of key generation never reaches one honest place. The others move the key."""
    A = first(n, sg, N, T, most(T))
    x = A.p[N]
    x.kg_store = lambda **m: "held back"
    keygen(A)
    body = A.some()["body"]
    assert x.erase_unstored(view=n.board, K=A.K, body=body) is None
    move(A, 4, 3, {1, 2}), erase(A), x.erase_unstored(view=n.board, K=A.K, body=body)
    assert A.p[T].gone and not n.falls(False)
    x.read()
    return n.falls()


def stays(n, sg, N, T, how):
    """A damaged holder, or a listed candidate with no word for its claim, outlasts the move of its committee and is then read."""
    A = born(n, sg, N, T, most(T))
    data = A.some()
    if how == "damaged":
        x, B = A.p[N], A
        A.h(N)["share"] = vec([Lin()] * ELL)
        x.restart()
    else:
        c = candidates(A, 4, {1, 2})
        approve(A, d := describe(A, c, 3)), deals(A)
        x, B = c[3], claims(A, d, c, data, only={1, 2, 3})
    go = lambda: (x.erase_unstored if how == "damaged" else x.erase_unclaimed)(view=n.board, K=A.K, body=data["body"])
    assert not go()
    move(B, 4, 3, {1, 2}, o=2), erase(B), go()
    assert not n.falls(False)
    x.read()
    return n.falls()


def hole(n, sg, N, T, who, whole=True):
    """Damage leaves zeros in a seed or in the code at rest."""
    if who == "before":
        A = first(n, sg, N, T, most(T))
        A.p[T].hk = A.p[T].seed = bytes(64)
        A.p[T].restart(), n.tell(bytes(64))
        return keygen(A) and n.falls()
    A = born(n, sg, N, T, most(T)) if who != "dealt" else dealt(n, N, T, most(T))
    if who == "code":
        for i in A.bad + [T]:
            A.h(i)["c"] = dict(A.h(i)["c"], code=0)
        A.p[T].restart()
        for o in (2, 3):
            approve(A, describe(A, candidates(A, 4, {1, 2}, (o,), lambda x: dict(code=0)), 3, o), A.bad + [T]), deals(A, [T])
        return n.falls(False)
    if who in ("candidate", "holder"):
        c = candidates(A, 4, {1, 2})
        if who == "candidate":
            c[2].seed = bytes(64)
            c[2].restart()
        A = move(A, 4, 3, (), cands=c)
    x = A.p[A.T]
    if who != "candidate":
        x.seed = bytes(64)
        x.hk = x.seed if x.role == "first" else x.hk      # a first place has hk alone
        x.restart()
    n.tell(bytes(64))
    move(A, 4, 3, {1, 2}, o=2, dealers=[A.T])
    return n.falls(whole)


def twice_enrolled(n, sg, N, T):
    A = born(n, sg, N, T, most(T))
    cands = candidates(A, 4, {1, 2}, told=lambda x: dict(code=0))
    for x in cands:
        n.post(x.enrol(told=A.c["hash"], K=A.K, code=CODE, orders=(1, 2)))
        if x.corrupt:
            x.read()
    move(move(A, 4, 3, (), cands=cands), 4, 3, {1, 2}, o=2)
    return n.falls(False)


def named_twice(n, sg, N, T):
    A = born(n, sg, N, T, most(T))
    c = candidates(A, 3, {1, 2})
    approve(A, describe(A, c + c[2:], 3)), deals(A)
    return n.falls()


def copier(n, sg, N, T, how):
    """A cheater posts the ML-KEM key of an honest place as its own."""
    A = born(n, sg, N, T, most(T))
    h = candidates(A, 1, ())[0]
    def told(x):
        x.lie |= dict(ek=h.ek if how == "alone" else A.p[T].ek) if x.name.startswith("B2.") else {}
        return {}
    C = {1, 2, 3} if how == "alone" else {1, 2}
    cands = candidates(A, 4, C, told=told)
    B = move(A, 4, 3, C, cands=cands)
    return n.falls() if how == "alone" or not B.name else serves(B, [1, 3, 4]) and move(B, 4, 3, {1, 2}, o=2) and n.falls(False)


def sized(n, sg, N, T, how):
    if how == "set":
        A = first(n, sg, N, 3, (), kset=("narrow", 3))
        keygen(A)
        B = move(A, 5, 4, ())
        return all(erase(A)) and greet(B) and all(batch(B, S, seeded(B, S)) is None for S in map(list, combinations(B.good, 4)))
    A = born(n, sg, N, T, ())
    if how == "wrap":
        B = move(A, 9, 2, {2})
        return B.name and greet(B) and (run := batch(B, [9, 2], None, num=lambda i: i % 8)) is not None and sign(B, [9, 2], run) and n.falls()
    if how == "few":
        return ends(A, cands=candidates(A, 2, ()) + [None, None])
    return ends(A, 3, 4) if how == "above" else ends(A, 3, 1) or n.falls(False)


def public(n, sg, N, T, how):
    """New places sign on false public data."""
    A = born(n, sg, N, T, most(T))
    pub, table = A.some()["public"], sg == "graupel" and flow(32, "shifted table") or None
    false = (pub[0], H64("table", table)) if table else (flow(32, "other rho"), pub[1])
    more = dict(named=dict(desc=dict(key=keyhash(false)), public=false, table=table), told=dict(public=false, table=table), table=dict(table=table), set=dict(desc=dict(kset=("lopsided", CAP))))[how]
    B = move(A, 4, 3, {1, 2}, **more)
    return B.h(3) and serves(B, [1, 2, 3]) and n.falls()


def lower(n, sg, N, T):
    B = move(born(n, sg, N, T, most(T)), 4, 3, {1, 2}, o=5)
    move(B, 4, 3, {1, 2}, o=1)
    return n.falls(False)


def respent(n, sg, N, T):
    A = born(n, sg, N, T, most(T))
    d = describe(A, candidates(A, 4, {1, 2}), 3)
    approve(A, d, [T])
    return bool(A.p[T].approve(name=A.name, view=n.board, desc=d))


def forked(A, lists, T2):
    """Two boards with one description each under one order number. Each has the approval of one honest place."""
    out = []
    for h, cands in zip(A.good, lists):
        b, d = list(A.net.board), describe(A, cands, T2, A.c["o"] + 1)
        approve(A, d, A.bad + [h], b)
        out.append((b, d, cands))
    return out


def rolled(n, sg, N, T, how):
    """One honest dealer loses its note between two boards."""
    A = born(n, sg, N, T, most(T))
    if how == "write":
        A = move(A, 4, 3, {1, 2})
        late = greet(A, skip={(3, 4)})[4]
    c, h = candidates(A, 4, {1, 2}, (1, 2, 3)), A.good[0]
    one, two = forked(A, [c, c[:2] + c[:1:-1]], 3)
    if how == "write":
        A.p[h].take_greeting(name=A.name, post=late, later=True)
    deals(A, [h], one[0])
    A.p[h].write_late() if how == "write" else A.p[h].restart()
    deals(A, [h], two[0])
    return n.falls()


def false_body(n, sg, N, T):
    A = born(n, sg, N, T, {1})
    body = dict(A.some()["body"])
    body["off"] = [body["off"][0] + D] + body["off"][1:]
    A.p[1].lie |= dict(off=body["off"][0], share=A.h(1)["share"] + D)
    return ends(A, body=body, name=A.name)


def moved_index(n, sg, N, T): return ends(born(n, sg, N, T, ()), index=lambda k: k % 4 + 1)


def false_open(n, sg, N, T): return ends(born(n, sg, N, T, ()), open=lambda k: {j: [k] * (j == 1 and k > 2) for j in range(1, N + 1)})


def kept_word(n, sg, N, T, how):
    """A new place takes an open set or the sizes of its group key from the keepers of the board."""
    A = born(n, sg, N, T, most(T))
    B = move(A, 4, 3, {1, 2}, dealers=A.good + A.bad, **(dict(open={j: [3] * (j == T) for j in A.p}) if how == "open" else dict(sizes=(2, 4))))
    return B.h(3) and serves(B, [1, 2, 3] if how == "open" else [1, 3]) and n.falls(how != "open")


def two_claims(n, sg, N, T, many=False):
    """One new place claims two outputs of a fork, or with many each output that holds the deal of place T, and deals from each share."""
    A = born(n, sg, N, T, most(T))
    cands = candidates(A, 4, {1, 2})
    data, d = A.some(), describe(A, cands, 3)
    approve(A, d)
    posts = {i: deals(A, [i], list(n.board))[0] for i in A.p}
    for S in [S for S in combinations(A.p, T) if T in S] if many else (A.good + A.bad[1:], A.good[:1] + A.bad):
        b = n.board + [posts[i] for i in S]
        keep = [x.cand for x in cands]
        B = claims(A, d, cands, data, b)
        for x, c in zip(cands, keep):
            x.cand = c if x.corrupt else x.cand
        if B.h(3):
            approve(B, describe(B, candidates(B, 4, {1, 2}, (2,), board=b), 3, 2), [1, 2, 3], b), deals(B, [3], b)
    return n.falls(many)


def late_read(n, sg, N, T, how):
    A = born(n, sg, N, T, most(T)) if how != "tree" else dealt(n, N, T, most(T))
    if how == "coins":      # a holder is read beside one cheater of its committee, after a deal on a dropped description
        c = candidates(A, 5, {1, 2})
        approve(A, describe(A, c[:4], 3, 1)), deals(A, [T])
        B = move(A, 4, 3, (), o=2, cands=c[1:])
        assert B.h(2) and not n.falls(False)
        B.p[2].read()
        return n.falls()
    S = list(A.p)
    sign(A, S, batch(A, S, None))
    move(A, 4, 3, {1, 2}), erase(A)
    assert A.p[T].gone
    A.p[T].read()
    return n.falls()
