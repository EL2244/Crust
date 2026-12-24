"""Plays for rows_move_toy.py on the tests of Tables A to D: a lying coordinator names lists, keys, sets, numbers and names of its own choice."""
from _rows_move_plays import *


def wrong(net): return {y: (v + 1) % net.S.ring[y].m for y, v in net.key.items()}
def stores(K): return any(K.p[j].rows for j in K.good)
def moves(A, B, r, sets=None): return r.ahead(sets) and r.hear(7, "commit", set(r.sets[0])) and r.each(offset, set(r.sets[0])) and falls(A, B)


def strangers(net, N, f, C, side):
    """The other list of a resharing is one of cheaters, which no block names."""
    A = born(net, N, f, C)
    Z = Com(net, 1, N, f, range(1, N + 1), named=False)
    if side == "new":
        reshare(A, Z, A.kid)
        return falls(A, Z)
    B = Com(net, 2, N, f, C)
    for j, V in shared(Z, wrong(net), b"z").items():
        Z.p[j].rows[b"R"] = dict(row=None, sheet=None, point=V, key=net.gen["key"])
    R = reshare(Z, B, b"R")[0]
    return bool(R) and not true(B, R, net.key)


def ghost(net, N, f, C, how):
    """A cheater stands in for an honest new place, under keys that the invitation brings, or with no invitation and leaves under a signature of its own."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    h = B.good[0]
    x, n = Place(B, h, True), 128 + h
    if how == "keys":
        r = Rows("rows", B, B.all, A, A.all, A.kid, 0, dict(keys={n: (x.ek, x.vk)}))
        r.who[n] = x
    else:
        r = Rows("rows", B, [j for j in B.all if j != h], A, A.all, A.kid, 0)

        def listed():
            r.who[n] = x
            r.zero = {l: p.zero(r.inv, l) for l, p in r.who.items()}
            return sorted(l for l, p in r.who.items() if p.one(r.key(l), r.zero) is not None)
        r.greet = listed
    done = r.ahead() and r.hear(7, "commit", r.sets[0]) and r.each(offset, r.sets[0])
    x.read()
    return bool(done) and falls(A, B)


def twice(net, N, f, C):
    """The invitation holds one more number on the new side, which is no line. A cheater plays it under the keys that all can use."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    r = Rows("rows", B, B.all, A, A.all, A.kid, 0)
    x = r.who[129 + N] = Place(B, N + 1, True)
    x.dk, (x.ek, x.vk), x.signer = ZERO, net.filler, lambda m: flow(32, "sig", ZERO, m)
    r.inv["invite"], r.skips = sorted(r.who), True
    return moves(A, B, r)


def copied(net, N, f, C):
    """After a resharing a second run hands on other ciphertexts under the true leaves, and the disputes go to the senders."""
    A, B, R = moved(net, N, f, C, C)
    r = Rows("rows", B, B.all, A, A.all, A.kid, 1)
    zero = {n: p.zero(r.inv, n) for n, p in r.who.items()}
    bent = {n: dict(m, out={l: (H(v)[:32], *v[1:]) for l, v in m["out"].items()}) for n, m in zero.items()}
    said = {j: p.one(r.key(j), bent) or {} for j, p in r.who.items()}
    [r.who[i].coins(r.key(i), j, sig) for j, x in said.items() for i, sig in x.items()]
    return falls(A, B)


def sets(net, N, f, C, how, runs=1):
    """The old set of a task repeats a cheater or has f places, or the degree of the rows comes from the coordinator."""
    A, B, c = born(net, N, f, C), Com(net, 1, N, f, C), sorted(C)
    for h in A.good[:runs]:
        r = Rows("rows", B, B.all, A, A.all, A.kid, 0, dict(numbers=dict(g=0)) if how == "degree" else {})
        r.skips, old = True, A.all if how == "degree" else tuple(sorted([h] + (c[1:] if how == "short" else c + c[:1] * f)))
        out = moves(A, B, r, (old, tuple(128 + j for j in B.all)))
    return out and falls(A, B, whole=runs > 1)


def fewer(net, N, f, C):
    """Resharings from more than f and fewer than T old places, the cheaters among them. The shares of the offset leave."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    for honest in (x for k in range(1, A.T - f) for x in combinations(A.good, k)):
        r, old = Rows("rows", B, B.all, A, A.all, A.kid, 0), tuple(sorted(C | set(honest)))
        r.skips = True
        assert r.ahead((old, tuple(128 + j for j in B.all))) and r.hear(7, "commit", old) and all(r.each(offset, old).values())
    return falls(A, B)


def long(net, N, f, C):
    """A new cheater lists a row of higher degree, and an absent place repairs."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    u, new = B.good[0], [j for j in B.all if j not in B.good[:f]]
    B.p[min(C)].lie = {"long row": {u}, "hash": {u}, "cell": True}
    r = Rows("rows", B, new, A, A.all, A.kid, 0)
    R = r.ahead() and r.after()
    repair(B.p[u], new[:f + 1])
    return bool(R) and R in B.p[u].rows and not true(B, R, net.key)


def asked(net, N, f, C, how):
    """A request draws a cell toward a line that is not corrupt, under a key that the cheaters can use."""
    A = born(net, N, f, C)
    u = min(set(A.all) - C)
    B = Com(net, 1, N, f, C, fillers={u} if how == "filler" else ())
    R, Z = reshare(A, B, A.kid)[0], Com(net, 2, N, f, {u})
    x = Z.p[u]
    for j in set(B.good) - {u}:
        answer(B.p[j], dict(dsc=(Z if how == "list" else B).dsc, asker=u, names=(R,), nc=ZERO, ct=ZERO), dict(key=(x.ek, x.vk)))
    return falls(A, B, Z)


def claimed(net, N, f, C, how):
    """Old places erase on false claims, while the next list stores nothing."""
    A = born(net, N, f, C)
    rest = sorted(set(A.all) - C)
    B, D, E = (Com(net, e, N, f, X) for e, X in ((1, C), (2, rest[:f]), (3, rest[f:2 * f])))
    for p in (A.p[j] for j in A.good):
        p.see(A, B)
        for K in (B, D, E):
            for o in K.p.values():
                o.lie = dict(claims=[(B.dsc, b"R", net.gen["key"])])
                if how == "list":
                    ask(p, o, [])
                elif how == "line":
                    B.p[min(C)].lie = dict(o.lie, line=o.j)
                    ask(p, B.p[min(C)], [])
                elif K is B:
                    file(p, request(p, B, o.j, []), dict(claims=o.lie["claims"], ct=None, cells={}), ZERO)
        settle(p)
    return all(A.p[j].gone for j in A.good) and not stores(B)


def outside(net, N, f, C):
    """A padded load on eight of nine lines of a plane, whose list of preparers holds the line that is no member. The hidden piece has the weight zero in the sum of the honest terms."""
    K = born(net, N, f, C, cover=LINES)
    req = order(K, K.kid, setup(K, "cover", K.all[:8])[0], (1, 2, 4, 5, 6, 7, 8, 9))
    req["salts"][9] = ZERO
    [join(K.p[j], req) for j in req["M"][:-1]]
    return falls(K)


def forced(net, N, f, C):
    """A certificate of the padded load that repeats one cheater."""
    K = born(net, N, f, C)
    load_padded(K, K.kid, K.su, K.all, change=True, force=True)
    req, D, cert = K.last
    return any(take(K.p[j], req, D, list(cert.items()) * N) for j in K.good)


def start(net, N, f, C, how, kind):
    """The first key on a set-up of another kind. A load on a whole set-up or a release follows."""
    K = Com(net, 0, N, f, C, cover=FANO)
    su = setup(K, kind)[0]
    if su and how == "dealt":
        kid, pts, got = hand(K, su, net.key, b"dealer")
        [net.show(pts[c]) for c in C]
        if all(got.values()) and publish(K, kid):
            [release(p, kid, su, 0) for p in K.p.values()]
    elif su and (kid := generate(K, su, net.key)) and kind != "pairs":
        show(K, setup(K)[0], kid)
    return falls(K)


def second(net, N, f, C, how):
    """A second dealer copies rho and t. It comes first under a copied name, or it deals a false key to all, before genesis or after it. Or a second key generation gives other rho and t."""
    K = Com(net, 0, N, f, C)
    su = setup(K)[0]
    if how == "name":
        kid, _, _ = hand(K, su, net.key, b"dealer", [j for j in K.all if j != K.good[0]])
        net.show(hand(K, su, {y: 0 * v for y, v in net.key.items()}, b"liar", K.good[:1], kid)[1][K.good[0]])
        K.p[K.good[0]].firsts.setdefault(kid, (b"rho and t", K.S.read({j: K.p[j].firsts[kid][1] for j in K.good[1:f + 2]}, K.good[0])))      # the true deal comes late
        publish(K, kid), show(K, su, kid)
        return falls(K)
    false = hand(K, su, wrong(net), b"liar")[0] if how == "before" else None
    late = how == "late" and all(joins(p, su) for p in K.p.values())      # a second key generation, which passes after genesis
    generate(K, su, net.key)
    if late:
        false = b"second"
        [passed(K.p[j], false, b"other", V) for j, V in shared(K, wrong(net), false).items()]
    false = false or hand(K, su, wrong(net), b"liar")[0]
    B = Com(net, 1, N, f, C)
    R = sum(false in p.rows for p in K.p.values()) >= K.T and reshare(K, B, false)[0]
    turn(K, B)
    return bool(R) and not true(B, R, net.key) and not stores(K)


def kept(net, N, f, C, how):
    """One honest machine is read after its place is erased. It held a cell that waited for others, or keys of nodes beside a load."""
    u = min(set(range(1, N + 1)) - C)
    A, B, R = moved(net, N, f, C, C, absent={128 + u} if how == "cell" else ())
    ask(B.p[u], B.p[B.good[1]], [R]) if how == "cell" else load(B, R, setup(B)[0])
    D = Com(net, 2, N, f, C)
    reshare(B, D, R), turn(B, D)
    assert all(B.p[j].gone for j in B.good) and not falls(A, B, D)
    for j in [u] if how == "cell" else B.good:
        known = set(net.known)
        B.p[j].read()
        if net.fixes():
            return True
        net.known = known


def again(net, N, f, C):
    """The chain names A again after B. The answers of B reach A late."""
    A, B, R = moved(net, N, f, C, C)
    held = [(p, q, answer(o, q)) for p in A.p.values() for o in B.p.values() for q in [request(p, B, o.j, [])]]
    for p in B.p.values():
        p.see(A, B, A), [ask(p, o, []) for o in A.p.values()], settle(p)
    for p, q, a in held:
        p.see(A, B), file(p, q, *a), settle(p)
    return not stores(A) and not stores(B)


def elsewhere(net, N, f, C):
    """A release under the first key, with masks from a set-up on the Fano plane."""
    K = born(net, N, f, C, cover=FANO)
    su = setup(K, "cover", K.all)[0]
    [release(p, K.kid, s, 0) for p in K.p.values() for s in (K.su, su)]
    return falls(K)


def framed(net, N, f, C):
    """Signed values of an account under a key on the Fano plane, read at the degree f."""
    K, R = born(net, N, f, C, cover=FANO), Ring(Q)
    su = setup(K, "cover", K.all)[0]
    kid, j, out = load_padded(K, K.kid, su, K.all), K.good[0], []
    true_ = {j: R.draw(1, b"", 0) * 0, **{x: R.draw(1, b"v", x) for x in (11, 12, 13)}}
    for honest in (K.good[1:f + 2], K.good[1:]):
        v = {l: R.read(true_, l) for l in honest}
        v |= {c: R.read(dict(list(v.items())[:f + 1]), c) for c in C}
        out.append(judge(net, K.dsc, kid, ("padded", K.last[:2], K.p[j].admitted[su]), j, {l: (x, K.p[l].sign("value", (kid, j, x))) for l, x in v.items()}, f))
    return any(out)


def lifted(net, N, f, C):
    """A value modulo 2^16 whose points are held modulo 2^17, in a slot. One account of a cheater reads them under a veil. Gives True if the answers rule out a value."""
    A, B, U0, rng = Ring(2 ** 17, 4), Ring(2 ** 16, 4), tuple(sorted(C)), net.rng
    s, x = int(rng.integers(-4, 5)), {U: int(rng.integers(2 ** 16)) for U in combinations(range(1, N + 1), f)}
    D, R, veil = (s - sum(x.values())) % 2 ** 16, B if "lift" in net.drop else A, rng.integers(0, 2 ** 17, (1, 4))
    held = lambda x, l: (R.lift(np.array([D])) + sum(R.times(R.lift(np.array([v])), R.weight(U, l, N + 1)) for U, v in x.items() if l not in U)) % R.m
    y = {l: held(x, l) + A.times(veil, A.weight(U0, l, N + 1)) for l in range(1, N + 1) if l not in C}
    for g in range(-4, 5):
        w = [A.times((v - held({**x, U0: (x[U0] + g - s) % 2 ** 16}, l)) % A.m, A.inv(A.weight(U0, l, N + 1))) for l, v in y.items()]
        if any((v != w[0]).any() for v in w):
            return True


def table(both, seven):
    real, two = dict(real=True), dict(vals=2)
    return (("view", "the new list stands in the view: the key goes to strangers", both(strangers, "new"), {}), ("view", "the old list stands in the view: a false key is stored", both(strangers, "old"), real),
            ("peer keys", "keys of peers from the description: the key shows", both(ghost, "keys"), {}),
            ("lines, held", "invited numbers are lines, no value is read that is not held: a cheater gets a second row, and the key shows", both(twice), dict(size=2500)), ("formed leaf", "a place forms the leaf from the values that came: kept coins open, and the key shows", both(copied), dict(size=2500)),
            ("listed, leaf, held", "a listed peer was invited, its leaf is signed, no value is read that is not held: the key shows", both(ghost, "none"), {}),
            ("rising", "a set holds each line once: a sum on the key shows", both(sets, "repeat"), two), ("old size, held", "T old places, no value is read that is not held: among f the mask is zero, and the key shows", both(sets, "short"), {}),
            ("numbers", "degrees from the description: the key shows", both(sets, "degree"), {}),
            ("row degree", "a listed row has degree f': a false point is stored", both(long), real),
            ("asker key", "the key of an asker from the description: the key shows", both(asked, "key"), {}), ("own list, asker list", "answers on the own list only, the key of an asker from the own list: the same", both(asked, "list"), {}),
            ("lines", "no cell toward a filler: the same", both(asked, "filler"), {}),
            ("answer tag", "the tag on an answer: the key is lost", both(claimed, "tag"), {}), ("line said", "a claim counts for the line that was asked, not for one that the answer names: the same", both(claimed, "line"), {}),
            ("asked list, asked line", "claims name the list that was asked, and count for the line that was asked, not for its index in the list that they name: the same", both(claimed, "list"), {}),
            ("distinct", "confirmations of distinct lines: a false offset is stored", both(untrue, "again"), real), ("distinct", "distinct signers of a bare load: a false shift is taken", both(shifted, "again"), real),
            ("distinct", "distinct signers of a padded load: the same", both(forced), real), ("degree", "f values beside the shift: the same", both(shifted, "long"), real),
            ("in L, held", "preparers are members, no value is read that is not held: the key shows on eight of nine lines of a plane", [lambda n, C=C: outside(n, 9, 2, C) for C in ({4, 5}, {4, 6}, {5, 6})], {}),
            ("first kind", "key generation on a whole set-up: on the Fano plane the next load shows the key", seven(start, "made", "cover"), {}), ("first kind", "a deal on a whole set-up: a release shows it", seven(start, "dealt", "cover"), {}),
            ("kinds, first kind", "both tests of the kind: on pairs key generation shows the key", seven(start, "made", "pairs"), {}), ("kinds, first kind", "the same for a deal and a release", seven(start, "dealt", "pairs"), {}),
            ("form kid", "a place forms the name of a dealt key: the key shows", both(second, "name"), {}), ("one key, no other first", "other keys go at genesis, no other first key is a stored sharing: a false key moves on, and the true one is lost", both(second, "before"), real),
            ("before genesis, no other first", "no deal after genesis, with the second rule: the same", both(second, "after"), real),
            ("store first, no other first, share key", "no key generation passes after genesis, with the second rule and the test of rho and t against the own share: the same", both(second, "late"), real),
            ("erase cells", "waiting cells go: one late read gives the key", both(kept, "cell"), dict(size=3000)), ("erase nodes", "keys of nodes go: the same", seven(kept, "nodes"), dict(size=4000)),
            ("first votes", "erasure reads first votes: the key is lost", both(again), dict(size=2500)),
            ("own setup", "a working key serves on its set-up: a release shows the key", seven(elsewhere), {}),
            ("lift", "points modulo a larger power come from pieces: an account shows a value", seven(lifted), {}),
            ("judge forms", "a judge forms the degree: an honest place is named", seven(framed), real),
            ("auth commit", "all tags before the share is read, in two runs on two honest places: all values of a key of five show", both(early, "before", 2), dict(vals=5, size=4000)),
            ("senders", "a list holds all senders of its round: the same", both(early, "one", 2), dict(vals=5, size=4000)),
            ("rising", "a set holds each line once: the same for a key of six", both(sets, "repeat", 2), dict(vals=6, size=4000)))


def idle(both, seven): return (("old size", "T old places, among more than f, where the shares of the offset leave", both(fewer), dict(size=6000)),)
