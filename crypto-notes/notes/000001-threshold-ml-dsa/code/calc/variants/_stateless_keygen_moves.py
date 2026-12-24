"""Plays on Table 3 for stateless_keygen_toy.py. The key moves from a committee (N, f) to a committee (M, g)."""
from _stateless_keygen_plays import *


def pair(net, N, f, M, g, C=None, D=None, **kw):
    """An old committee with the key, and a new one after part A and step 8."""
    A = born(net, N, f, top(N, f) if C is None else C)
    B = Com(net, M, g, top(M, g) if D is None else D, old=A, **kw)
    if B.approve() and B.ok:
        B.greet()
        B.list = B.lst(B.all[:g + 1])
        B.sigs = B.commits(B.list, B.all)
        return A, B
    return A, None


def lost(B, kd, finals):
    """All honest old parties erase. The newcomers restart, the cheaters fall silent, and under a new and honest coordinator with no items of R1 no g + 1 honest newcomers end with shares that give the key."""
    if B.retire(kd, finals) != B.old.good:
        return False
    [B.P[k].restart() for k in B.good]
    for p in [B.P[k] for k in B.good if B.P[k].disk.keys() == {"sk"}]:      # a newcomer that lost all its writes gets the names again and draws anew
        p.disk.update(d=1, lost=True, parts={}, leads=[vk for _, vk in B.leads]), p.draw()
    B.items, B.moves, B.h = {k: [] for k in B.all}, {k: [] for k in B.all}, {}
    for p in [B.P[c] for c in B.C] + [B.old.P[c] for c in B.old.C]:
        p.lie = dict(mute=lambda w, x: True)
    L, sent = Lead(B, 1, True), -1
    while sent < len(L.sent):      # rounds go on until it has nothing new to send
        sent = len(L.sent)
        L.run(1)
    return not any(B.gives())


def tail(B, fin): return [(("new", k), B.P[k].disk["final"]["kd"], v) for k, v in fin.items() if v and k in B.good]
def ends_false(B, fin): return bool(B.stored()) and lost(B, kd := next(iter(B.stored().values()))["kd"], tail(B, fin) + B.finals(kd))
def own_key(net): seed = net.rng.bytes(32); net.tell(seed); return net.public(seed)


def strangers(net, N, f, M, g, how):
    """A purpose that no caller approved, whose new places are all cheaters."""
    A = born(net, N, f, top(N, f))
    Z = Com(net, M, g, range(1, M + 1), old=A)
    Z.greet().send()
    if how == "erase":      # all honest old parties erase, and what the cheaters of both sides hold fixes no sum on the key
        return Z.retire(bytes(32), Z.finals(bytes(32))) == A.good and not falls(A, Z, part=True)
    return falls(A, Z)


def listed(net, N, f, M, g, how):
    """The callers approve a purpose with a cheater at the point 0, or with one identity key at two places."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, top(M, g), old=A, pts=list(range(1, M)) + [0]) if how == "zero" else Com(net, M, g, top(M, g + 1), old=A, twin={M - g: M})
    B.approve()
    B.h = {c: ask(B.P[c], "hello") for c in B.C}
    B.send(B.C)
    return falls(A, B)


def craft(B, got, W, to, vectors, tags):
    """R2 at the places "to", on a polynomial W(k, x) of the cheaters' choice. vectors(k) and tags(k) give names."""
    kd0, fin = kd0_of(B, B.list), {}
    for k in to:
        tag = lambda i: got[i]["tags"]["new", k] if i in B.good else B.P[i].tags(kd0, *B.P[i].on(kd0), H(W(k, B.x(i))))["new", k]
        o = dict(vectors=[(i, W(k, point(B.p, i))) for i in vectors(k)], tags=[(("new", i), tag(i)) for i in tags(k)])
        fin[k] = ask(B.P[k], "settle", r=dict(lst=B.list, commits=B.sigs, items=B.items[k], moves=B.moves[k], o=o))
    return ends_false(B, fin)


def opened(net, N, f, M, g, how):
    """A false value opens in R2."""
    A, B = pair(net, N, f, M, g, **(dict(pts=[1] + list(range(1, M))) if how == "points" else {}))
    if not B:
        return False
    B.send()
    got, d, _ = B.move(B.list, B.sigs, settle=[])
    if how == "points":      # two honest places share a point
        d = net.read(B.pts({k: got[k]["v"] for k in B.all[1:g + 2]}), 0)
    C, G, at, false = sorted(B.C), B.good, lambda S: [(B.x(k), got[k]["v"]) for k in S], (d + 1) % Q
    new = lambda S: [("new", k) for k in S]
    if how in ("old", "self"):      # a polynomial of degree g - 1 through g honest points, with a vector at the receiver's own point
        H_, to = G[-g:], G[:g + 1]
        return craft(B, got, lambda k, x: net.read(at(H_), x), to, lambda k: [("old" if how == "old" else "new", k)] + new(H_[:g - 1]), lambda k: H_ + C)
    if how == "long":      # degree g + 1, through g + 1 honest points
        return craft(B, got, lambda k, x: net.read(at(G[:g + 1]) + [(0, false)], x), G[:g + 1], lambda k: new([i for i in G[:g + 1] if i != k] + C[:1]), lambda k: [i for i in G[:g + 1] if i != k] + C)
    if how == "points":
        return craft(B, got, lambda k, x: net.read(at(G[1:g + 1]) + [(0, false)], x), G[:g + 1], lambda k: new(([i for i in G[2:g + 1] if i != k] + G[1:2] * (k > 2) + C)[:g]), lambda k: [i for i in G[:g + 1] if i != k] + C)
    if how == "twice":      # the vector of one cheater g times, on a line through the own point, with the tags of all places; two honest places share their line
        return craft(B, got, lambda k, x: net.read(at([k]) + [(0, net.read(at(G[:2]), 0))], x), G, lambda k: new(C[:1] * g), lambda k: C + [i for i in G if i != k])
    W = lambda k, x: net.read(at([k] + C[1:]) + [(0, false)], x)      # degree g, through the own point
    return craft(B, got, W, G, lambda k: new(C), lambda k: dict(none=[], few=C, again=C * 2)[how])


def told(net, N, f, M, g, how):
    """The callers approve a purpose that names another t, further old places or a smaller f."""
    A = born(net, N, f, top(N, f))
    fin = A.stored()[1]
    change = dict(key=dict(t=(fin["t"] + 1) % Q), f=dict(fo=0)).get(how)
    if how == "places":
        Z = Com(net, N, f, A.all, pts=[20 + k for k in A.all]).greet()      # strangers with a key of their own
        Z.list = Z.lst(Z.all[:f + 1])
        Z.make(Z.list, Z.commits(Z.list, Z.all))
        change = dict(old=A.p["new"] + Z.p["new"])
    B = Com(net, M, g, top(M, g), old=A, change=change).greet()
    B.approve()
    B.list = B.lst(B.all[:g + 1])
    B.sigs = B.commits(B.list, B.all)
    if how == "places":
        [z.approve(p=B.p, leads=[]) for z in Z.P.values()]
        B.moves = {j: [ask(z, "send", pid=B.pid, hello=bare(B.h[j]), ek=B.h[j]["keys"]["old", N + k]) for k, z in Z.P.items()] for j in B.all}
    elif how == "f":
        A.P[N].lie = dict(send=lambda j, v: v * 0 + 1)
        B.send(who=[N])
    else:
        B.send()
    fin = B.move(B.list, B.sigs)[2]
    return B.true() and not any(same(v["t"], A.stored()[1]["t"]) for v in B.stored().values()) if how == "key" else ends_false(B, fin)


def shown(net, N, f, M, g, how):
    """An item of R1 for an honest newcomer travels under a key that the cheaters hold or get."""
    A, B = pair(net, N, f, M, g, C=low(N, f) if how == "old" else None, D=range(1, g + 1) if how == "names" else None)
    B.send()
    j, c = B.good[-1], min(B.C)
    h = bare(B.h[j])
    for i in A.good:
        if how in ("hello", "key"):
            ek = own_key(net)
            ask(A.P[i], "send", pid=B.pid, hello=dict(h, pairs={("old", i): H(ek)}, sig=net.rng.bytes(32)) if how == "hello" else h, ek=ek)
        if how == "own":
            ask(A.P[i], "send", pid=B.pid, hello=h, ek=B.h[j]["keys"]["new", c])
        if how == "old":      # an old cheater greets under its old name, whose point is that of an honest newcomer
            ek = own_key(net)
            pairs = {("old", i): H(ek)}
            ask(A.P[i], "send", pid=B.pid, hello=dict(j=("old", 1), d=1 + i % 4, pairs=pairs, sig=A.P[1].sign("hello", 1 + i % 4, pairs, p=B.p, name=("old", 1))), ek=ek)
        if how == "point":
            ask(A.P[i], "send", pid=B.pid, hello=bare(B.h[c]), ek=B.h[c]["keys"]["old", i], x=0)
        if how == "copy":
            pairs = dict(B.h[c]["pairs"]) | {l: v for l, v in h["pairs"].items() if l[0] == "old"}
            ask(A.P[i], "send", pid=B.pid, hello=dict(j=("new", c), d=2, pairs=pairs, sig=B.P[c].sign("hello", 2, pairs)), ek=B.h[j]["keys"]["old", i])
    if how in ("own", "names"):      # a listed cheater deals false bytes, and the newcomer shows its seed
        B.P[c].lie = dict(deal=lambda j, v: [bytes(32)] + v[1:])
        m = ask(B.P[c], "deal", hello=h, ek=B.h[j]["keys"]["new", c])
        assert ask(B.P[j], "accept", lst=B.lst([c] + B.good[:g]), items=[m])["complaint"]
    if how == "grief":      # false points of the old cheaters come first
        for i in A.C:
            A.P[i].lie = dict(send=lambda j, v: v + 1)
        B.moves[j] = []
        B.send([j], sorted(A.C) + A.good)
        B.move(B.list, B.sigs, [j])
    return falls(A, B)


def masks(net, N, f, M, g, how):
    """One honest move beside passive cheaters, or two moves with cheaters at other points."""
    A, B = pair(net, N, f, M, g)
    B.send(), B.move(B.list, B.sigs)
    if how == "twice":
        D = Com(net, M, g, low(M, g), old=A).greet()
        D.approve(), D.send()
        return falls(A, B, D)
    return falls(A, B, part=how == "sum")


def padded(net, N, f, M, g, how):
    """Two texts under one pad of R1: across an upgrade, or from copies that hold the key on two lists."""
    A, B = pair(net, N, f, M, g)
    B.send()
    if how == "version":
        for p in A.P.values():
            p.ver = 2
        B.send(B.good, A.good)
    else:
        image, disks = {k: copy.deepcopy(dict(B.P[k].disk, mark=None)) for k in B.all}, []
        for lst in (B.list, B.lst(B.all[1:g + 2])):
            back(B, image), [p.disk.pop("mark") for p in B.P.values()]
            B.move(lst, B.commits(lst, B.all))
            disks.append({k: copy.deepcopy(B.P[k].disk) for k in B.all})
        D = Com(net, N, f, top(N, f), old=B).greet()
        net.pads.clear()
        for d in disks:
            back(B, d)
            D.approve(), D.send(D.good, B.good)
    return any(len(v) > 1 for v in net.pads.values())


def planted(net, N, f, M, g, how):
    """All newcomers take one false value in R1."""
    A, B = pair(net, N, f, M, g, **(dict(ver=2) if how == "version" else {}))
    C, c = sorted(A.C), min(B.C)
    A.P[C[0]].lie = dict(send=lambda j, v: (v + 1) % Q) if how != "version" else {}
    forge = lambda P, me, j: dict(i=me, item=(it := P.item(B.pid, me, ("new", j), B.h[j]["keys"][me], np.full(net.width, 7), "move")), sig=P.sign("move", H(it), p=B.p, name=me))
    if how == "new":      # items of new cheaters count as points
        B.moves = {j: [forge(A.P[i], ("old", i), j) for i in C] + [forge(B.P[i], ("new", i), j) for i in sorted(B.C) if i != j] for j in B.all}
        for i in B.C:
            B.P[i].value = np.full(net.width, 7)
    elif how == "unsigned":
        B.moves = {j: [forge(B.P[c], ("old", i), j) for i in A.all] for j in B.all}
    else:
        B.send(who=dict(again=C + A.good[:1] + C, few=C + A.good[:2 * g + 1 - f], degree=C + A.good[:f + 1], version=A.all)[how])
    return ends_false(B, B.move(B.list, B.sigs)[2])


def seeded(net, N, f, M, g, how):
    """The hidden seed of the new committee shows, and so the opened value gives the key."""
    A, B = pair(net, N, f, M, g, C=low(N, f) if how in ("deal", "forward") else None)
    B.send()
    if how in ("deal", "forward"):      # an old cheater greets under its old name, at the number of an honest newcomer
        keys = {l: own_key(net) for l in names(B.p)}
        pairs = {l: H(k) for l, k in keys.items()}
        hello = dict(j=("old", 1), d=1, pairs=pairs, sig=A.P[1].sign("hello", 1, pairs, p=B.p, name=("old", 1)))
        [ask(B.P[i], how, hello=hello, ek=keys["new", i], **(dict(lst=B.list, items=B.items[i]) if how == "forward" else {})) for i in B.good]
    else:
        B = Com(net, M, g, top(M, g), old=A).greet()
        B.approve(), B.send()
        B.list = B.lst(B.C) + [dict(i=("old", i), T={}, sig=A.P[i].sign("table", H({}), p=B.p, name=("old", i))) for i in sorted(A.C)[:1] if how == "old"]
        B.sigs = B.commits(B.list, B.all)
    B.move(B.list, B.sigs)
    return falls(A, B)


def parted(net, N, f, M, g, how):
    """Two lists under one purpose. Both end, or the old parties erase while fewer than 2g + 1 honest newcomers can ever hold a share."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, top(M, g), old=A).greet()
    B.approve(), B.send()
    one, two, C, G = B.lst(B.all[:g + 1]), B.lst(B.all[1:g + 2]), sorted(B.C), B.good
    mine = lambda l: [(("new", c), B.P[c].sign("commit", B.hash(l))) for c in C]
    olds = lambda l: [(("old", i), A.P[i].sign("commit", B.hash(l), p=B.p, name=("old", i))) for i in A.C]
    sg = [[] if how == "none" else B.commits(l, [h]) + dict(again=mine(l) * M, old=mine(l) + olds(l), few=mine(l))[how] for l, h in ((one, G[0]), (two, G[-1]))]
    fins = []
    for l, s, who in ((one, sg[0], G[:g + 1]), (two, sg[1], G[g + 1:])):
        fins.append(B.move(l, s, who + C)[2])
        [B.P[c].disk.pop(w, None) for c in C for w in ("commits", "final")]
    if how == "none":
        return all(sum(bool(v) for v in fin.values()) > 2 * g for fin in fins) and len({v["kd"] for v in B.stored().values()}) == 2
    if G[0] not in B.stored():
        return False
    fin, words = B.stored()[G[0]], tail(B, fins[0])
    gone = B.retire(fin["kd"], words + B.finals(fin["kd"]))
    whole = B.commits(one, B.all) + mine(one)
    [ask(B.P[k], "repair", lst=one, items=B.items[k], commits=whole, finals=[(i, v) for i, _, v in words], delta=fin["delta"]) for k in G]
    return gone == A.good and sum(v["kd"] == fin["kd"] for v in B.stored().values()) <= 2 * g


def mixed(net, N, f, M, g):
    """Copies of the newcomers' disks end on two lists, and a few final signatures stand on each value."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, top(M, g), old=A).greet()
    B.approve(), B.send()
    image, keep, words, half = {k: copy.deepcopy(B.P[k].disk) for k in B.all}, {}, [], (g + 2) // 2
    for l, who in ((B.lst(B.all[:g + 1]), B.good[:half]), (B.lst(B.all[1:g + 2]), B.good[half:g + 1])):
        back(B, image)
        words += tail(B, B.move(l, B.commits(l, B.all), None, who)[2])
        keep.update({k: copy.deepcopy(B.P[k].disk) for k in who})
    back(B, image), back(B, keep)
    kd = words[0][1]
    return lost(B, kd, words + B.finals(kd))


def late(net, N, f, M, g, how):
    """A late newcomer is repaired on a false value, or a stored value changes at rest."""
    A, B = pair(net, N, f, M, g)
    B.send()
    h = B.good[0]
    _, d, fin = B.move(B.list, B.sigs, None if how == "rest" else B.all[1:])
    if how == "rest":
        B.P[h].disk["final"]["delta"] = (d + 1) % Q
        B.P[h].restart()
        return h in B.stored() and not B.true()
    kd = moved(kd0_of(B, B.list), (d + 1) % Q, B.p)
    own = [(i, v) for i, _, v in B.finals(kd)]
    olds = [(("old", i), A.P[i].sign("final", kd, p=B.p, name=("old", i))) for i in A.C]
    ask(B.P[h], "repair", lst=B.list, items=B.items[h], commits=B.sigs, delta=(d + 1) % Q, finals=dict(few=own, again=own * 2, old=own + olds, told=sigs(fin))[how], **(dict(kd=B.stored()[B.good[1]]["kd"]) if how == "told" else {}))
    return h in B.stored() and not B.true()


def early(net, N, f, M, g, how):
    """Old parties erase while at most g honest newcomers have stored a share, or all their shares go."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, top(M, g), old=A, machines={k: A.P[k].machine for k in A.good if k <= M - g} if how == "shared" else {}).greet()
    B.approve(), B.send()
    lst = B.lst(B.all[:g + 1])
    if how == "accepts":
        return lost(B, B.hash(lst), [(i, None, v) for i, v in sigs(B.accepts(lst, B.all))])
    if how == "crash":
        for k in B.good:
            B.P[k].lie = dict(crash=True)
    sg = B.commits(lst, B.all)
    if how == "fresh":      # the newcomers make a key of their own under the purpose of the move
        B.make(lst, sg)
        return bool(B.stored()) and not B.true()
    _, d, fin = B.move(lst, sg, settle=None if how in ("crash", "shared", "left") else B.good[:1])
    kd = moved(kd0_of(B, lst), d, B.p)
    words = [(("new", k), kd, v) for k, v in fin.items() if k in B.good]
    if how == "left":      # the signatures are held back, the callers give the move up and wipe the newcomers
        [A.P[i].leave(pid=B.pid) for i in A.good], [B.P[k].disk.clear() for k in B.good]
    olds = [(("old", i), kd, A.P[i].sign("final", kd, p=B.p, name=("old", i))) for i in A.C]
    return lost(B, kd, words + dict(again=B.finals(kd) * 2, old=B.finals(kd) + olds).get(how, B.finals(kd)))


def remains(net, N, f, M, g, how):
    """One honest old party erases first, and its machine is then read."""
    A, B = pair(net, N, f, M, g)
    B.send()
    fin = B.move(B.list, B.sigs)[2]
    u, kd = A.good[0], B.stored()[B.good[0]]["kd"]
    A.P[u].lie = dict(cut=how == "cut", word=how != "asked")      # in the last case its identity key holds a place of another key, and stays
    A.P[u].erase(pid=B.pid, kd=kd, finals=tail(B, fin))
    assert "closed" in A.P[u].disk
    if how == "asked":      # the operator takes the empty place for a loss
        A.P[u].disk.update(sigma=A.P[u].fresh(), d=2)
        return ask(A.P[u], "hello") is not None
    A.P[u].read()
    if "sk" in A.P[u].disk:      # the reader signs a hello of its own
        keys = {l: own_key(net) for l in names(A.p)}
        pairs = {l: H(k) for l, k in keys.items()}
        A.h[u] = dict(j=("new", u), d=2, pairs=pairs, sig=A.P[u].sign("hello", 2, pairs), keys=keys)
        A.forward(A.list, u, A.good)
    return falls(A, B)


def overtaken(net, N, f, M, g, how):
    """One honest coordinator. An honest old party joins after the requests of R1 came. Or a new cheater ends the move at g + 1 honest newcomers while these requests are on their way."""
    A = born(net, N, f, top(N, f))
    B, hold = Com(net, M, g, top(M, g), old=A), [True]
    B.approve(A.all[how == "joins":])
    for c in A.C:
        A.P[c].lie = dict(mute=lambda w, x: True)
    for c in B.C:
        B.P[c].lie = dict(mute=lambda w, x: w in ("offset", "settle", "given", "repair"))
    for i in A.good:
        A.P[i].lie = dict(late=lambda w, x: how == "ahead" and hold[0])
    L = Lead(B)
    assert not L.run(4) and L.held()
    if how == "joins":
        B.approve(A.all[:1])
    else:
        Z, who = copy.copy(B), B.good[:g + 1] + sorted(B.C)
        Z.moves, Z.items = {k: [] for k in B.all}, B.items
        Z.send(who)
        _, d, fin = Z.move(L.lst, L.held(), who)
        assert Z.retire(kd := moved(kd0_of(B, L.lst), d, B.p), [(("new", k), kd, v) for k, v in fin.items()]) == A.good
        hold[0] = False
    return not (L.run() and B.true() and len(B.stored()) == M - g)


def led(net, N, f, M, g, how):
    """An honest coordinator of the move. True if it names an honest place ("done", "vector"), if the move does not end within 12 rounds (the other moves), or either (no move)."""
    A, B = pair(net, N, f, M, g, low(N, f), top(M, g) if how == "restart" else low(M, g))
    if how == "old":
        A.P[1].lie = dict(send=lambda j, v: (v + 1) % Q)
    if how == "vector":
        B.P[1].lie = dict(delta=lambda v: (v + 1) % Q)
    if how == "done":      # one honest newcomer finished under an earlier coordinator
        B.send(), B.move(B.list, B.sigs, settle=B.good[:1])
    if how == "restart":      # an honest old party restarts on a request of R1, and the cheaters are silent
        A.P[A.good[0]].lie = {"crash at": ["send"]}
    if how in ("after", "false"):      # g + 1 honest newcomers finished, the old parties erased, and the coordinator is new
        B.send()
        _, d, fin = B.move(B.list, B.sigs, B.good[:g + 1] + sorted(B.C))
        assert B.retire(kd := moved(kd0_of(B, B.list), d, B.p), [(("new", k), kd, v) for k, v in fin.items()]) == A.good
        [B.P[k].restart() for k in B.good]
        B.items, B.moves, B.h = {k: [] for k in B.all}, {k: [] for k in B.all}, {}
    if how in ("restart", "after", "false"):
        for p in [A.P[c] for c in A.C] + [B.P[c] for c in B.C]:
            p.lie = dict(mute=lambda w, x: how != "false" or w != "given", given=lambda v: (v + 1) % Q)
    L = Lead(B, 0, True)
    stuck, named = not (L.run() and B.true() and len(B.stored()) == M - g), bool(set(L.named) & set(B.good))
    return named if how in ("done", "vector") else stuck or named and how == "none"


def plays(play, sizes, *a, forms=False, form=None):
    def at(size):
        def run(net):
            net.forms_on, net.p, net.form = forms, PRIME if forms else Q, form
            return play(net, *size, *a)
        return run
    return [at(s) for s in sizes]


both = lambda play, *a, **k: plays(play, ((4, 1), (7, 2)), *a, **k)
move = lambda sizes: lambda play, *a, **k: plays(play, sizes, *a, **k)
any_, up_, down, even, six = move(((4, 1, 4, 1), (4, 1, 7, 2), (7, 2, 4, 1))), move(((4, 1, 7, 2),)), move(((7, 2, 4, 1),)), move(((4, 1, 4, 1), (7, 2, 4, 1))), move(((4, 1, 6, 1),))
F = dict(forms=True)
TABLE3 = (("nonzero", "points are not zero: the key shows", any_(listed, "zero", **F)), ("keys once", "each key stands once: the same", any_(listed, "twin", **F)), ("points", "points are distinct: the key is lost", any_(opened, "points")),
          ("move key", "rho and t equal the own ones: a false t is stored beside true shares", any_(told, "key")), ("move kd", "kd equals the own one: copies put two texts under one pad", even(padded, "copies")),
          ("old places", "the old places are the holders: the key is lost", any_(told, "places")), ("old f", "the old f: the same", any_(told, "f")),
          ("kem names", "seeds of KEM keys read names: the key shows", any_(shown, "names", **F)),
          ("new hello", "deals and forwards go to new places only: the same, where sets hold numbers", any_(seeded, "deal", **F) + any_(seeded, "forward", **F)), ("new dealers", "dealers are new places: the key shows", even(seeded, "old", **F)), ("list size", "f' + 1 dealers: the same", up_(seeded, "few", **F)),
          ("kind", "no part B in a move: a fresh key is stored", any_(early, "fresh")),
          ("r1 joined", "R1 on a joined purpose only: the key shows", any_(strangers, "send", **F)), ("r1 hello", "the signature on a hello: the same", any_(shown, "hello", **F)),
          ("r1 new", "it is the hello of a new place: the same", any_(shown, "old", **F)), ("r1 key", "the key stands in the hello: the same", any_(shown, "key", **F)), ("r1 own", "it stands at the own name: the same", any_(shown, "own", **F)), ("r1 point", "the point from the purpose: the same", any_(shown, "point", **F)),
          ("coins name, pad name", "coins and pad name the receiver: the same", any_(shown, "copy", **F)),
          ("masks count", "f' masks: the same", up_(masks, "once", **F)), ("masks e", "a mask for each power: the same", up_(masks, "once", **F)), ("masks wide", "a mask for each coefficient: a sum on the key shows", any_(masks, "sum", **F)),
          ("share wide", "the same for the mask of R2", any_(masks, "sum", **F)), ("masks purpose", "masks read the purpose: the key shows", any_(masks, "twice", **F)), ("masks version", "masks read its version: two texts under one pad", any_(padded, "version")),
          ("old version", "the share by the old version: the key is lost, where the share is rebuilt from the replies", any_(planted, "version")),
          ("r1 signed", "items are signed: the key is lost", any_(planted, "unsigned")), ("r1 old", "items come from old places: the same", up_(planted, "new")), ("r1 distinct", "distinct old places: the same", any_(planted, "again")),
          ("r1 count", "2f + 1 points, with the old f: the same", down(planted, "few")), ("r1 degree", "the degree f: the same", up_(planted, "degree")), ("no complaint", "no complaint on R1: the key shows, where it is made against the first f + 1 points", any_(shown, "grief", **F)),
          ("r2 commits", "commits before R2: two lists end", six(parted, "none")), ("r2 quorum", "Q' of them: old parties erase, and too few newcomers hold shares", up_(parted, "few")),
          ("r2 new", "of new places: the same", even(parted, "old")), ("r2 distinct", "of distinct places: the same", any_(parted, "again")), ("r2 value", "a finished party sends its value of R1: an honest party is named", any_(led, "done")),
          ("vectors new", "vectors of new places: the key is lost, where a vector at the own point replaces the own one", any_(opened, "old")), ("vectors other", "none under the own name: the same", any_(opened, "self")), ("vectors count", "f' vectors: the key is lost", any_(opened, "long")),
          ("tags", "tags on the opening: the same", any_(opened, "none")), ("tags count", "2f' tags: the same", up_(opened, "few")), ("tags distinct", "tags of distinct places: the same", any_(opened, "again")),
          ("write first", "the write comes before the final signature: the same", any_(early, "crash")),
          ("delta count", "f' + 1 final signatures in a repair: a false share is stored", any_(late, "few")), ("delta side", "the count reads f': the same", up_(late, "few")), ("delta distinct", "distinct signers: the same", any_(late, "again")),
          ("delta new", "new signers: the same", any_(late, "old")), ("delta formed", "kd' is formed: the same", any_(late, "told")), ("load kd", "kd' is rebuilt at a restart: the same, where no digest guards the write", any_(late, "rest")),
          ("erase joined", "erasure on a joined purpose only: all honest old parties erase, and nobody holds the key", any_(strangers, "erase", **F)), ("erase count", "2f' + 1 final signatures: the key is lost", any_(early, "few")), ("erase distinct", "distinct signers: the same", any_(early, "again")),
          ("erase new", "new signers: the same", even(early, "old")), ("erase same", "one kd' in them: the same, on copied disks", any_(mixed)), ("kinds", "the kind of a signature: the same", any_(early, "accepts")), ("erase own", "no write of the new place goes: the same", any_(early, "shared")),
          ("leave", "no erasure on a purpose that was left: the same", any_(early, "left")),
          ("erase seed", "the purpose seed goes: one late read gives the key", any_(remains, "read", **F)), ("erase identity", "the identity secret goes: the same", any_(remains, "read", **F)),
          ("erase writes", "stored bytes go: the same", any_(remains, "read", **F)), ("erase resumes", "a restart ends a cut erasure: the same", any_(remains, "cut", **F)), ("closed", "the note, where the identity secret stays: the erased place greets again", any_(remains, "asked")),
          ("all old", "the coordinator asks all old places: the move does not end", any_(led, "old")), ("old report", "an old party reports each join: the same", any_(led, "restart") + any_(overtaken, "joins")),
          ("show delta", "finished parties show the value unasked: late newcomers are not repaired", any_(overtaken, "ahead")),
          ("give delta", "they give it at all: the same", any_(led, "after")), ("lead delta", "the coordinator tests it: the same, where it keeps the first value", any_(led, "false")), ("lead fit", "it names only off 2f' + 1 vectors: an honest party is named", any_(led, "vector")))
IDLE3 = (("coins name", "the receiver in the coins alone", any_(shown, "copy", **F)), ("pad name", "the receiver in the pad alone", any_(shown, "copy", **F)), ("pad kind", "the kind of the pad", any_(shown, "copy", **F) + any_(masks, "sum", **F)),
         ("vectors distinct", "distinct vectors", up_(opened, "twice")), ("tag view", "the view in the tags of R2", any_(opened, "few")),
         ("new hello", "deals and forwards to new places only, where sets hold names", any_(seeded, "deal", form="sets of names", **F) + any_(seeded, "forward", form="sets of names", **F)),
         ("no complaint", "the ban on complaints in R1, where they wait for 2f + 1 points that fit", any_(shown, "grief", form="after a fit", **F)),
         ("vectors new", "vectors of new places only, where the own vector stays", any_(opened, "old", form="own stays")), ("vectors other", "the ban on a vector under the own name, where the own vector stays", any_(opened, "self", form="own stays")),
         ("lead delta", "the coordinator's test of the value, where it goes on to the next value", any_(led, "false", form="next value")))
