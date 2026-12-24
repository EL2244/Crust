"""Plays for certificates_keys_inputs.py: stores, erasure, judges and users."""
from _cert_keys_plays import *


def wipe(K, proof, **more): return [K.b[i].erase(**proof, **more) for i in K.good]
def lost(names, *Ks): return all(holds(K, x) is None for K in Ks for x in names)
def forged(K, net, **more): return K.run.files[0][1] | dict(id=net.rng.bytes(32)) | more
def signs(K, F, who): return [(i, K.net.sign(K.b[i].sk, "file", fid(K.net, F))) for i in who]


def read_late(A, B, count):
    A.read(A.good[:count])
    return shows(A, B)


def made_up(K, nm, Z, F, who, role=old):
    """A proof of erasure for the file nm of K, toward the cheaters Z, that who signed as H."""
    net, t = Z.net, dict(kind="move", com=Z.com, leads=(), old=nm, H=tuple(range(1, 6)), S=())
    sign = lambda c: (m := dict(step="loaded", by=role(c), to=None, dig=bytes(32), body=None)) | dict(sig=net.sign(K.b[c].sk, *text(net, H("id", t, {}, {}), m)))
    return dict(task=t, hashes={}, nonces={}, dg2=bytes(32), watchers={role(c): sign(c) for c in who}, file=F, sigs=signs(Z, F, Z.b))


def late_word(net, shape):
    """B has moved its file on and erased. Then it gets approvals for another run from the older file, and one machine is read later."""
    A, B, r = move(net, shape)
    Ls, D = [r.p["lead", c].box for c in (0, 1)], Com(net, "d", *shape)
    assert moved(B, r) and moved(D, r3 := start(D, Ls, B, name(r))) and all(wipe(B, r3.proof()))
    start(B, Ls, A, A.name).to("go")
    A.read(A.C)
    return read_late(B, D, 1)


def turned(K, nm, shape):
    """The machines of K, with the honest ones at other places."""
    return Com(K.net, nm, *shape, boxes={i: K.b[i] for i in K.C} | dict(zip(K.good, [K.b[i] for i in K.good[1:] + K.good[:1]])))


def retired(net, shape, turn=False, joined=False):
    """The old committee has erased and falls later. New places still hold approvals for a retry, at the same places or at others, or they have joined the retry."""
    A, Ls = born(net, *shape)
    B, D, Z, F = Com(net, "b", *shape), Com(net, "d", *shape), born(net, *shape[:3], range(1, 6))[0], A.run.files[0][1]
    B2 = turned(B, "c", shape) if turn else B
    r, r2 = start(B, Ls, A, A.name), start(B2, leads(net) if turn else Ls, A, A.name)
    assert not joined or r2.go("join", [p for p in r2.p if p[0] != "old"])
    assert moved(B, r) and all(wipe(A, r.proof()))
    A.read(list(A.b))
    for j, b in A.b.items():
        b.store[A.name] = Z.b[j].store[Z.name] | dict(file=F)
        b.oks.append(dict(me=old(j), hash=None) | r2.t)
    if joined:
        r2.go("join", [p for p in r2.p if p[0] == "old"])
        r2.next = 1
    return moved(B2, r2) and moved(D, r3 := start(D, Ls, B2, name(r2))) and all(wipe(B2, r3.proof())) and lost([name(r)], B) and not true(D, name(r3), A.key)


def retired_beside(net, shape):
    """B has erased two files beside each other and falls later. D has stored a file from the first, and still holds approvals for a run from the second."""
    A, B, Ls, r, r2 = two_runs(net, shape, lambda B: list(B.b))
    D, E, Z, F = Com(net, "d", *shape), Com(net, "e", *shape), born(net, *shape[:3], range(1, 6))[0], r2.out["end"][new(1)]["file"]
    r3, r4 = start(D, Ls, B, name(r)), start(D, Ls, B, fid(net, F))
    assert moved(D, r3) and all(wipe(A, r.proof())) and all(wipe(B, r3.proof()))
    B.read(list(B.b))
    for j, b in B.b.items():
        b.store[fid(net, F)] = Z.b[j].store[Z.name] | dict(file=F)
        b.oks.append(dict(me=old(j), hash=None) | r4.t)
    return moved(D, r4) and moved(E, r5 := start(E, Ls, D, name(r4))) and all(wipe(D, r5.proof())) and lost([name(r3)], D) and not true(E, name(r5), A.key)


def retired_far(net, shape):
    """A has erased and falls later. D has stored a file two epochs on, and still holds approvals for a run from the file of A. The false file moves on twice."""
    A, Ls = born(net, *shape)
    (B, D, E), Z, F = (Com(net, x, *shape) for x in "bde"), born(net, *shape[:3], range(1, 6))[0], A.run.files[0][1]
    r, r2 = start(B, Ls, A, A.name), start(D, leads(net), A, A.name)
    assert moved(B, r) and all(wipe(A, r.proof())) and moved(D, r3 := start(D, Ls, B, name(r))) and all(wipe(B, r3.proof()))
    A.read(list(A.b))
    for j, b in A.b.items():
        b.store[A.name] = Z.b[j].store[Z.name] | dict(file=F)
        b.oks.append(dict(me=old(j), hash=None) | r2.t)
    D2 = Com(net, "c", *shape, boxes=D.b)
    return (moved(D, r2) and moved(D2, r4 := start(D2, Ls, D, name(r2))) and moved(E, r5 := start(E, Ls, D2, name(r4))) and all(wipe(D2, r5.proof()))
            and lost([name(r3)], D) and not true(E, name(r5), A.key))


def both_roles(net, shape, signs_):
    """Honest machines are holders and coordinators of the new file, and store as coordinators first."""
    A, Ls = born(net, *shape)
    B = Com(net, "b", *shape)
    r, first = start(B, Ls[:1] + [B.b[i] for i in B.good[1:]], A, A.name), B.C + B.good[:1]
    assert r.to("go") and r.load(stop=True)
    r.give([new(i) for i in first])
    F = r.out["end"][new(first[0])]["file"]
    more = [(B.good[c], F, r.p["lead", c].serve(t=F["t"], shift=F["shift"], sigs=[(i, r.out["end"][new(i)]["sig"]) for i in first])["sig"]) for c in range(1, len(B.good))]
    signs_ or r.give([new(i) for i in B.good[1:]])
    r.files = [(p[1], m["file"], m["sig"]) for p, m in r.out["end"].items()] + more
    wipe(A, r.proof())
    return lost([A.name], A) and sum("row" in B.b[i].store.get(name(r), ()) for i in B.good) <= B.f


def two_runs(net, shape, second, skip=()):
    """Two runs from one file into B. The first ends everywhere but at skip, and second says where the other ends."""
    A, Ls = born(net, *shape)
    B = Com(net, "b", *shape)
    r, r2 = start(B, Ls, A, A.name), start(B, Ls, A, A.name)
    assert r.to("go") and r2.to("go")
    r.skip = set(skip)
    assert r.load() and r2.load(stop=True)
    r2.give([new(i) for i in second(B)]) if second(B) else None
    return A, B, Ls, r, r2


def retry(net):
    A, B, Ls, r, r2 = two_runs(net, FLAT, lambda B: B.good[:1] + B.C)
    wipe(A, r.proof())
    return lost([A.name, name(r), fid(net, r2.out["end"][new(B.C[0])]["file"])], A, B)


def sibling(net, shape, how):
    """B moves the first file on and erases. It has stored the second file, waits for it, or has also joined a run from it. One honest machine of B is read later."""
    A, B, Ls, r, r2 = two_runs(net, shape, (lambda B: list(B.b)) if how != "waiting" else (lambda B: []))
    D = Com(net, "d", *shape)
    assert how != "joined" or start(Com(net, "e", *shape), Ls, B, fid(net, r2.out["end"][new(1)]["file"])).to("join")
    r3 = start(D, Ls, B, name(r))
    assert moved(D, r3)
    wipe(A, r.proof()), wipe(B, r3.proof())
    return read_late(B, D, 1)


def across(net, shape, how):
    """Both files of B move into D, which moves the first result on and erases. D has stored the second result, waits for it, or gets approvals for it later. One honest machine of D is read later."""
    A, B, Ls, r, r2 = two_runs(net, shape, lambda B: list(B.b))
    D, E, X2 = Com(net, "d", *shape), Com(net, "e", *shape), fid(net, r2.out["end"][new(1)]["file"])
    assert moved(D, r3 := start(D, Ls, B, name(r)))
    if how != "later":
        r4 = start(D, Ls, B, X2)
        assert r4.to("go") and r4.load(stop=how == "waiting")
    assert moved(E, r5 := start(E, Ls, D, name(r3))) and all(wipe(D, r5.proof()))
    how != "later" or moved(D, start(D, Ls, B, X2))
    wipe(A, r.proof()), wipe(B, r3.proof())
    return read_late(D, E, 1)


def elsewhere(net, shape):
    """A moves to B and to the machines of B in another order. B moves on and erases, and one honest machine is read later."""
    A, Ls = born(net, *shape)
    B, D = Com(net, "b", *shape), Com(net, "d", *shape)
    B2 = turned(B, "c", shape)
    assert moved(B, r := start(B, Ls, A, A.name)) and moved(B2, start(B2, Ls, A, A.name)) and all(wipe(A, r.proof()))
    assert moved(D, r3 := start(D, Ls, B, name(r))) and all(wipe(B, r3.proof()))
    return read_late(B, D, 1)


def from_first(net, shape):
    """The key moves from A over B and D to E, and B and D erase. D then gets approvals for a run from A, and one honest machine of D is read later."""
    A, Ls = born(net, *shape)
    B, D, E = (Com(net, x, *shape) for x in "bde")
    assert moved(B, r := start(B, Ls, A, A.name)) and moved(D, r2 := start(D, Ls, B, name(r))) and moved(E, r3 := start(E, Ls, D, name(r2)))
    assert all(wipe(B, r2.proof())) and all(wipe(D, r3.proof()))
    moved(D, r4 := start(D, Ls, A, A.name))
    wipe(A, r.proof())
    return read_late(D, E, 1)


def epochs(net, shape, which, reads=1):
    """D stores a file from A and, on another line, a file of the next epoch. One of the two moves on, and one honest machine of D is read later."""
    A, Ls = born(net, *shape)
    B, D, E = (Com(net, x, *shape) for x in "bde")
    assert moved(B, r := start(B, Ls, A, A.name)) and moved(D, r2 := start(D, Ls, A, A.name)) and moved(D, r3 := start(D, Ls, B, name(r)))
    assert all(wipe(A, r.proof())) and all(wipe(B, r3.proof()))
    assert moved(E, r4 := start(E, Ls, D, name(r3 if which == "later" else r2))) and all(wipe(D, r4.proof()))
    return read_late(D, E, reads)


def second_run(net, shape, reads):
    """A moves its key to its own machines, and by another run to E. It erases the older file, and honest machines are read later."""
    A, Ls = born(net, *shape)
    B, E = Com(net, "b", *shape, boxes=A.b), Com(net, "e", *shape)
    assert moved(B, start(B, Ls, A, A.name)) and moved(E, r := start(E, Ls, A, A.name)) and all(wipe(A, r.proof()))
    return read_late(A, E, reads)


def afterwards(net, shape, reads, early=False):
    """D has moved a file from A on and erased it. It then gets a file of the next epoch from another line, on a new approval or on one from before its move, and honest machines are read later."""
    A, Ls = born(net, *shape)
    B, D, E = (Com(net, x, *shape) for x in "bde")
    assert moved(B, r := start(B, Ls, A, A.name)) and moved(D, r2 := start(D, Ls, A, A.name)) and all(wipe(A, r.proof()))
    r4 = early and start(D, leads(net), B, name(r))
    assert moved(E, r3 := start(E, Ls, D, name(r2))) and all(wipe(D, r3.proof()))
    assert moved(D, r4 := r4 or start(D, Ls, B, name(r))) and all(wipe(B, r4.proof()))
    return read_late(D, E, reads)


def beside_only(net, reads):
    """Place 1 of seven stores only the file beside the one that moves on, so no proof of erasure reaches it. Honest machines are read later, place 1 first."""
    A, B, Ls, r, r2 = two_runs(net, (7, 2, 1, (2, 4)), lambda B: [1], [new(1)])
    r.p[new(1)].drop(word="timer")
    D = Com(net, "d", *FLAT)
    assert moved(D, r3 := start(D, Ls, B, name(r), H=tuple(range(2, 8)), S=(2, 3, 4))) and all(wipe(A, r.proof())) and all(wipe(B, r3.proof())[1:])
    return read_late(B, D, reads)


def onto_itself(net, shape):
    """A committee moves its key to its own machines and erases."""
    A, Ls = born(net, *shape)
    B = Com(net, "b", *shape, boxes=A.b)
    assert moved(B, r := start(B, Ls, A, A.name)) and all(wipe(A, r.proof()))
    return lost([A.name, name(r)], A)


def withheld(net, shape, handed=False):
    """Place 1 of a key generation gets no sum and waits. Its machine joins the next committee, and erases when this file moves on. It is read later.
    If handed, the network gives place 1 a true file of another key beside the task."""
    J = handed and born(net, *shape[:3], ())[0].run.files[0][1]
    K, r = make(net, shape, edit=dict(join=lambda p, m: J and p == new(1) and m | dict(old=J)))
    Ls, x = [r.p["lead", c].box for c in (0, 1)], K.b[1]
    assert r.to("go")
    r.skip = {new(1)}
    assert r.sums()
    B = Com(net, "b", *shape, boxes={1: x})
    D = Com(net, "d", *shape)
    assert moved(B, r2 := start(B, Ls, K, name(r), H=(2, 3, 4, 5), S=(2, 3))) and all(wipe(K, r2.proof())[1:])
    assert moved(D, r3 := start(D, Ls, B, name(r2))) and all(wipe(B, r3.proof()))
    K.read(K.good[:1] + K.C), D.read(D.C)
    return net.fixes(key(r)) >= (NV if net.drop else 1)


def wrong_file(net):
    """Place 1 of B lacks the file that the task names, and holds another one of the same key."""
    A, B, Ls, r, r2 = two_runs(net, WIDE, lambda B: [2, 3, 4, 5])
    x = B.b[1].store[name(r)]["keys"][new(3)]
    opens(start(Com(net, "d", *WIDE), Ls, B, fid(net, r2.out["end"][new(3)]["file"])), old(1), old(3))
    return x in net.close()


def false_proof(net, shape, how):
    """Old holders erase while no committee holds the key."""
    A, Ls = born(net, *shape)
    if how in ("alone", "role"):
        Z = Com(net, "z", *shape[:3], range(1, 6))
        F = forged(A, net, com=Z.com, old=A.name)
        wipe(A, made_up(A, A.name, Z, F, A.C) if how == "alone" else made_up(Z, A.name, Z, F, Z.b, new))
        return lost([A.name], A)
    B = born(net, *shape)[0] if how == "origin" else Com(net, "b", *(FLAT if how != "other" else (3, 1, 1, (2,))))
    r = start(B, Ls, A, A.name)
    assert r.to("go") and r.load(stop=True)
    r.give([new(c) for c in B.C])
    r.files = [(c, r.out["end"][new(c)]["file"], r.out["end"][new(c)]["sig"]) for c in B.C]
    proof, Ks = r.proof(), [A, B]
    if how == "origin":
        proof |= dict(file=B.run.files[0][1], sigs=[(i, x) for i, _, x in B.run.files])
    if how == "again":
        proof["sigs"] *= 3
    if how == "alias":
        proof["sigs"] += [(i - n * B.N, x) for i, x in proof["sigs"] for n in (1, -1)]
    if how == "other":
        D = Com(net, "d", *FLAT)
        r2 = start(D, Ls, A, A.name)
        assert r2.to("go") and r2.load(stop=True)
        r2.give([new(i) for i in D.C + D.good[:1]])
        proof |= dict(file=r2.out["end"][new(D.C[0])]["file"], sigs=[(p[1], m["sig"]) for p, m in r2.out["end"].items()])
        Ks.append(D)
    wipe(A, proof)
    return lost([A.name, name(r), fid(net, proof["file"]) if how == "other" else A.name], *Ks)


def after(net, shape, how):
    """Honest old machines are read after their erasure: k of them for columns, else one."""
    A, Ls = born(net, *shape)
    assert how != "refused" or not start(Com(net, "e", *shape), Ls, A, A.name, dealers=(1,)).to("join")
    B = Com(net, "b", *shape)
    r = start(B, Ls, A, A.name)
    assert moved(B, r)
    wipe(A, r.proof(), **dict(crash=True) if how == "crash" else {})
    return read_late(A, B, A.k if how == "column" else 1)


def named(net, shape, kind):
    """A made-up run puts the key of a cheater at the place of an honest party."""
    A, Ls = born(net, *shape)
    B, x = Com(net, "b", *shape), A.b[A.C[0]]
    swap = lambda c: c | dict(keys=(x.vk,) + c["keys"][1:])
    F = A.run.files[0][1]
    if kind == "old":
        return judge(net, dict(com=B.com, leads=A.run.t["leads"], file=F), cert(A, B, Ls, 1, file=F | dict(com=swap(A.com)), box=x)) == old(1)
    t = A.run.t | dict(com=swap(A.com))
    chain = [("keys", {new(1): dict(pieces=dict(rho=bytes(32)))})]
    m = dict(step="piece", by=new(1), to="new", dig=H(H("id", t, {}, {}), *chain[0]), body=bytes(32))
    c = dict(kind="piece", task=t, old=None, hashes={}, nonces={}, chain=chain, accused=m | dict(sig=net.sign(x.sk, *text(net, H("id", t, {}, {}), m))))
    return judge(net, dict(com=A.com, leads=t["leads"]), c) == new(1)


def fooled(net, shape, how):
    """A user takes a key that the cheaters made."""
    (A, Ls), (Z, _) = born(net, *shape), born(net, *shape[:3], range(1, 6))
    F, G, ask = A.run.files[0][1], Z.run.files[0][1], dict(com=A.com, old=None)
    if how == "origin":
        r = start(A, Ls, Z, Z.name, S=tuple(range(1, A.f + 2)))
        assert moved(A, r)
        pk = taken(r, A, None)
    elif how == "committee":
        pk = user(net, ask, G, signs(Z, G, Z.b))
    elif how == "count":
        pk = user(net, ask, G | dict(com=A.com), [(i - n * A.N, x) for i, x in signs(A, G | dict(com=A.com), A.C) for n in (0, 0, 1)])
    else:
        pk = user(net, ask, F, signs(A, F, A.b), (G["rho"], G["t"]))
    return pk is not None and pk[0] == G["rho"] and same(pk[1], G["t"])
