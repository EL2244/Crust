"""Plays for enrol_forms_inputs.py on marks, late readers and the forms with one wait fewer (Tables B and C of proofs/enrolled-pads-board.md).

That the board wrote a mark is a flag on the item. A block is a list of namings and posts under one hash, its path is an ideal test of membership, and the caller makes it in place of a proposer.
"""
from _enrol_forms_sealed import *

MARKS, BLOCK, ONE, LOW = form(lasting=True, marks=True), form(approve="block"), form(approve="one"), form(degree=True)


def alive(*coms): return any(len([p for p in K.p.values() if p.disk]) >= small(K.d) for K in coms if K)


def marked(n, T, N, how):
    """Moves from A to B and on to C, on a board that writes marks. True if the key is lost."""
    last = {j: Lasting(n, "lasting %d" % j, MARKS) for j in range(1, N + 1)} if how in ("hash", "signer") else {}
    A, late = born(n, MARKS, T, N, (), True, last=last), range(1, N - T + 2)
    if how == "post":
        A.b.post(dict(kind="mark", K=A.rec["K"], name=n.rng.bytes(32))), erase(A)
        return not alive(A)
    if how == "record":          # the board is handed a false first record before the true one
        A.b.kept.clear(), [A.b.take(d=A.d, rec=r, word=rname(A.rec)) for r in (dict(A.rec, heads=[n.rng.bytes(32)]), A.rec)]
    who = list(last.values()) if how == "signer" else enrol(A, N, ())
    B = move(A, who, T, absent=late if how in ("soon", "record") else ())
    if how == "record":
        A.b.post(dict(A.b.items[-1][1], sig=n.rng.bytes(32))), A.b.prune(K=A.rec["K"])
        return not alive(A, claim(A, who), B)
    if how == "soon":
        A.b.close(K=A.rec["K"])
        return not alive(A, claim(A, who), B)
    new = list(last.values()) if how == "hash" else enrol(B, N, ())
    C = move(B, new, T, absent=late if how == "signer" else ())
    A.b.kept[A.rec["K"]] = A.d, A.rec
    A.b.close(K=A.rec["K"])
    C = claim(B, new) or C if how == "signer" else C
    erase(C)
    return not alive(A, B, C)


def mended(n, T, N):
    """An honest run of the steps that the two calm moves leave out: a complaint, a restart after a first post, a late reader and a change of key."""
    A, B = spoils(n, T, N, lambda A: dict(seal={N: dict(salt=n.rng.bytes(32), word={1: unit((M, 4))}, shut={1})}))
    B.p[N].restart()
    ok = true(B) and true(again(B, T, N, dealers=list(range(N, N - T, -1))))
    D, who, x = start(n, ACK, T, N, ())
    D.p[1].first(view=D.b.view()), D.p[1].restart(), deal(D, x, range(1, T + 1), who)
    E = born(n, MARKS, T, N, (), key=n.key)
    new = enrol(E, N - 1, ()) + lasting(E, 1)
    G = move(E, new, T)
    words = [E.read()["out"]["naming"]]
    early, last = new[-1].change(views=[(E.b.view(), E.d, E.rec)], words=words), again(G, T, N)
    E.b.close(K=E.rec["K"])
    return (ok and true(claim(D, who)) and true(last) and not early and new[-1].change(views=[(E.b.view(), E.d, E.rec), (G.b.view(), G.d, G.rec)], words=words)
            and Late(n, "late", MARKS).start(view=E.b.view(), K=E.rec["K"], kept=E.b.beside[rname(G.rec)]) == G.d)


def revived(n, T, N, held):
    """After the drop, old posts come again in another order, and a late candidate or a late party with a lasting key is shown them."""
    A = born(n, MARKS, T, N, range(1, T), True)
    who = enrol(A, N + 1 - held, ()) + lasting(A, held)
    x, y = A.name(1, T, who[1:]), A.name(2, T, who[:-1])
    approve(A, x)
    old = A.b.view() + [("post", d) for d in deal(A, x, range(1, T + 1), post=False)]
    A.b.post(old[-1][1]), approve(A, y)
    for j in A.bad:
        A.p[j].disk["note"] = None
    deal(A, y)
    B = claim(A, who[:-1])
    erase(A), again(B, T, N), A.b.close(K=A.rec["K"]), A.b.post(*[it for _, it in old]), claim(A, who[-1:])
    return bool(who[-1].places if held else who[-1].holder)


def stated(n, T, N):
    """A cheater with a lasting key signs a complaint that states the committee before, and its deal names it. True if late parties find nothing after the drop for that committee."""
    A, who = served(n, T, N, (), (), True, bad={1}, F=MARKS)
    x, k = A.name(1, T, who), who[-1]
    approve(A, x)
    it = deal(A, x)[0]
    k.lie = dict(accuse={1: lambda f, p: f[:LP]})
    B = claim(A, who)
    erase(A)
    B.p[N].disk["complaints"] = [k.accuse(A.rec["K"], N, B.p[N].disk["complaints"][0]["keys"], it)]
    new = enrol(B, N, (), (1,))
    y = B.name(1, T, new)
    approve(B, y), deal(B, y, [N] + B.good)
    claim(B, new[:T - 1]), erase(B), A.b.close(K=A.rec["K"]), claim(B, new)
    return sum(bool(c.holder) for c in new) < T and not alive(A, B)


def joins(n, T, N, how):
    """A reader that starts after the mark is handed false data. True if it forms another committee."""
    A = born(n, MARKS, T, N, (), True)
    B = move(A, enrol(A, N, ()), T)
    again(B, T, N), A.b.close(K=A.rec["K"])
    kept, Z = dict(A.b.beside[rname(B.rec)]), born(n, MARKS, T, N, range(1, N + 1), key=zeros(M))
    z = Z.name(1, T, enrol(Z, N, range(1, N + 1)))
    approve(Z, z), deal(Z, z)
    out = Z.read()["out"]
    if how == "all":
        kept = dict(rec=out["rec"], heads=[out["S"][j]["item"]["header"] for j in sorted(out["S"])], naming=z, posts=out["posts"])
    kept |= dict(naming=z, posts=out["posts"]) if how == "naming" else dict(posts=dict(zip(kept["posts"], out["posts"].values()))) if how == "posts" else {}
    got = Late(n, "late", MARKS).start(view=A.b.view(), K=A.rec["K"], kept=kept)
    return bool(got) and got != B.d


def blocks(n, T, N, how):
    """A block brings a naming of cheaters, which no application approved. Place 1 cheats and proposes the block, but for "replay" and "post", which need no old cheater."""
    A = born(n, BLOCK, T, N, () if how in ("replay", "post") else (1,) if how in ("vote", "two", "root") else range(1, T))
    who, bad, view = enrol(A, N, ()), enrol(A, T, range(1, T + 1)), A.b.view()
    x, z, (sk, vk) = A.name(1, T, who), A.name(2, T, bad), n.pair("sig")
    block = dict(namings=[x, z] if how == "two" else [] if how == "post" else [z], posts=[z], height=0)
    cast = lambda b, js, word: [v for j in js for v in [A.p[j].vote(view=view, block=b, word=word)] if v]
    votes = cast(dict(namings=[x], height=0), A.p, x) if how == "replay" else cast(block, A.p, x if how == "two" else None)
    if how == "root":
        votes = [p.vote(view=view, block=dict(block, namings=[]), word=None, root=H(block)) for p in A.p.values()]
    votes += votes[:1] * (how == "twice") + [(N, vk, n.sign(sk, vote_string(n, A.rec["K"], H(block))))] * (how == "keys")
    A.b.post(*[dict(kind="block", block=block, naming=y, votes=votes) for y in block["namings"] or [z]]), deal(A, z)
    return falls(n, A, bad)


def foreign(n, T, N):
    """The same lasting keys hold places in a second committee, for a key of the cheaters, and vote there. One of them cheats and proposes the block."""
    F = form(lasting=True, approve="block")
    last = {j: Lasting(n, "lasting %d" % j, F, j == 1) for j in range(1, N + 1)}
    A = born(n, F, T, N, (), last=last)
    Z, bad = born(n, F, T, N, (), last={j: last[N + 1 - j] for j in last}, key=zeros(M), board=A.b, known=True), enrol(A, T, range(1, T + 1))
    block = dict(namings=[A.name(1, T, bad)], height=0)
    votes = [(N + 1 - v[0],) + v[1:] for p in Z.p.values() for v in [p.vote(view=A.b.view(), block=block, word=None)]]
    A.b.post(dict(kind="block", block=block, naming=block["namings"][0], votes=votes)), deal(A, None)
    return falls(n, A, bad)


def pruned(n, T, N):
    """A cheater proposes a block that also holds a naming which states the committee before. True if late parties find nothing after its drop."""
    A = born(n, form(approve="block", marks=True), T, N, (), True)
    B = move(A, enrol(A, N, {1}), T)
    new = enrol(B, N, (), (1,))
    y = B.name(1, T, new)
    block = dict(namings=[A.name(9, 1, []), y], height=7)
    B.b.post(dict(kind="block", block=block, naming=y, votes=[p.vote(view=B.b.view(), block=block, word=y) for p in B.p.values()])), deal(B, y)
    claim(B, new[:T - 1]), erase(B), A.b.close(K=A.rec["K"]), claim(B, new)
    return sum(bool(c.holder) for c in new) < T and not alive(A, B)


def apart(n, T, N, prune=False):
    """One post. A false deal approves the higher naming, and deals on the lower one come late. With prune the board leaves out posts after the first claim."""
    A = born(n, ONE, T, N, {1}, True)
    who = enrol(A, N, ())
    x, y, first, rest, view = A.name(1, T, who), A.name(2, T, who), A.good[:T - 1], A.good[T - 1:], A.b.view()
    deal(A, x, first), deal(A, y, first)
    A.p[1].lie = dict(offset={N: unit((M,))})
    deal(A, y, [1]), deal(A, x, rest, view=view), deal(A, y, rest), prune and (claim(A, who[:1]), A.b.prune(K=A.rec["K"])), claim(A, who)
    return len({rname(c.holder.disk["rec"]) for c in who if c.holder}) > 1


def overtaken(n, T, N):
    """One post. T - 1 honest deals and a false one make the naming live before the last honest place deals."""
    A = born(n, ONE, T, N, range(1, N - T + 1), True)
    x = A.name(1, T, enrol(A, N, ()))
    A.p[1].lie = dict(offset={N: unit((M,))})
    deal(A, x, A.good[:T - 1] + [1] + A.good[T - 1:])
    return stuck(A)


def aside(n, T, N):
    """The votes for a higher naming stand outside the list, and only the candidates are shown them."""
    A = born(n, BLOCK, T, N, (), True)
    who, other = enrol(A, N, (), (1,)), enrol(A, N, (), (2,))
    x, block = A.name(1, T, who), dict(namings=[A.name(2, T, other)], height=9)
    approve(A, x)
    votes = [p.vote(view=A.b.view(), block=block, word=block["namings"][0]) for p in A.p.values()]
    A.b.post(dict(kind="block", block=block, naming=block["namings"][0], votes=[])), deal(A, x), erase(A)
    [c.step(view=A.b.view(), d=A.d, rec=A.rec, aside={H(block): votes}) for c in who]
    return not alive(A, claim(A, who))


def shared(n, T, N, F, how=None):
    """Two namings under one order number hold the same posts. An honest place deals on the one with the lower threshold, the other one ends, and one more new place is read."""
    A = born(n, F, T, N, range(1, T - (how == "restart")))
    who = enrol(A, 4, {1}, (1,))
    y, x, j, view = A.name(1, 2, who[:3]), A.name(1, 3, who), T, A.b.view()
    rest = [i for i in A.p if i != j]
    if F is ONE:
        deal(A, y, [j]), deal(A, x, rest, word=y if n.anyone.keeps("one naming for each number") else x)
    else:
        cast = lambda b, js: dict(kind="block", block=b, naming=b["namings"][0], votes=[v for i in js for v in [A.p[i].vote(view=view, block=b, word=b["namings"][0])] if v])
        A.b.post(cast(dict(namings=[y], height=1), range(1, T + 1))), deal(A, y, [j])
        [p.restart() for p in A.p.values()]
        A.b.post(cast(dict(namings=[x], height=2), rest)), deal(A, x, rest)
    B = claim(A, who)
    if how == "restart":          # an old place that has not erased is read, which leaves fewer than T
        A.p[T - 1].corrupt = True
    if B and len(B.bad) + 1 < B.d["T"]:          # the read of a new place leaves fewer than the threshold of the output
        B.p[2].corrupt = True
    return falls(n, A, B, who)


def degrees(n, T, N, f, how):
    A = born(n, LOW, T, N, range(1, f + 1), how in ("base", "committee", "record", "open"), f)
    who = enrol(A, N, range(1, f + 1) if how in ("naming", "below") else ())
    if how == "base":
        B = move(A, who, T, f=f)
        C = again(B, T, N, f)          # all N shares fix their polynomial, whichever base formed it
        return len(C.p) == N and not same(through(sorted(C.p), [C.p[j].disk["share"] for j in sorted(C.p)], 0), n.key)
    if how == "below":
        B = move(A, who + enrol(A, 1, ()), f, f=f)
        if not B:
            return False
        bad = enrol(B, f + 1, range(1, f + 2))
        z = B.name(1, f + 1, bad, f)
        approve(B, z, B.bad), deal(B, z)
        return falls(n, B, bad)
    x = A.name(1, T, [("empty",)] * (f + 1) + who[f + 1:] if how == "empty" else who, f)
    approve(A, x, A.good[:T - 1]), A.b.post(A.p[1].approve(view=A.b.view(), naming=dict(x, f=0) if how == "naming" else x, word=None)), approve(A, x, A.good[T - 1:])
    A.p[1].lie = dict(O=range(1, f + 2)) if how == "open" else {}
    deal(A, x, A.good if how == "empty" else None)
    if how in ("committee", "record"):          # candidates are handed the description with degree 0, beside the true record or one that states this degree
        [c.step(view=A.b.view(), d=dict(A.d, f=0), rec=A.rec if how == "committee" else dict(A.rec, f=0)) for c in who]
        return any(c.holder and len(c.holder.disk["rec"]["L"]) == 1 for c in who)
    return hurt(claim(A, who), N) if how == "open" else falls(n, *(() if how == "empty" else (A, who)))


def carried(n, T, N, how):
    """The one-post form."""
    A = born(n, ONE, T, N, () if how == "word" else {1}, how != "word")
    who, bad = enrol(A, N, ()), enrol(A, N, range(1, N + 1))
    x, z = A.name(1, T, who), A.name(1, T, bad)
    if how == "word":
        deal(A, z, word=None)
        return falls(n, bad)
    A.p[1].lie = dict(naming=z, hash=nhash(n, x)) if how == "hash" else dict(naming=dict(x, entries=x["entries"][:1] * N))
    deal(A, x, [2, 1] + A.good[1:])
    return (false if how == "hash" else lambda B: hurt(B, N))(claim(A, who))
