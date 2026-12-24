"""Plays for enrol_forms_inputs.py on lasting keys, sealed pads and complaints (Table A of proofs/enrolled-pads-commitments.md, Table A of proofs/enrolled-pads-board.md).

A sealed pad has eight pieces, three of them closed, and the last hash asks for two bits of work. At this size a cheating dealer can try nonces until the pieces of its choice stay closed, also under all rules.
So the plays say nothing on the work or on the error of step 3. The check of an ML-KEM key is ideal: a key passes if a key pair made it.
"""
from _enrol_forms_plays import *

HELD = form(lasting=True)


def served(n, T, N, C, new, real, held=1, bad=(), F=HELD):
    """A committee and a list whose last entries hold lasting keys."""
    A = born(n, F, T, N, C, real)
    return A, enrol(A, N - held, new) + lasting(A, held, bad)


def named(n, T, N, how):
    """Entries that the test of Name must refuse. The application judges an entry by its signing key."""
    A, who = served(n, T, N, range(1, T) if how == "mixed" else (), range(1, T) if how == "mixed" else (), how != "mixed", F=form() if how == "form" else HELD)
    e, (dk, ek) = who[-1].entry, n.pair("kem")
    if how == "mixed":
        n.tell(dk)
        move(A, who[:-1] + [("lasting", ek, e[2], n.rng.bytes(32))], T)
        return falls(n, A, who)
    if how == "key":
        ek, (sk, vk) = n.rng.bytes(32), n.pair("sig")
        who[-1] = "lasting", ek, vk, n.sign(sk, "lasting", ek, vk)
    move(A, who, T)
    return (bool(A.read()["live"]) if how == "key" else not move(A, who[:-1], T, 2)) and stuck(A)


def leaks(n, T, N, how):
    """Honest dealers seal to an honest lasting key beside T - 1 old and T - 1 new cheaters."""
    how == "mask" and rows(1)
    two = how == "receiver"
    A, who = served(n, T, N, range(1, T), range(1, T - two), False, 1 + two, {1} if two else ())
    (dk, ek), x = n.pair("kem"), A.name(1, T, who)
    n.tell(dk), approve(A, x)
    if how == "twice":
        deal(A, x, [T], who)
        x = A.name(2, T, who[-2::-1] + who[-1:])          # the cheaters change places, and the lasting key keeps its place
        approve(A, x)
    deal(A, x, A.good[:1] + A.bad, **(dict(later={N: ek}) if how == "later" else {}))
    B = claim(A, who)
    B and how == "mask" and again(B, T, N)
    return falls(n, A, who)


def copied(n, T, N, how):
    """A cheater copies the closed ciphertexts and hashes of an honest deal, in the same output or as a dealer of a committee that it made up, and spoils the salts."""
    A, who = served(n, T, N, range(1, T), range(1, T), False)
    x = A.name(1, T, who)
    approve(A, x)
    shut = deal(A, x, [T])[0]["rest"]["sealed"][N]["shut"]
    lie, Z = dict(seal={N: dict(cts={i: v[0] for i, v in shut.items()}, marks={i: v[1] for i, v in shut.items()}, shut=set(shut), salt=n.rng.bytes(32))}), A
    if how == "made up":
        Z = born(n, HELD, T, N, range(1, N + 1), key=zeros(M), known=True)
        new = enrol(Z, N - 1, range(1, N)) + who[-1:]
        x = Z.name(1, T, new)
        approve(Z, x)
    Z.p[T if how == "made up" else 1].lie = lie
    deal(Z, x, range(1, T + (how == "made up")))
    claim(Z, who[-1:])
    [n.show(p.complain(view=Z.b.view())) for p in who[-1].places.values()]
    return falls(n, A, who)


def spoils(n, T, N, lie, late=None):
    """A cheating dealer seals to the honest party N. Gives both committees."""
    A, who = served(n, T, N, {1}, (), True)
    x = A.name(1, T, who)
    approve(A, x)
    A.p[1].lie = lie(A)
    deal(A, x)
    late and late(A)
    B = claim(A, who)
    erase(A)
    return A, B


def sealed(n, T, N, how):
    junk, one, low = {i: n.rng.bytes(32) for i in (1, 2, 3)}, unit((M, 8)), {1, 2, 3}
    lie = {"point": dict(cor=lambda pt: unit((M, 4), 1) - unit((M, 4)) * pt[1], shut=low), "closed": dict(cts=junk, marks=junk, closed=[1, 2, 3]), "kem": dict(ek=dict.fromkeys(range(1, NC + 1), n.pair("kem")[1])),
           "degree": dict(cor=lambda pt: unit((M, 4)), fit={NC}, shut=low), "y": dict(rows=one), "quotient": dict(rows=one, y=True), "late": dict(rows=one, late=True), "piece": dict(word={1: unit((M, 4))}, shut={1}), "lazy": dict(lazy=True)}
    return hurt(spoils(n, T, N, lambda A: dict(O={N}) if how == "open" else dict(seal={N: lie[how]}))[1], N)


def barred(n, T, N, how):
    """The salts are false, so party N must complain. In the next term it is needed."""
    lie = dict(salt=n.rng.bytes(32)) | (dict(marks={1: n.rng.bytes(32)}, shut={1}) if how == "hash" else {})
    A, B = spoils(n, T, N, lambda A: dict(seal={N: lie}))
    p, need = B.p[N], list(range(N, N - T, -1))
    if how == "junk":
        it = A.read()["out"]["S"][1]["item"]
        B.b.post(dict(kind="complaint", K=B.rec["K"], place=N, keys=[(i, n.rng.bytes(32)) for i in sorted(it["rest"]["sealed"][N]["shut"])[:LP]], deal=it, sig=(n.rng.bytes(32), n.rng.bytes(32))))
    if how == "copy":          # the network holds the complaint back, and a copy with other bytes comes first
        c = p.complain(view=B.b.view())[0]
        B.b.post(dict(c, deal=dict(c["deal"], sig=n.rng.bytes(32))))
    how == "restart" and (B.b.post(*p.complain(view=B.b.view())), p.restart())
    new = enrol(B, N, (), (1,))
    x = B.name(1, T, new)
    approve(B, x)
    if how == "early":
        B.b.post(p.deal(view=B.b.view()))
    deal(B, x, need), B.b.post(p.repeat(view=B.b.view()))
    return stuck(B)


def shifted(n, T, N, how):
    """A cheater with a lasting key uses complaints to shift its share, and deals from the false share."""
    A, who = served(n, T, N, {1} if how == "piece" else (), {1} if how == "other" else (), True, bad={1})
    x, k, i = A.name(1, T, who), who[-1], 1
    approve(A, x)
    A.p[1].lie = dict(seal={N: dict(word={1: unit((M, 4))}, shut={1})}) if how == "piece" else {}
    it = deal(A, x)[0]
    ctx, part = (rname(A.rec), nhash(n, x), 1, N), it["rest"]["sealed"][N]
    true_ = {i: n.decaps(k.disk["dk"], v[0]) for i, v in part["shut"].items()}
    k.lie = dict(accuse={1: {"open": lambda f, p: [(i, n.encaps(k.entry[1], s)[1]) for i, s in sorted(p["seeds"].items())[:LP]], "piece": lambda f, p: sorted(true_.items())[:LP], "same": lambda f, p: f[:1] * LP,
                             "guess": lambda f, p: [(i, n.rng.bytes(32)) for i, _ in f[:LP]]}.get(how, lambda f, p: f[:LP])})
    B = claim(A, who)
    erase(A)
    p, c = B.p[N], B.p[N].disk["complaints"][0]
    pad = complaint_pad(n.anyone, B.d, dict(c, keys=[v for v in sorted(true_.items()) if v[0] != 1][:LP]))
    if how in ("deal", "rest"):
        own = seal(n.anyone, k.fresh(), ctx, k.entry[1])[2]
        own.pop("seen")
        rest = dict(it["rest"], sealed={N: own})
        fake = dict(it, rest=rest, header=dict(it["header"], rest=H(rest)) if how == "deal" else it["header"])
        c = k.accuse(B.rec["K"], N, [(i, n.decaps(k.disk["dk"], v[0])) for i, v in sorted(own["shut"].items())[:LP]], fake)
    p.disk["complaints"] = [c]
    B.b.post(c)
    new = enrol(B, N, ())
    y, got = B.name(1, T, new), B.read()["complaints"].get(H(c))
    approve(B, y)
    if how == "pointer":
        deal(B, y, [N])
        y = B.name(2, T, new)
        approve(B, y)
    j, L = 1 if how == "other" else N, B.rec["L"][1]
    B.p[j].lie = dict(complaints=[c] * (1 + (how == "twice")), shift=(pad if how in ("twice", "other", "pointer") else got[1] - pad if got else zeros(M)) * L)
    if how == "pointer":          # the earlier successor holds the true share
        old = B.p[j].successor
        B.p[j].successor = lambda o: old(o) if o == 2 else Place(n, "x", HELD, True).hold(B.d, B.rec, N, p.disk["share"], {}, p.disk["seed"], p.disk).successor(o)
    deal(B, y, [j] + B.good)
    return false(claim(B, new))


def unlisted(n, T, N):
    """A cheating dealer adds a sealed part for a cheater whose entry has a post. This cheater complains about it, and deals from the shifted share."""
    A = born(n, HELD, T, N, {1}, True)
    who = enrol(A, N, {1})
    x, p = A.name(1, T, who), A.p[1]
    approve(A, x)
    p.lie = dict(extra={1: who[0].disk["ek"]})
    it = deal(A, x, [1] + A.good)[0]
    B = claim(A, who)
    erase(A)
    q, part = B.p[1], it["rest"]["sealed"][1]
    c = q.hedged(dict(kind="complaint", K=B.rec["K"], place=1, deal=it, keys=[(i, n.decaps(q.disk["dk"], v[0])) for i, v in sorted(part["shut"].items())[:LP]]))
    B.b.post(c)
    got, lie = B.read()["complaints"].get(H(c)), {}
    if got:
        y = [y for y in B.rec["entries"][1]["roots"] if y["dealer"] == 1][0]
        pad = through(POINTS[:6], list(np.moveaxis(q.disk["own"][y["root"]][0][y["block"]][:, :6], -1, 0)), 0)
        lie = dict(complaints=[c], shift=(got[1] - pad) * B.rec["L"][1])
    new = enrol(B, N, ())
    z = B.name(1, T, new)
    approve(B, z)
    q.lie = lie
    deal(B, z, [1] + B.good)
    return false(claim(B, new))


def claims(n, T, N):
    """A place under a lasting key deals, erases, and is shown older views, three times."""
    A, who = served(n, T, N, range(1, T), range(1, T), False)
    B = move(A, who, T)
    before, new = A.b.view(), enrol(B, N, range(1, T), (1,))
    x = B.name(1, T, new)
    approve(B, x)
    live = B.b.view()
    deal(B, x, [N] + B.bad), erase(B)
    for _ in range(3):
        if who[-1].claim(view=before, d=A.d, rec=A.rec, word=A.rec["K"]):
            n.show(who[-1].places[B.rec["K"]].deal(view=live)), who[-1].places[B.rec["K"]].erase(view=B.b.view())
    return falls(n, A, who, new)


def second(n, T, N):
    """The dealer of another key deals known shares to a first committee of lasting keys, after its places are erased. No place is corrupt, and the application gives its word on both dealers."""
    last = {j: Lasting(n, "lasting %d" % j, HELD) for j in range(1, N + 1)}
    A = born(n, HELD, T, N, (), last=last)
    who = enrol(A, N, ())
    x = A.name(1, T, who)
    approve(A, x), deal(A, x), erase(A)
    Z = born(n, HELD, T, N, (), last=last, key=zeros(M), board=A.b, known=True)
    x = dict(x, source=rname(Z.rec))
    Z.p and (approve(Z, x), deal(Z, x))
    return falls(n)


def changes(n, T, N, how):
    """Party N changes its lasting key, takes a false description for the committee that its application names, or meets a copy of its ML-KEM key."""
    A, who = served(n, T, N, (), (), True)
    k, x = who[-1], A.name(1, T, who)
    if how in ("word", "copy"):
        Z = born(n, HELD, T, N, range(1, N + 1), key=zeros(M), known=True)
        sk, vk = n.pair("sig")
        z = Z.name(1, T, enrol(Z, N - 1, range(1, N)) + [k if how == "word" else ("lasting", k.entry[1], vk, n.sign(sk, "lasting", k.entry[1], vk))])
        approve(Z, z), deal(Z, z), k.claim(view=Z.b.view(), d=Z.d, rec=Z.rec, word=(A if how == "word" else Z).rec["K"])
    approve(A, x), deal(A, x)
    how == "due" and k.change(views=[(A.b.view(), A.d, A.rec)], words=[x])
    B = claim(A, who)
    erase(A)
    if how != "places":
        return hurt(B, N)
    k.change(views=[(A.b.view(), A.d, A.rec)], words=[x])
    return not again(B, T, N, dealers=list(range(N, N - T, -1)))


def hasty(n, T, N, how):
    """Honest parties change their keys while the last approval is on its way, on a false record, or on view, description and record of a committee of cheaters whose live naming has a higher order number. True if the old places erase and fewer than T shares are left."""
    A, who = served(n, T, N, (), (), True, N - T + 1)
    x = A.name(1, T, who)
    approve(A, x, range(1, T + (how != "way")))
    slow = A.p[T].approve(view=A.b.view(), naming=x, word=x) if how == "way" else None
    Z = born(n, HELD, T, N, range(1, N + 1), key=zeros(M), known=True) if how == "description" else A
    how == "description" and approve(Z, Z.name(2, T, enrol(Z, N, range(1, N + 1))))
    rec = dict(A.rec, heads=[n.rng.bytes(32)]) if how == "record" else Z.rec
    [k.change(views=[(Z.b.view(), Z.d, rec)], words=[x]) for k in who[T - 1:]]
    A.b.post(slow), deal(A, x)
    return all(erase(A)) and len(claim(A, who).p) < T


def forgets(n, T, N):
    """An honest dealer restarts before its deal with a sealed pad is final. Each search for a nonce starts at a random place. T places run."""
    A, who = served(n, T, N, range(T + 1, N + 1), (), True)
    x = A.name(1, T, who)
    approve(A, x), deal(A, x, [1], post=False), A.p[1].restart(), A.b.post(A.p[1].repeat(view=A.b.view())), deal(A, x, A.good)
    return stuck(A)


def comes_first(n, T, N):
    """The dealer of another key comes first to a committee of lasting keys."""
    last = {j: Lasting(n, "lasting %d" % j, HELD) for j in range(1, N + 1)}
    born(n, HELD, T, N, (), True, last=last, key=zeros(M), known=True, dealer=1)
    return not born(n, HELD, T, N, (), True, last=last).p


def seeded(n, T, N):
    """One lasting key serves two committees in a row beside the most cheaters."""
    A, who = served(n, T, N, range(1, T), range(1, T), False)
    B = move(A, who, T)
    new = enrol(B, N - 1, range(1, T)) + who[-1:]
    C = move(B, new, T, dealers=[N] + B.bad)
    again(C, T, N)
    return falls(n, A, who, new)
