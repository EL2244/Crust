"""Plays of resets_links_inputs.py on links (Tables C and D). Holder G is the good party, with secret draws for links unless a play says otherwise. The clock of a stored copy stands still."""
from contextlib import suppress

from _resets_links_lead import *

G, S, ALL = 1, [0, 1], [0, 1, 2]
won = lambda n, f=1: lambda: n.key is not None and n.won(f)


def born(n, pro, size=3, corrupt=(), secret=(G,)):
    """A set-up, a key under links, and new processes."""
    st = n.setup(size, pro["f"])
    for c in corrupt:
        n.fall(c)
    ps = start(n, st, pro)
    kid = keygen(n, ps, links(n, ps, secret)["lid"])
    for p in ps.values():
        n.stop(p)
    ps = start(n, st, pro)
    n.late = ps[G]
    return st, ps, kid


def but(ps, *out): return {j: p for j, p in ps.items() if j not in out}
def only(ps, who): return {j: ps[j] for j in who}


def twice(n, ps, kid, g, who, hit, **more):
    """All of who answer on the true top, and copies of hit on a false one."""
    again = copies(n, ps, hit)
    sign(n, only(ps, who), kid, g, **more)
    sign(n, again, kid, g, top=Lin(5), **more)


@play
def story(n, f=1, corrupt=(), falls=True, secret=(G,), bare=False, cut=False, mid=None, **more):
    """One attempt on cores. A copy of signer 0 answers a false top, and the good signer falls after its period."""
    yield won(n, f)
    size = 2 * f + 1
    pro, who = profile(f=f, **more), sorted({0, G, *corrupt})[:f + 1] if falls else S
    st, ps, kid = born(n, pro, size, corrupt, secret)
    if not falls:
        n.late = None
    lid = None
    if not bare:
        rec = link_open(n, ps, draws(n, ps, secret))
        lid = rec["lid"]
        for j, p in ps.items():
            ask(n, p, "link_form", parts={l: rec["sent"][l][j] for l in ps if l != j and not (cut and {j, l} == {0, G})})
    g = batch(n, ps, kid, lid, sorted(ps), who, "attempt")
    twice(n, ps, kid, g, who, [0])
    if mid:
        mid(n, ps, rec)


def reset(n, ps, rec):
    """A new run of links just before the period ends, and the fall just after."""
    ps[G].tick()
    n.late = None
    try:
        links(n, ps, (G,))
    finally:
        ps[G].tick()
        n.fall(G)


def at_once(n, ps, rec):
    """The fall comes within the period."""
    n.late = None
    n.fall(G)


def served(steps, old=True):
    """After the period the secret draw is served again, unseen, with the old list of salts or new salts of the others. The fall comes after these steps."""
    def mid(n, ps, rec):
        period(ps[G])
        n.late = None
        try:
            salt = ask(n, ps[G], "link_salt", setup=ps[G].store["name"], members=ALL, draw=rec["draws"][G])
            if steps > 1:
                ask(n, ps[G], "link_send", salts=rec["salts"] if old else {**{j: n.draw()[:32] for j in ALL}, G: salt})
            if steps > 2:
                link_close(n, {G: ps[G]}, rec)
        finally:
            n.fall(G)
    return mid


def returns(steps):
    """After the period G restarts, on a true clock, and its secret draw is served again beside the old salts. The fall comes after these steps."""
    def mid(n, ps, rec):
        period(ps[G])
        n.stop(ps[G])
        n.late, q = None, Proc(n, ps[G].store, ps[G].pro, ps[G].ticks)
        try:
            ask(n, q, "link_salt", setup=q.store["name"], members=ALL, draw=rec["draws"][G])
            if steps > 1:
                ask(n, q, "link_send", salts=rec["salts"])
            if steps > 2:
                link_close(n, {G: q}, rec)
        finally:
            n.fall(G)
    return mid


def pending(n, ps, rec):
    """Before the period ends the secret draw is served again, unseen, and a run of links stops after its salt."""
    ask(n, ps[G], "link_salt", setup=ps[G].store["name"], members=ALL, draw=rec["draws"][G])


@play
def shifts(n, bare=False):
    """A run among three. Copies of two send Shift on a false top."""
    yield won(n)
    st, ps, kid = born(n, profile("runs"))
    lid = None if bare else links(n, ps, (G,))["lid"]
    items = [(batch(n, ps, kid, lid, ALL, ALL, x), x) for x in ("attempt", "gate")]
    top = top_of(n, ps, begin(n, ps, kid, ALL, S, items))
    again = copies(n, ps, [0, 2])
    shift(n, ps, top)
    shift(n, again, [Lin(5)])


@play
def false_rho(n, verdicts=False, bare=False, **more):
    """Key generation. Copies of all but the good holder take a false rho, and then two false values of t."""
    yield won(n)
    pro = profile(**more)
    ps = start(n, n.setup(3, 1), pro)
    n.late = ps[2]
    req = request(n, ps, H("profile", pro), None if bare else links(n, ps, (2,))["lid"], ALL, ALL, "key")
    macs = join(n, ps, req)
    keyed(n, ps, req)
    sent = joined(n, ps, macs)
    again = copies(n, ps, S)
    finish(n, ps, answer(n, ps, answer(n, ps, sent)))
    sent = answer(n, again, sent, Lin(5))
    if verdicts:
        answer(n, copies(n, again, S), sent, Lin(6))
        answer(n, again, sent, Lin(7))


def posed(n, st, ps, kid, lid, req, macs=None, members=ALL, who=S, **more):
    """After the fall the adversary plays G on this request, and the batch runs to its end. It gives the played process and the digest of the batch."""
    a = pose(n, st[G], ps[0].pro, lid, ps, members)
    adopt(a, req)
    mine = join(n, {G: a}, req)
    g = rounds(n, {**ps, G: a}, {**(macs or join(n, ps, req)), **mine})
    return a, g


@play
def stale(n, how):
    """While G stands, the others take ciphertexts that G did not make for this run. All join one name, and the others go on after the fall."""
    yield won(n)
    st, ps, kid = born(n, profile())
    other, rest = n.setup(3, 1, old=st), but(ps, G)
    if how in ("setup", "swap"):
        n.show([x["pair"] for x in other.values()])              # a set-up that the adversary dealt
    old = links(n, ps) if how == "old" else None
    if how == "setup":
        for j, p in ps.items():
            p.store = other[j]
    rec = link_open(n, ps, draws(n, ps, (G,)))
    lid = rec["lid"]
    link_close(n, {G: ps[G]}, rec)
    if how == "resalt":
        ask(n, ps[G], "link_salt", setup=st[G]["name"], members=ALL, draw=n.draw())
        new = ask(n, ps[G], "link_send", salts=rec["salts"])
    if how == "swap":
        for j, p in rest.items():
            p.store = other[j]
    parts = {j: {G: old["sent"][G][j] if how == "old" else new[j] if how == "resalt" else (forge(n, p, G, lid)[0], rec["sent"][G][j][1]) if how == "ct" else forge(n, p, G, lid)} for j, p in rest.items()}
    if how == "swap":
        for j, p in rest.items():
            parts[j][2 - j] = rec["sent"][2 - j][j][0], p.link_mac(n.peek(p.lasting(2 - j)), lid, 2 - j, j, rec["sent"][2 - j][j][0])
    if how == "reflect":
        parts = {j: {G: rec["sent"][j][G]} for j in rest}
    link_close(n, rest, rec, parts)
    for j, p in ps.items():
        p.store = st[j]
    req = request(n, ps, kid, lid, ALL, S, "attempt")
    macs = join(n, ps, req)
    leave(n)
    a, g = posed(n, st, rest, kid, lid, req, but(macs, G))
    twice(n, {**rest, G: a}, kid, g, S, [0])


@play
def restart(n, how, f=1, secret=(G,), later=False):
    """All sign once, and may link again in a later period. After the fall the others restart on the old bytes and take new ciphertexts under the old name of the run, or the recorded ones."""
    yield won(n, f)
    size, cross = 3 if f == 1 else 6, how == "cross"
    pro, who, prep = profile(f=f), list(range(f + 1)), list(range(2 * f + 1))
    st, ps, kid = born(n, pro, size, [5] if f == 2 else [])
    recs = [links(n, ps, secret) for _ in range(1 + cross)]
    lid, bytes_, asked = recs[-1]["lid"], draws(n, ps), {j: recs[0]["lid"] for j in prep if j != G}
    req = request(n, only(ps, prep), kid, lid, prep, who, "attempt", None, bytes_, asked)
    g = rounds(n, only(ps, prep), join(n, only(ps, prep), req))
    sign(n, only(ps, who), kid, g)
    if later:
        period(*ps.values())
        links(n, ps, (G,))
    leave(n)
    rest = start(n, st, pro, [j for j in prep if j != G])
    for rec in recs:
        parts = {j: {G: forge(n, p, G, lid)} for j, p in rest.items()} if rec["lid"] == lid and how != "same" else None
        if how == "ends":                                        # the ciphertexts of G and of the cheater 5 change places
            parts = {j: {a: (rec["sent"][b][j][0], p.link_mac(n.peek(p.lasting(a)), lid, a, j, rec["sent"][b][j][0])) for a, b in ((G, 5), (5, G))} for j, p in rest.items()}
        relink(n, rest, rec, parts)
    request(n, rest, kid, lid, prep, who, "attempt", None, bytes_, asked)
    a, g = posed(n, st, rest, kid, lid, req, members=recs[-1]["members"])
    sign(n, only({**rest, G: a}, who), kid, g, top=Lin(5))


@play
def foreign(n, how):
    """G is to send to ML-KEM keys of the adversary, from the message or from a set-up with strangers at the other places that is swapped in. It restarts, and its secret draw is served again."""
    yield won(n)
    st, ps, kid = born(n, profile())
    bytes_ = draws(n, ps, (G,))
    salts = {j: ask(n, p, "link_salt", setup=p.store["name"], members=ALL, draw=bytes_[j]) for j, p in ps.items()}
    if how == "message":
        ask(n, ps[G], "link_send", salts=salts, ek=[n.show(n.pair("kem"))[1] for _ in ps])
    else:
        ps[G].store = n.setup(3, 1, old=st, strangers=[0, 2])[G]
        n.show(ps[G].link_send(salts=salts))                     # the play goes on after a refusal
    n.stop(ps[G])
    ps[G] = n.late = Proc(n, st[G], ps[0].pro)
    ask(n, ps[G], "link_salt", setup=st[G]["name"], members=ALL, draw=bytes_[G])
    sent = {j: ask(n, p, "link_send", salts=salts) for j, p in ps.items()}
    lid = link_close(n, ps, dict(sent=sent, members=ALL, lid=ps[0].mem["pend"]["lid"]))["lid"]
    twice(n, ps, kid, batch(n, ps, kid, lid, ALL, S, "attempt"), S, [0])


@play
def early_salt(n):
    """The others draw their salts before they take ciphertexts. Copies from this time take new ones after the fall."""
    yield won(n)
    st, ps, kid = born(n, profile())
    rest, rec = but(ps, G), link_open(n, ps, draws(n, ps, (G,)))
    lid = rec["lid"]
    link_close(n, {G: ps[G]}, rec)
    req = request(n, ps, kid, lid, ALL, S, "attempt")
    again = copies(n, rest, rest)
    link_close(n, rest, rec)
    sign(n, only(ps, S), kid, rounds(n, ps, join(n, ps, req)))
    leave(n)
    link_close(n, again, rec, {j: {G: forge(n, p, G, lid)} for j, p in again.items()})
    a, g = posed(n, st, again, kid, lid, req)
    sign(n, only({**again, G: a}, S), kid, g, top=Lin(5))


@play
def carried(n, new=True):
    """Two stored copies carry one nonce into two new batches after the fall, under new links or under the old ones."""
    yield won(n)
    st, ps, kid = born(n, profile())
    lid = links(n, ps, (G,))["lid"]
    g = batch(n, ps, kid, lid, ALL, S, "attempt")
    stored = [copies(n, ps, [0, 2]) for _ in range(2)]
    leave(n)
    for i, rest in enumerate(stored):
        a = Proc(n, st[G], ps[0].pro) if new else pose(n, st[G], ps[0].pro, lid, rest, ALL)
        a.mem["items"][g, "nonce"] = dict(rest[0].mem["items"][g, "nonce"], mark=a.whole(kid), xi=a.src("xi", rest[0].mem["items"][g, "nonce"]["rid"]))
        now = {**rest, G: a}
        sign(n, only(now, S), kid, batch(n, now, kid, links(n, now)["lid"] if new else lid, ALL, S, "attempt", (g, "nonce")), top=Lin(5 + i))


@play
def moved(n):
    """A stored copy links anew after the fall, and is asked for its steps under the new link."""
    yield won(n)
    st, ps, kid = born(n, profile())
    g = batch(n, ps, kid, links(n, ps, (G,))["lid"], ALL, S, "attempt")
    rest = copies(n, ps, [0, 2])
    sign(n, only(ps, S), kid, g)
    leave(n)
    sign(n, {0: rest[0]}, kid, g, top=Lin(5), lid=links(n, {**rest, G: Proc(n, st[G], ps[0].pro)})["lid"])


@play
def loaded(n):
    """A stored copy loads its keys again after the fall, meets the old run on the old bytes, and takes a new ciphertext."""
    yield won(n)
    st, ps, kid = born(n, profile())
    rec = links(n, ps, (G,))
    g = batch(n, ps, kid, rec["lid"], ALL, S, "attempt")
    again = copies(n, ps, [0])
    sign(n, only(ps, S), kid, g)
    leave(n)
    again[0].load()
    relink(n, again, rec, {0: {G: forge(n, again[0], G, rec["lid"])}})
    sign(n, again, kid, g, top=Lin(5))


@play
def reloaded(n, how):
    """Nobody is copied and nobody falls. All load their keys, bring the count back by a spare salt or by the old run of links, which may end at a refusal, and meet the old batch on the old bytes."""
    yield won(n)
    st, ps, kid = born(n, profile())
    n.late = None
    rec, bytes_ = links(n, ps), draws(n, ps)
    sign(n, only(ps, S), kid, batch(n, ps, kid, rec["lid"], ALL, S, "attempt", bytes_=bytes_))
    for p in ps.values():
        p.load()
        if how == "spare":
            ask(n, p, "link_salt", setup=p.store["name"], members=ALL, draw=n.draw())
    if how == "relink":
        with suppress(Stall):
            relink(n, ps, rec)
    sign(n, only(ps, S), kid, batch(n, ps, kid, rec["lid"], ALL, S, "attempt", bytes_=bytes_), top=Lin(5))


@play
def two_links(n):
    """G joins under a link on its secret draw, and the others under a link on known draws. After the fall the adversary plays G under the second."""
    yield won(n)
    st, ps, kid = born(n, profile())
    known, secret = links(n, ps)["lid"], links(n, ps, (G,))["lid"]
    rest = but(ps, G)
    req = request(n, ps, kid, known, ALL, S, "attempt", asked={G: secret})
    join(n, {G: ps[G]}, dict(req, lid=secret))
    macs = join(n, rest, req)
    leave(n)
    a, g = posed(n, st, rest, kid, known, req, macs)
    twice(n, {**rest, G: a}, kid, g, S, [0])


@play
def old_attempt(n):
    """After the fall stored copies link anew. A run on a new attempt also names the attempt of the first run, reads the keys of the new link for both, and takes false tops."""
    yield won(n)
    st, ps, kid = born(n, profile("runs"))
    lid = links(n, ps, (G,))["lid"]
    items = [(batch(n, ps, kid, lid, ALL, ALL, x), x) for x in ("attempt", "gate")]
    rest = copies(n, ps, [0, 2])
    run(n, ps, kid, ALL, S, items)
    leave(n)
    now = {**rest, G: Proc(n, st[G], ps[0].pro)}
    new = links(n, now)["lid"]
    begin(n, rest, kid, ALL, [0, 2], [(batch(n, now, kid, new, ALL, ALL, x), x) for x in ("attempt", "gate")] + items[:1])
    shift(n, rest, [Lin(5), Lin(6)])


@play
def old_gate(n, new=False):
    """After the fall stored copies link anew, and run a new attempt up to Low, beside the gate that the first run has opened or a new one. The judge asks for the response of this attempt."""
    out = []
    yield lambda: len(out) == 2 and n.covered(1) and out[0] not in n.released and n.can(n.value(st[0]["name"], "xi", out[0]) + number("c", "other", out[1]) * n.key)
    st, ps, kid = born(n, profile("runs"))
    lid = links(n, ps, (G,))["lid"]
    items = [(batch(n, ps, kid, lid, ALL, ALL, x), x) for x in ("attempt", "gate")]
    rest = copies(n, ps, [0, 2])
    run(n, ps, kid, ALL, S, items)
    leave(n)
    a, gate = Proc(n, st[G], ps[0].pro), rest[0].mem["items"][items[1]]
    a.mem["items"][items[1]] = dict(gate, mark=a.whole(kid), mask=a.src("gate", gate["rid"]))
    now = {**rest, G: a}
    lid = links(n, now)["lid"]
    items[:1 + new] = [(batch(n, now, kid, lid, ALL, ALL, x), x) for x in ("attempt", "gate")[:1 + new]]
    out += [a.mem["items"][items[0]]["rid"], run(n, now, kid, ALL, [0, 2], items, "other", release=False)[0]]


@play
def renamed(n):
    """Stored copies run an old attempt after the fall, under the name of a new link."""
    yield won(n)
    st, ps, kid = born(n, profile("runs"))
    lid = links(n, ps, (G,))["lid"]
    items = [(batch(n, ps, kid, lid, ALL, ALL, x), x) for x in ("gate", "attempt")]
    rest = copies(n, ps, [0, 2])
    run(n, ps, kid, ALL, S, items)
    leave(n)
    new = links(n, {**rest, G: Proc(n, st[G], ps[0].pro)})["lid"]
    begin(n, rest, kid, ALL, [0, 2], items, lid=new)
    shift(n, rest, [Lin(5)])


@play
def odd_list(n, members, size=4):
    """A run of links on a list that the table bars, and then the story among the first three."""
    yield won(n)
    st, ps, kid = born(n, profile(), size)
    who = only(ps, [j for j in ps if j in members or j == G])
    lid = links(n, who, (G,), members=members)["lid"]
    twice(n, ps, kid, batch(n, only(ps, ALL), kid, lid, ALL, S, "attempt"), S, [0])
