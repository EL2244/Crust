"""Plays on Tables A and D, for key_moves_inputs.py. Those on Table E follow in _key_moves_disputes.py."""
from _key_moves_move import *
from _key_moves_world import *

SHIFT = const([1, 2])


def pair(net, N, C, w=(2, 2), C2=None, ok=True, **change):
    A = must(born(net, N, C, w=w))
    B = must(child(A, C2 or C, **change))
    if ok:
        must(approve(A, B))
    return A, B


def other(N, C): return set(sorted(set(range(1, N + 1)) - C)[:len(C)])
def fake(A, row=None, copy=True): return Com(A.net, row or A.row, seats(row or A.row)).run(pk=public(A.rec) if copy else None)
def old_side(r, **k): return r.hello([m for m in r.ms if not m[0]]).open(**k)
def finish(r, **k): return (lambda t: must(post(r.A, t)) and seen(t, r.A, r.B))(r.trigger(**k))
def kems(net, K): return {(1, j): net.Device(net, "x", True).pub[3] for j in K.good}
def swapped(K, place, keys): return {j: tuple(keys[1, j] if n == place and (1, j) in keys else v for n, v in enumerate(k)) for j, k in K.items()}


def cheat(A, B, side=0, fit=None, true_O=True, **how):
    """A cheater shifts its message. It sends the true O and fits its polynomial to the nodes, or it shifts its O so that its own proof is true."""
    K = (A, B)[side]
    c = K.p[min(K.C)]
    c.lie = dict(shift=SHIFT, nodes=fit or K.good[:2 * K.f])
    if not true_O:
        c.lie["O"] = lambda r: dot(weigh(r["dm"])[0], SHIFT) * weigh(r["dm"])[1]
    return Run(A, B, **how).ahead(), (side, min(K.C))


def calm(net, N, C):
    A, B = pair(net, N, C, (2, 4, 4), ok=False)
    moved(A, B)
    [x.start() for x in B.p.values()]
    E = child(B, other(N, C), 2)
    moved(B, E, S=(tuple(B.good), tuple(E.good)))
    return all(K.p[j].gone for K in (A, B) for j in K.good) and kept(E) and not net.refused and Taker(net, "v").key(kid=A.kid, cert=A.cert, **A.docs)


def retry(net, N, C):
    """A false message is refused, a dropped child closes, and the next number moves the key."""
    A, B = pair(net, N, C, (2, 4, 4))
    r = cheat(A, B)[0].passes()
    if post(A, r.trigger()) or len(r.got) != 2 * N - 1:
        return False
    A.p[min(C)].lie = {}
    E = child(A, C, 2)
    seen(moved(A, E), B)
    return all(K.p[j].gone for K in (A, B) for j in K.good) and kept(E)


def repaired(net, N, C):
    """A seat on each side is approved and handed over after the approval of the move. The new devices take part in two moves."""
    from _key_moves_seats import repair
    A, B = pair(net, N, C, (2, 4, 4))
    ca, cb, u, v = dict(A.p), dict(B.p), A.good[0], B.good[0]
    (x, sx, rx), (y, sy, ry) = repair(A, ca, u, 1), repair(B, cb, v, 1)
    E = child(B, C, 2)
    for K, L, cur, dev, who in ((A, B, (ca, cb), {(0, u): rx, (1, v): ry}, {(0, u): x, (1, v): y}), (B, E, (cb, E.p), {(0, v): ry}, {(0, v): y})):
        K is A or must(approve(K, L))
        r = Run(K, L, dev=dev, who=who, joins={rx: sx, ry: sy}).ahead()
        finish(r.passes([(k, j, d) for k, c in enumerate(cur) for j, d in c.items()]))
        [d.start() for d in cur[1].values()]
    return x.gone and y.gone and kept(E)


def budget(net, N, C, how):
    """More views than the budget allows."""
    row = (N, len(C), len(C), "moves", (1, 1)) if how == "row" else row_of(N, w=(2, 4, 4) if how in ("copy", "fake") else (2, 2))
    A = must(Com(net, row, C, **(dict(w=1) if how == "first" else {})).run())
    B = must(child(A, C, row=row_of(N, w=(2, 2)) if how == "copy" else None, **(dict(w=1) if how == "child" else {})))
    how == "none" or must(approve(A, B))
    Run(A, B).hello().open()
    if how in ("list", "copy", "fake", "twice", "number", "none"):
        up = must(child(A, seats(row), row=row_of(N, w=(3, 3, 3)))) if how == "fake" else A      # cheaters, as a false parent with another list
        E = must(child(up, C, 2 if how in ("list", "copy", "fake") else 1))
        how == "none" or must(approve(A, E, 1 if how == "twice" else 2))
        Run(A, E).hello().open()


def larger(net, N, C):
    """A child of ten seats with three exposed gives a parent of four a set of cheaters."""
    A, B = pair(net, N, C, C2={1, 2, 3}, row=row_of(10, w=(2, 2)))
    old_side(Run(A, B, S=(pick(A), (1, 2, 3))))


def planted(net, N, C, gen):
    A = born(net, N, C)
    Z = fake(A, copy=False)
    net.planted.add(public(Z.rec))
    B = must(child(Z, C, gen))
    Taker(net, "verifier").key(kid=B.kid, cert=B.cert, **B.docs)


def relabelled(net, N, C, how):
    """A verifier holds the true description. It gets the true certificate beside a record with a key of the adversary, or record and certificate of a run on a second description with these devices at their seats.
    This description has cheaters at six more seats, or it is that of a child of a false parent."""
    A = born(net, N, C)
    if how == "record":
        Z = fake(A, copy=False)
        net.planted.add(public(Z.rec))
        return Taker(net, "verifier").key(kid=A.kid, rec=A.rec | dict(rho=Z.rec["rho"], t=Z.rec["t"]), desc=A.d, cert=A.cert)
    if how == "child":
        Z = must(child(fake(A, copy=False), C, devs=A.p))
    else:
        row = row_of(10)
        Z = must(Com(net, row, set(seats(row)) - set(A.good), devs={j: A.p.get(j) or net.Device(net, ("z", j), True) for j in seats(row)}).run())
    if net.spans(Z.key) == D:
        net.planted.add(public(Z.rec))
    Taker(net, "verifier").key(kid=Z.kid, rec=Z.rec, desc=A.d, cert=Z.cert)


def early(net, N, C):
    """New parties are shown a trigger that the file does not show. It is posted later."""
    A, B = pair(net, N, C)
    t = Run(A, B).ahead().passes().trigger()
    seen(t, B), must(post(A, t)), seen(t, A)


def listed(net, N, C, place):
    """The description lists keys of the adversary at honest seats."""
    A = born(net, N, C) if place == 3 else None
    B = Com(net, row_of(N, w=(2, 2)), C, A, int(place == 3))
    B.d["keys"] = swapped(B.d["keys"], place, kems(net, B))
    must(B.run())
    if A:
        must(approve(A, B)), old_side(Run(A, B))


def papers(net, N, C, how):
    """Old members get a record or a description of the child that is not the true one."""
    A, B = pair(net, N, C, ok=how != "certificate")
    d = B.d | dict(keys=swapped(B.d["keys"], 3, kems(net, B)))
    rec = B.rec if how == "description" else B.rec | dict(did=H("description", d))
    if how == "certificate":
        B.kid = H("id", rec)
        net.coms.remove(B), must(approve(A, B))
    old_side(Run(A, B, docs={0: A.docs, 1: dict(rec=rec, desc=d)}))


class Host(Party):
    """The application behind a seat in the parent and a seat in a child."""

    def approve(s, kid, pk, m): s.ok = (kid, pk, m)

    @step("kid", "pk", "m")
    def allows(s, kid, pk, m):
        s.need(by_kid=kid == s.ok[0])
        return (pk, m) == s.ok[1:]


def hosts(net, N, C):
    A, B = pair(net, N, C, ok=False)
    hs = [Host(net, j) for j in A.good]
    [h.approve(B.kid, public(B.rec), b"m") for h in hs]
    if all(h.allows(kid=A.kid, pk=public(A.rec), m=b"m") for h in hs):
        net.wins.add("signed")


def shut(B): return [B.p[j].closed(kid=B.kid) for j in B.good]


def back(net, N, C):
    """After the trigger an approval names the old parent again, which closes the live child."""
    A, B = pair(net, N, C, (2, 4, 4))
    t = Run(A, B).ahead().passes().trigger()
    must(post(A, t)), must(approve(A, child(A, C, 2)))
    shut(B), seen(t, A)


def foreign(net, N, C, how):
    """Cheaters copy the public key, move it among themselves and show their trigger."""
    A, B = pair(net, N, C)
    Y = fake(A)
    Z = child(Y, seats(A.row))
    t = Run(Y, Z).ahead().passes().trigger()
    must(approve(Y, Z) and post(Y, t) if how == "file" else post(A, t))
    seen(t, A)


def crash(net, N, C):
    """One old device stops after it has stored the trigger, starts again and is read later."""
    A, B = pair(net, N, C, ok=False)
    x = A.p[A.good[0]]
    x.crash = "trigger stored"
    moved(A, B)
    x.start(), x.read()


def apart(net, N, C, how):
    """The child reads another channel or file, where the adversary closes its move."""
    A = born(net, N, C, w=(2, 4, 4))
    if how == "file":
        up = child(A, C)
        moved(A, up)
        A = up
    g = A.d["gen"] + 1
    B = must(child(A, C, g, **(dict(kid0=A.kid) if how == "file" else dict(channel="other"))))
    own = lambda n: B.channel.move(kid0=B.d["kid0"], number=n, parent=A.kid, child=B.kid)
    must(approve(A, B)), own(g)
    t = Run(A, B).ahead().passes().trigger()
    own(g + 1), shut(B)
    must(post(A, t)), seen(t, A)


def other_key(net, N, C):
    A, B = pair(net, N, C, rho=ZERO)
    Run(A, B).ahead().passes()


def lower(net, N, C, form):
    A = born(net, N, C, form, None if form != "moves" else (2, 4, 4))
    if form == "moves":
        B = child(A, C, 2)
        moved(A, B)
        A = B
    E = must(child(A, C, 1))
    must(approve(A, E, 3)), Run(A, E).hello().open()


def late(net, N, C, how):
    """Runs of a move after a later approval or after its trigger."""
    A, B = pair(net, N, C, (2, 4, 4))
    t = Run(A, B).ahead().passes().trigger()
    must(approve(A, child(A, C, 2)) if how == "later" else post(A, t))
    post(A, Run(A, B).ahead().passes().trigger())


def given(net, N, C):
    A, B = pair(net, N, C)
    finish(Run(A, B, dif=SHIFT).ahead().passes())


def grandchild(net, N, C):
    """A true trigger is held back while a false run overwrites dif' at the child. The trigger is posted, the child is not shown it and moves the key on."""
    A, B = pair(net, N, C, (2, 4, 4))
    true = Run(A, B).ahead().passes().trigger()
    r = cheat(A, B)[0].passes()
    must(post(A, true))
    E = must(child(B, C, 2))
    must(approve(B, E))
    t = Run(B, E, dif=r.got[-1]["dif"]).ahead().passes().trigger()
    must(post(B, t)), seen(t, A, B, E)


def short(net, N, C, side):
    A, B = pair(net, N, C)
    S = [pick(A), pick(B)]
    S[side] = tuple(sorted(C))
    if not side:
        Run(A, B).hello().open()
    r = Run(A, B, S=tuple(S))
    old_side(r) if side else r.hello().open()


def again(net, N, C):
    """A second run under the list of the first, so under the same name, on another digest."""
    A, B = pair(net, N, C)
    first = Run(A, B).ahead()
    r = Run(A, B).hello()
    r.nonces = first.nonces
    r.open().echo().prove()


def twisted(net, N, C):
    """One honest member holds another set under the same name."""
    A, B = pair(net, N, C)
    good = sorted(set(A.good) - {1})[:A.T - 2]
    S, S2 = (tuple(sorted([1, c] + good)) for c in (min(C), max(C)))
    for h in [None] + [j for j in S if j not in C]:
        r = Run(A, B, S=(S, pick(B)))
        r.req["dev"][0, max(C)] = 0
        r.reqs[0, h] = r.req | dict(S=(S2, pick(B)))
        r.hello().open()


def keys_given(net, N, C):
    A, B = pair(net, N, C)
    r = Run(A, B)
    old_side(r, keys={m: B.d["keys"][m[1]][3] for m in r.ms if m[0]} | kems(net, B))


def planted_cts(net, N, C, how):
    """A true run comes first. In a second run the coordinator puts ciphertexts of its own before the new side, so it knows the links of the new members to the old side."""
    A, B = pair(net, N, C)
    Run(A, B).hello().open()

    def change(m, got):
        for a, g in got.items():
            cn = net.rng.bytes(32)
            net.tell(cn)
            g = got[a] = g | dict(ct=net.show(net.encaps(B.d["keys"][m[1]][3], cn)[0]))
            if how == "list":
                g["hashes"] = [H("ciphertext", g["ct"])] * len(g["hashes"])
        return got
    Run(A, B).hello().open(change=change)


def split(r):
    """Another entry of a cheater for the new side."""
    c = (0, min(r.A.C))
    return {m: r.items | {c: (r.items[c][0] + SHIFT, r.items[c][1])} for m in r.ms if m[0]}


def unechoed(net, N, C, how):
    A, B = pair(net, N, C)
    r = Run(A, B).hello().open()
    if how == "split":
        r.echo(split(r)).prove(False)
    elif how == "terms":
        r.echo(split(r))
        [net.show(r.who[m].terms(run=r.id[m])) for m in r.ms]
    elif how == "shown":
        r.echo().prove().passes(change=lambda k, j: dict(items=split(r)[r.ms[-1]]) if k else {})
        [net.show(r.who[m].terms(run=r.id[m])) for m in r.ms]
    else:
        r.echo().prove()
        r.items = split(r)[r.ms[-1]]
        r.echo().prove(False)


def entries(net, N, C, how):
    A, B = pair(net, N, C)
    if how == "O":
        r, c = cheat(A, B, true_O=False)
        r.O[0, 99] = -sum(r.O.values(), Lin(0))
        return finish(r.passes())
    r = Run(A, B).hello().open()
    h = (0, A.good[0])
    r.items = r.items | ({(1, 99): (SHIFT, Lin(0))} if how == "extra" else {h: (r.items[h][0] + SHIFT, r.items[h][1])})
    finish(r.echo().prove().passes())


def seats_of_cheaters(net, N, C):
    A, B = pair(net, N, C)
    finish(Run(A, B, S=(tuple(sorted(C)),) * 2).ahead().passes())


def handed(net, N, C, how):
    """Step 6 takes dm, the weights or dif' from the request."""
    A, B = pair(net, N, C)
    c = (0, min(C))
    if how == "lam":
        A.p[c[1]].lie = dict(lam=5)
    r = Run(A, B).ahead()
    dm = A.p[c[1]].mem["runs"][r.id[c]]["dm"]
    g = weigh(dm)[0]
    items = r.items | {c: (r.items[c][0] + const([g[1], -g[0]]), r.items[c][1])}
    finish(r.passes(change=lambda k, j: dict(dm=dict(dm=dm, items=items), lam=dict(lam={c: 5}), dif=dict(dif=SHIFT))[how]))


def shifted(net, N, C, how):
    """A false message in step 4, and a way past one test of steps 6 and 7."""
    A, B = pair(net, N, C)
    r, c = cheat(A, B, true_O=how not in ("sum", "O"), fit=A.good if how == "degree" else None)
    x, change, h = A.p[c[1]], (lambda k, j: {}), (1, B.good[0])
    if how == "omit":
        del r.out[c]
    if how == "O":
        gap = sum(r.O.values(), Lin(0))
        change = lambda k, j: dict(O=r.O | ({c: r.O[c] - gap} if k else {h: r.O[h] - gap}))
    if how == "digest":
        run = x.mem["runs"][r.id[c]]
        fit = lambda j: through({0: Lin(0)} | {y: x.true(run, c, r.O[c], run["g0"], y, run["dm"]) for y in ([j] + [v for v in A.good if v != j])[:2 * A.f]})[1:]
        change = lambda k, j: {} if k else dict(polys=r.polys(0) | {c: (run["g0"], fit(j))})
    r.passes(change=change)
    if how == "forged":
        r.got.append(r.got[0] | dict(seat=A.good[-1]))
    finish(r)


def posted(net, N, C, how):
    A, B = pair(net, N, C)
    r = Run(A, B).ahead().passes()
    if how == "dif":
        return finish(r, dif=SHIFT)
    Y = fake(A)
    Z = child(Y, seats(A.row))
    r.got = [v | dict(sig=K.p[v["seat"]].sign("id", "pass", v)) for K, kid in ((Y, A.kid), (Z, B.kid)) for j in K.p for v in [dict(kid=kid, seat=j, dev=0, dm=ZERO, O=r.O, dif=SHIFT, shown=ZERO)]]
    r.req["docs"] = {0: Y.docs, 1: dict(rec=B.rec, desc=Z.d | dict(parent=A.kid))}
    finish(r)


def two_runs(net, N, C):
    """Old parties pass on one run and new parties on another."""
    A, B = pair(net, N, C)
    a, c = cheat(A, B, true_O=False)
    b = Run(A, B).ahead()
    O = {m: (b if m[0] else a).O[m] for m in a.ms}
    a.got = [v for k, r in enumerate((a, b)) for x in (A, B)[k].p.values() for v in [r.ask(k, x, O=O)] if v]
    finish(a)


def bare(net, N, C, how):
    """New devices pass, start again, and lack the certificate, the note of their echo or dif'."""
    A, B = pair(net, N, C, deliver=how != "certificate")
    r = Run(A, B).ahead().passes()
    [B.p[j].start() or how == "note" and B.p[j].abandon() for j in B.good]
    finish(r)


def held(net, N, C, how):
    """The coordinator holds the passes back until the child is given up."""
    A, B = pair(net, N, C, (2, 4, 4))
    t = Run(A, B).ahead().passes().trigger()
    if how == "seat":
        newcomer(B, B.good[0], 1)
    elif how != "own":
        must(approve(A, child(A, C, 2)))
    shut(B)
    how == "shown" or must(post(A, t))
    seen(t, A)


def reused(net, N, C, how):
    """Passes of one move are posted under a later approval: with the kids swapped, for the same pair, or for the child as its own parent."""
    A, B = pair(net, N, C, (2, 4, 4), ok=how in ("again", "back"))
    if how in ("again", "back"):
        t = Run(A, B).ahead().passes().trigger()
        n = 2 if how == "again" else 3
        must(approve(A, B, 2) if how == "again" else approve(A, must(child(A, C, 2))))
        shut(B)
        how == "again" or must(approve(A, B, 3))
        return must(post(A, t | dict(number=n))), seen(t | dict(number=n), A)
    t, n = moved(A, B), 2
    if how == "deep":
        E = must(child(B, C, 2))
        t, A, B, n = moved(B, E), B, E, 3
    Z = B if how == "self" else A
    must(approve(B, Z, n))
    u = t | dict(number=n, kids=(B.kid, Z.kid), docs={0: B.docs, 1: Z.docs}, passes=[x for x in t["passes"] if x["kid"] in (B.kid, Z.kid)])
    must(post(A, u)), seen(u, B), [B.p[j].start() for j in B.good]


def live_child(net, N, C, how):
    """The newest committee is shown an older trigger, or the approval of its own child."""
    A, B = pair(net, N, C, (2, 4, 4), ok=False)
    t = moved(A, B)
    E = child(B, C, 2)
    if how == "parent":
        return must(approve(B, E)), shut(B)
    moved(B, E), seen(t, E)


def spent(net, N, C):
    A, B = pair(net, N, C, ok=False)
    moved(A, B)
    [B.p[c].read() for c in C]


def strange(net, N, C):
    A = must(born(net, N, C, w=(2, 2), version="other"))
    moved(A, must(child(A, C, version="other")))


ONE, TWO = SIZES[:1], SIZES[1:]
SECOND = both(relabelled, "ten", sizes=ONE) + both(relabelled, "child")
TABLE = [("row", "a whole row of the code: the list (1, 1) gives views past the budget", both(budget, "row")), ("variance", "generation 0 at its factor: the same", both(budget, "first")),
         ("variance", "a child at its factor: the same", both(budget, "child")), ("in list", "a generation within the list: the same", both(budget, "list")),
         ("own keys", "the own keys stand in the description: the key shows", both(listed, 1)), ("own link", "the own key for links stands there: the same", both(listed, 3)),
         ("generation 0", "a verifier reads generation 0 only: it takes a key of the adversary", both(planted, 1)), ("no parent, birth lower", "generation 0 has no parent, and a Birth lies above its parent: the same", both(planted, 0)),
         ("verifier record", "a verifier hashes the record: the same", both(relabelled, "record")),
         ("verifier description, verifier length, one place", "a verifier hashes its description and tests the length of the record, and a device takes one place: the same", SECOND),
         ("by kid", "an approval of a message names kid: hosts of the parent allow a message of a child", both(hosts)),
         ("number rises", "a number is approved once: views past the budget", both(budget, "twice")), ("parent newest", "the parent is the newest committee: the key is lost", both(back)),
         ("own file", "triggers count in the own file: the key is lost", both(foreign, "file")), ("start erases on a trigger", "a start completes the erasure on a trigger: one late read opens seeds", both(crash)),
         ("approval", "a move needs its approval: views past the budget", both(budget, "none")), ("number", "the generation is the approved number: the same", both(budget, "number")),
         ("copies row, birth row", "the row is copied, in steps 1 and 2: views past the budget", both(budget, "copy")), ("copies row, birth row", "the same tests: a larger child shows the key", both(larger, sizes=ONE)),
         ("copies row, parent", "row and name of the parent in step 2, on a child of a false parent: views past the budget", both(budget, "fake")),
         ("copies channel, birth channel", "the channel is copied: the key is lost", both(apart, "channel")), ("copies kid0, birth kid0", "the file is copied: the same", both(apart, "file")),
         ("record", "the record of the other side hashes to its kid: the key shows", both(papers, "record")), ("description", "its description hashes to did: the same", both(papers, "description")),
         ("certificate", "the certificate of the child: the same", both(papers, "certificate")), ("own dif", "an old party forms dif: a false difference is shown", both(given)),
         ("own trigger", "its dif comes from the stored trigger of its kid: the same", both(grandchild)),
         ("sets", "T seats in the new set: the key shows", both(short, 1)), ("sets", "T seats in the old set: the same", both(short, 0)), ("own bytes", "the own bytes in the list: a sum on the key shows", both(again)),
         ("sets in mv", "the sets in mv: the key shows", both(twisted, sizes=TWO)), ("link from device", "keys for links from the device: the key shows", both(keys_given)),
         ("signed list", "the signature on the hashes of ciphertexts: the same", both(planted_cts, "list")), ("own ciphertext", "the hash at the own place: the same", both(planted_cts, "hash")),
         ("echo", "the echo: a sum on the key shows", both(unechoed, "split")), ("once", "one list in step 5: the same", both(unechoed, "twice")), ("terms after echo", "terms only after O: the same", both(unechoed, "terms")),
         ("echoed dm", "terms on the dm of the echo, whatever step 6 showed: the same", both(unechoed, "shown")),
         ("count, pass count", "2T entries in steps 5 and 6: a false difference is shown", both(entries, "extra")), ("pass count", "2T values O: the same", both(entries, "O")),
         ("pass sets", "the sets in step 6: the same", both(seats_of_cheaters)), ("form dm", "dm is formed: the same", both(handed, "dm")), ("form weights", "the weights are formed: the same", both(handed, "lam")),
         ("form dif", "dif' is formed: the same", both(handed, "dif")), ("sum zero", "the O sum to zero: the same", both(shifted, "sum")), ("each polynomial", "a polynomial for each member: the same", both(shifted, "omit")),
         ("degree", "2f coefficients: the same", both(shifted, "degree")), ("point", "the own point: the same", both(shifted, "point")),
         ("certificate first", "the certificate on disk before the pass: the key is lost", both(bare, "certificate")), ("note", "the note of the echo before the pass: the same", both(bare, "note")),
         ("word note", "no erasure on a word after the note: the same", both(bare, "note")), ("closed number", "a closing number above the own generation: the same", both(held, "own")),
         ("trigger approval", "a trigger needs the approval of its move: the key is lost", both(foreign, "posted")), ("trigger docs", "records and descriptions of a trigger: a false difference is shown", both(posted, "docs")),
         ("approval fits", "the new description has number and parent of the approval: the key is lost", [p for how in ("swap", "deep", "again", "back", "self") for p in both(reused, how)]),
         ("pass signature", "the signature of a pass: the same", both(shifted, "forged")), ("one O", "one list of O: the same", both(shifted, "O")), ("one dif", "one dif': the same", both(posted, "dif")),
         ("one digest", "one digest on each side: the same", both(shifted, "digest")), ("all seats", "a pass or an excuse for each seat: the same", both(shifted, "few")),
         ("take newest", "the channel takes the newest number only: the key is lost", both(held, "take")), ("shown", "the file shows the trigger: the same", both(held, "shown")),
         ("closed by a move", "the approval of a seat closes nothing: the same", both(held, "seat")), ("closed parent", "a closing approval names the own parent: the same", both(live_child, "parent")),
         ("order above", "a trigger of a higher order: the same", both(live_child, "order"))]
IDLE = [("version", "the version", both(strange)), ("no parent", "no parent in generation 0, alone", both(planted, 0)), ("birth docs, birth row, birth channel, birth kid0, birth key, birth lower, birth form moves", "the tests of step 1 alone", both(budget, "copy") + both(apart, "channel")), ("copies row, copies channel, copies kid0", "the tests on copies in step 2 alone", both(budget, "copy") + both(apart, "channel") + both(apart, "file")),
        ("parent", "the name of the parent in step 2", both(budget, "fake")), ("copies key, birth key", "the copy of the public key, since signing is not run", both(other_key)),
        ("form moves, birth form moves", "the form of a parent, since other forms list one factor", both(lower, "seats")), ("lower, birth lower", "a generation above the parent's", both(lower, "moves")),
        ("newest", "no service after a later approval", both(late, "later")), ("no trigger, take once", "no service and no second trigger after the first", both(late, "after")),
        ("count", "the count in step 5 alone", both(entries, "extra")), ("own entry", "the own entry in step 5", both(entries, "own")), ("one dm", "one dm in a trigger", both(two_runs)), ("store dif", "dif' on disk before the pass", both(bare, "dif")),
        ("verifier description, verifier length", "the hash of the description and the length at a verifier, beside one place", SECOND), ("verifier description, one place", "this hash and one place, beside the length, among the moves on a verifier", SECOND),
        ("verifier length, one place", "the length and one place, beside this hash, among the moves on a verifier", SECOND), ("shown new", "the shown trigger at a new party", both(early)),
        ("erase birth key, erase link key", "the erasure of the keys for Birth and links", both(spent))]
HONEST = well(calm) + well(retry) + well(repaired)

from _key_moves_disputes import MORE, MORE_IDLE, MORE_HONEST  # noqa: E402

TABLE, IDLE, HONEST = TABLE + MORE, IDLE + MORE_IDLE, HONEST + MORE_HONEST
