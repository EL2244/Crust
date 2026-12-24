"""Plays on Table C (the form with epochs), honest runs, and the rows of _key_moves_seats.py."""
from _key_moves_seats import *


def turned(K, cur, **at): return K.channel.turn(kid0=K.kid, kid=K.kid, devices={j: at.get("o%d" % j, x.order) for j, x in cur.items()})


def aged(net, N, C):
    """Seat r was read in the first epoch and has an honest device since the second. Gives the committee, its devices, r, its old device, S and the honest set in S."""
    K = born(net, N, C, "epochs")
    cur, r = dict(K.p), K.good[0]
    must(turned(K, cur))
    old = cur[r]
    old.read(), K.C.add(r)
    spy = net.Device(net, "spy", True)
    spy.disk, spy.pub = wire(old.disk), old.pub
    cur[r] = repair(K, cur, r, 1)[0]
    must(turned(K, cur))
    old.draw(kid=K.kid)
    S = drawn(N, C)
    return K, cur, r, spy, S, tuple(j for j in S if j not in C)


def renewal(K, cur, S, keys=lambda j, k: k, extra=lambda j: {}, boxes=lambda j, b, rn: dict(boxes=b), roots=lambda j, own: {k: v for o in own.values() for k, v in o.items()}, sigs=lambda j, s: s):
    """One run. The functions let the coordinator change what each member gets. Gives the digest that each member has stored."""
    ek, strings = {j: cur[j].draw(kid=K.kid) for j in S}, {j: cur[j].renew(kid=K.kid, S=S) or ZERO for j in S}
    out = {j: cur[j].deal(keys=keys(j, {l: must(k) for l, k in ek.items()}), strings=strings, **extra(j)) or {} for j in S}
    own = {j: cur[j].unpack(**boxes(j, {a: out[a][j] for a in S if j in out[a]}, cur[j].mem.get("renew", {}).get("rn"))) or {} for j in S}
    sig = {j: cur[j].vouch(roots=roots(j, own)) for j in S}
    return {j: cur[j].settle(sigs=sigs(j, sig)) for j in S}


def planted(net, N, C, how):
    """The coordinator plants bytes of its own for the honest set, whose old check seed it knows from the seat that was once read."""
    K, cur, r, spy, S, G = aged(net, N, C)
    a, mine = dealer(K.row, G), spy.fresh
    h = max(j for j in G if j != a)
    want = lambda j, b: [U for U in groups(K.row, S) if j in U and dealer(K.row, U) == b]
    box = lambda j, b, rn, sets_, pick=lambda U: mine(): boxed(net, cur[j].disk["ek"][2], mine(), rn, b, j, [pick(U) for U in sets_])
    swap = lambda j, b, rn: dict(boxes={**b, a: box(j, a, rn, want(j, a))} if j == h else b)
    fill = lambda j, own, of: {(x, y): own[of].get((x, y)) or own[of].get((y, x)) or own[min(x, y)].get((min(x, y), max(x, y)), ZERO) for x in S for y in S if x != y}
    how_ = dict(boxes=swap)
    if how == "own":
        how_["roots"] = lambda j, own: fill(j, own, a)
    if how == "all":
        how_.update(roots=lambda j, own: fill(j, own, h if j == h else a), sigs=lambda j, s: {l: v or ZERO for l, v in s.items()})
    if how in ("dealer", "copy"):
        table = {U: mine() for U in groups(K.row, S)}
        by = lambda j: {U: min(set(inside(U)) - {j}) for U in table if j in U}
        if how == "dealer":
            how_ = dict(extra=lambda j: dict(dealers=by(j)), boxes=lambda j, b, rn: dict(boxes={l: box(j, l, rn, [U for U, x in by(j).items() if x == l], table.get) for l in S if l != j}))
        else:
            how_ = dict(boxes=lambda j, b, rn: dict(boxes={l: box(j, l, rn, want(j, l), table.get) for l in S if l != j}, mine={U: table[U] for U in want(j, j)}))
    if how in ("key", "place", "both"):
        sk, ek = net.pair("kem")
        net.tell(sk)
        lists = lambda j, k: {**k, h: (ek, ZERO if how != "place" else k[h][1])} if j != h or how != "key" else k
        def again(j, b, rn):
            if j != h:
                return dict(boxes=b)
            open_ = lambda l, ct, x: cut32(xor(x, net.F(net.decaps(sk, ct), "renew pad", cur[l].mem.get("renew", {}).get("rn"), l, h, ct, size=len(x))))
            return dict(boxes={l: boxed(net, cur[h].disk["ek"][2], mine(), rn, l, h, open_(l, *m)) for l, m in b.items()})
        how_ = dict(keys=lists, boxes=again)
    pool(K, cur, S, renewal(K, cur, S, **how_))


def stale(net, N, C, how):
    """No renewal, or the old device of the seat that was read acts in the new epoch."""
    K, cur, r, spy, S, G = aged(net, N, C)
    if how == "skip":
        return pool(K, cur, S)
    spy.record = lambda kid: K.file["records"][-1]
    cur = {**cur, r: spy}
    pool(K, cur, S, renewal(K, cur, S, extra=lambda j: dict(devs={l: cur[l].order for l in S})))


def split(net, N, C, how):
    """Two complete runs, one for each end of an honest pair, and a true complaint."""
    K, cur, r, spy, S, G = aged(net, N, C)
    p, j, every = *[l for l in G if l != r][-1:], max(set(K.p) - C - {r} - set(G[-1:]) if how == "tie" else set(G) - {max(set(G) - {r})}), tuple(K.p)
    one, two = (renewal(K, cur, every if how == "tie" else S) for _ in range(2))
    if how == "tie":
        for l, d in ((p, one), (j, two)):
            must(cur[l].tie(kid=K.kid, label=b"tie", digest=d[l], devs={l: cur[l].order}, joins={}))
        return quarrel(cur, b"tie", None, p, j, must(cur[p].shown(name=b"tie", j=j)))
    pool(K, cur, S, one)
    pid = pool(K, cur, S, {**one, j: two[j]})
    c = must(cur[j].object(name=pid[j], G=G, p=p, a=must(cur[p].poolkey(pid=pid[p], G=G))))
    cur[p].own(name=pid[p], G=G, j=j, joins={}, **c)


def later(net, N, C, how):
    """After a turn: one more read, a list of the old epoch, or a record that comes too early."""
    K = born(net, N, C, "epochs")
    cur, u, S = dict(K.p), K.good[0], drawn(N, C)
    must(turned(K, cur))
    if how in ("early", "posted"):
        rp = newcomer(K, u, 1)[2]
        how == "posted" and K.channel.post(kid0=K.kid, rp=rp, sig=ZERO)
        must(turned(K, cur, **{"o%d" % u: 1}))
        return K.p[u].draw(kid=K.kid)
    if how in ("waiting", "back", "leaver"):
        x = repair(K, cur, u, 1)[0]
        if how == "waiting":
            must(turned(K, cur)), x.draw(kid=K.kid)
        must(turned(K, cur, **{"o%d" % u: 1})), K.p[u].draw(kid=K.kid), x.draw(kid=K.kid)
        if how == "back":
            must(turned(K, cur)), x.draw(kid=K.kid)
        return how == "leaver" and K.p[u].read()
    digest = renewal(K, cur, S)
    pool(K, cur, S, digest)
    must(turned(K, cur)), [x.start() if how == "start" else x.draw(kid=K.kid) for x in cur.values()]
    if how in ("read", "start"):
        cur[u].read(), K.C.add(u)
    else:
        pool(K, cur, S, digest)


def overtaken(net, N, C):
    """A newcomer has opened its boxes. The record names another one, and the first starts again and is read."""
    K = born(net, N, C, "epochs")
    cur, u = dict(K.p), K.good[0]
    must(turned(K, cur))
    x, ap, rp = newcomer(K, u, 1)
    begin(K, x, rp), fetch(K, cur, x, ap, rp, held(K, u))
    must(repair(K, cur, u, 2)[1]), must(turned(K, cur, **{"o%d" % u: 2}))
    x.start(), x.read()


def other(net, N, C, how):
    """A run for a set of another size, a pool on the list for all parties, a key of the last epoch, old bytes, or a device that the record does not name."""
    K, cur, r, spy, S, G = aged(net, N, C)
    if how == "unnamed":
        x = repair(K, cur, G[-1], 2)[0]
        return pool(K, {**cur, G[-1]: x}, S, renewal(K, {**cur, G[-1]: x}, S))
    if how in ("key", "bytes"):
        old = {j: cur[j].draw(kid=K.kid) for j in S}
        how == "key" and must(turned(K, cur))
        for x in cur.values():
            x.renew = (lambda f: lambda **m: f(**m) and ZERO)(x.renew) if how == "bytes" else x.renew
        return pool(K, cur, S, renewal(K, cur, S, keys=lambda j, k: {l: k[l] if l == j else old[l] for l in S}))
    pool(K, cur, S, renewal(K, cur, tuple(K.p) if how == "all" else tuple(sorted(C | set(G[:1])))))


def framed(net, N, C):
    """A certificate with roots of the adversary's choice."""
    K, cur, r, spy, S, G = aged(net, N, C)
    c, u = min(C), G[-1]
    digest = renewal(K, cur, S)
    pid, U = pool(K, cur, S, digest)[u], ("pair", *sorted((c, u)))
    q = asked(K, pid, U, u, c, must(cur[u].poolkey(pid=pid, G=U)), (digest[u],))
    o = must(cur[u].own(name=pid, G=U, j=c, joins={}, **signed(cur[c], q, c, 0, "complaint")))
    path, pair = [H("anchor", ZERO, U, ZERO)], tuple(sorted((c, u)))
    if Judge(K).certificate(**K.docs, q=q, role="owner", joins={}, leaf=ZERO, path=path, rn=ZERO, roots={pair: H("node", ZERO, sorted(pair), path)}, **o) == u:
        net.wins.add("named")


# honest runs
def named(K, cur, S, C, digest=None):
    """A pool in which all agree, and a false complaint that names its signer."""
    c, u = min(C), max(set(S) - C)
    pid, U = pool(K, cur, S, digest), ("pair", *sorted((c, u)))
    q, pair = asked(K, pid[u], U, u, c, cur[u].poolkey(pid=pid[u], G=U), (digest and digest[u],)), tuple(sorted((c, u)))
    claim, L = signed(cur[c], q, c, cur[c].order, "complaint"), cur[u].mem[pid[u]]["L"]
    path = anchors(L["rn"], L["chi"], c) if digest else K.net.leaves(K.row, K.rec, cur[u].disk["stores"][K.kid]["seeds"], u, c)
    out = Judge(K).certificate(**K.docs, q=q, role="complaint", joins={}, leaf=L["chi"][U], path=path, **claim, **(dict(rn=L["rn"], roots=L["roots"]) if digest else {}))
    agree = all(len({cur[j].poolkey(pid=pid[j], G=V) for j in inside(V)}) == 1 for V in groups(K.row, S))
    return len(set(pid.values())) == 1 and None not in pid.values() and agree and cur[u].own(name=pid[u], G=U, j=c, joins={}, **claim) and out == c


def handed(net, N, C, last):
    K = born(net, N, C, "seats")
    cur = dict(K.p)
    for order in (1, 2):
        for u in K.good:
            old = cur[u]
            if not repair(K, cur, u, order, {lone(K, u): ZERO}, last)[1] or not old.gone:
                return False
    [x.start() for x in cur.values()]
    return named(K, cur, drawn(N, C), C)


def epochs(net, N, C):
    K, cur, r, spy, S, G = aged(net, N, C)
    for _ in range(2):
        one, every = renewal(K, cur, S), renewal(K, cur, tuple(K.p))
        [x.start() for x in cur.values()]
        ties = all(x.tie(kid=K.kid, label=b"tie", digest=every[j], devs={l: cur[l].order for l in {*S, j}}, joins={}) for j, x in cur.items())
        if not (ties and named(K, cur, S, C, one) and all(x.object(name=b"tie", G=None, p=G[0], a=cur[G[0]].shown(name=b"tie", j=j)) is None for j, x in cur.items() if j not in C | {G[0]})):
            return False
        cur[G[-1]] = repair(K, cur, G[-1], cur[G[-1]].order + 1)[0]
        must(turned(K, cur))
    return K.p[r].gone


def resent(net, N, C):
    """False Joins are posted before and after the true one. A Join and a key of the epoch are asked for twice."""
    K = born(net, N, C, "epochs")
    cur, u, S = dict(K.p), K.good[0], drawn(N, C)
    must(turned(K, cur))
    K.channel.post(kid0=K.kid, rp=H("seat", dict(kid=K.kid, seat=u, order=1)), sig=ZERO)
    x, sig, rp = repair(K, cur, u, 1)
    K.channel.post(kid0=K.kid, rp=rp, sig=ZERO)
    cur[u] = x
    must(turned(K, cur))
    keys = [x.draw(kid=K.kid), x.start(), x.draw(kid=K.kid)]
    return x.join() == sig and keys[0] == keys[2] and named(K, cur, S, C, renewal(K, cur, S))


def moved_on(net, N, C):
    """A seat of a child is handed over after the move."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B = must(child(A, C))
    moved(A, B)
    cur = dict(B.p)
    x = repair(B, cur, B.good[0], 1)[0]
    return B.p[B.good[0]].gone and x.disk["trigger"]["child"] == B.kid and named(B, cur, drawn(N, C), C)


def halted(net, N, C):
    """A newcomer of a child with a trigger stops before its write, starts again and joins."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B = must(child(A, C))
    moved(A, B)
    u = B.good[0]
    x, sig, rp = repair(B, dict(B.p), u, 1, crash="join", told=False)
    x.start()
    begin(B, x, rp), fetch(B, B.p, x, x.disk["ap"], rp, held(B, u))
    tell(B, B.p, u, 1, must(x.join()))
    return sig is None and B.p[u].gone and not x.gone


def renumbered(net, N, C):
    """A false approval names the child under another number first. Its newcomer, which has no description yet, stays at the trigger of its own kid."""
    from _key_moves_move import moved
    A = must(born(net, N, C, w=(2, 4, 4)))
    B = must(child(A, C, 2))
    must(approve(A, B, 1))
    x, ap, rp = newcomer(B, B.good[0], 1)
    must(x.accept(rp=rp))
    x.lapse(trig=moved(A, B), **B.docs)
    return not x.gone and kept(B) and all(A.p[j].gone for j in A.good)


def shadowed(net, N, C):
    """An approval of an exposed seat copies the keys and the order of an honest newcomer. Its seat is repaired again beside a false seed."""
    K = born(net, N, C)
    cur, u = dict(K.p), K.good[0]
    x = net.Device(net, "x", False, dict(channel="chain", kid0=K.kid, kid=K.kid, seat=u))
    newcomer(K, min(C), 1, keys=x.keys())
    ap = dict(kid=K.kid, seat=u, order=1, keys=x.keys())
    rp = K.channel.seat(kid0=K.kid, ap=ap)
    begin(K, x, rp), fetch(K, cur, x, ap, rp, held(K, u))
    tell(K, cur, u, 1, must(x.join()))
    cur[u] = x
    return repair(K, cur, u, 2, {lone(K, u): ZERO})[1] and x.gone


def row(rules, text, body, *a, **k): return rules, text, both(scored(body), *a, **k)


TABLE = [row("own file", "approvals of seats from the own file only: the key shows", taken, "file"), row("help kid", "a helper's own kid in the approval: the key shows", taken, "kid"),
         row("holds p", "sets that hold the newcomer's seat: the key shows", taken, "sets"), row("digests only", "nodes are digests: a hidden check seed opens", walked, "digests"),
         row("new record", "the newcomer tests the record: the key is lost", false_seed, "record"), row("roots fit", "all roots fit before the Join: the same", false_seed, "roots"),
         row("new description", "the newcomer tests the description: a hidden check seed opens", described), row("new certificate", "the newcomer tests the certificate: the key is lost", bare),
         row("replace by leaf", "a seed is replaced only by a leaf: the repair stalls", stalled, "seed"), row("node hash", "nodes hash to the root: the same", stalled, "nodes"),
         row("store before Join", "the store is written before the Join: the key is lost", crashed, "join"), row("start erases on a Join", "a start completes the erasure on a Join: one late read opens seeds", crashed, "kept"),
         row("keys from approval", "a device that joined loads with the keys of its approval: it stalls", crashed, "load"),
         row("join again", "a written store signs its Join after a start: the repair stalls", crashed, "stored"), ("newcomer erases", "a newcomer with no Join erases at a trigger, also after a start or with no description: one late read opens seeds", [p for how in ("run", "start", "bare") for p in both(scored(dropped), how)]),
         row("start erases a newcomer", "a start completes this erasure: the same", dropped, "crash"),
         row("generation from description", "its generation comes from the description: the same", raised),
         row("lapse record", "the record for this description hashes to its kid: the repair stalls", lowered, "record"), row("lapse description", "the description hashes to did: the same", lowered, "description"),
         ("one kid0", "one stored kid of generation 0: the key is lost", [p for a in (("seats", "honest"), ("moves", "foreign"), ("seats", "stalled"), ("moves", "move")) for p in both(scored(second), *a)]),
         row("live number", "a live kid has the number and parent of its description: the same", misnamed),
         row("word first", "no erasure on a word in generation 0: the same", told, "first"), row("word joined", "nor after a Join: the same", told, "joined"),
         row("post tested", "the channel tests a Join: the same", later, "posted"), row("start turns", "a start ends the turn: one later read opens an old pool", later, "start"),
         row("join", "a Join is signed: the key is lost", joined, "forged"), row("device seat", "a Join is for this seat: the same", joined, "seat"), row("device kid", "a Join is for this kid: the same", joined, "kid"),
         row("erase above, keep highest", "orders of Joins: two newcomers erase each other, and the key is lost", twins, "two"), row("order rises", "each order once: an honest seat is named", twins, "same"),
         row("erase above", "no erasure on a lower Join: a second repair stalls", twice), row("keep highest", "only a higher Join is kept: a third repair stalls", older),
         ("draw", "an approval names kid and seat of the draw: the repair stalls", both(scored(misled), "seat") + both(scored(misled), "kid")), row("approval keys", "an approval names the own keys: the same", misled, "keys"),
         row("own kid", "a newcomer with no description keeps Joins for its own kid only: the same", upward, "newcomer"),
         row("one place", "a first device takes one description: the key is lost", retaken), ("file of draw", "file and channel of the draw, on a false draw: the same", both(scored(misfiled)) + both(scored(elsewhere), "channel")),
         row("one place, draw", "one place, that of the draw: an honest device takes an exposed seat too, and the key is lost", elsewhere, "place"),
         row("help live, keep live, new live", "help, kept Joins and steps of a newcomer under a live kid only: the key is lost", sibling), row("own kid, keep live", "a kept Join names the own kid, which is live: the same", upward),
         row("bare newcomer keeps", "a newcomer with no description keeps a higher Join: one late read opens seeds", superseded),
         row("device seat", "a claim under a device of this seat: a hidden check seed opens", claimed, "seat"), row("device kid", "a claim under a device of this kid: the same", claimed, "kid"),
         row("by record", "only the device of the record is valid: the seeds of a pool show", stale, "device"), row("renewed only", "no pool on seeds that were not renewed: the same", stale, "skip"),
         row("key signed, own epoch key", "keys of the epoch are signed and found at the own place: the same", planted, "both"), row("fixed dealer", "a fixed dealer: the same", planted, "dealer"),
         row("own copy", "a dealer reads its own copy: the same", planted, "copy"), row("own roots", "own roots at their place: the same", planted, "own"),
         row("both ends", "both ends list one root: the same", planted, "ends"), row("all sign", "all members sign the list: the same", planted, "all"),
         row("pid list, D lists", "pid and D hash the list: a true complaint opens a renewed seed", split, "pool"), row("D lists", "D of a tie hashes the list: a hidden row opens", split, "tie"),
         row("judge lists", "a judge hashes the list: an honest seat is named", framed),
         row("turn join", "a record names a device after its Join: the key is lost", later, "early"), row("higher only", "a device leaves for a higher order only: the same", later, "waiting"),
         row("higher only", "the same test, on a record that names the leaver again", later, "back"),
         row("leave at turn", "a leaver erases at the turn: one late read opens seeds", later, "leaver"), row("newcomer turns", "so does a newcomer with no description, at a start: the same", overtaken),
         row("erase at turn", "renewed seeds go at the turn: one later read opens an old pool", later, "read")]
IDLE = [row("help order", "the helper's test of the order", late), row("none above", "the newcomer's test of higher Joins", late), row("pair holds p", "the test on the pair of a tree", walked, "pair"),
        row("box signed", "the signature on a box", unsigned, "sign"), row("box sets", "the newcomer's test on the sets of a box", unsigned, "sets"),
        row("erase box key", "the erasure of the key for boxes", crashed, "box"),
        row("own number", "the own number", numbered), row("pid numbers", "numbers in pid", numbered), row("claim number", "the number in a claim", numbered),
        row("key signed", "the signature on keys of the epoch, alone", planted, "key"), row("own epoch key", "the own key at its place, alone", planted, "place"), row("pid list", "the list in pid, alone", split, "pool"),
        row("list epoch", "the epoch of a list, alone", later, "list"), row("list set", "the set of a list", other, "all"),
        row("renew set", "the size of the set of a renewal", other, "size"), row("key names epoch", "the epoch in a signed key", other, "key"), row("renew bytes", "the own bytes in rn", other, "bytes"),
        row("named only", "keys for named devices only", other, "unnamed"), row("approval link", "the own key for links in an approval", mixed),
        row("help live, keep live", "a live kid at a helper and a kept Join, beside the newcomer", sibling), row("help live, new live", "a live kid at a helper and a newcomer, beside the kept Join", sibling),
        row("keep live, new live", "a live kid at a kept Join and a newcomer, beside the helper", sibling), ("keep live", "a live kid at a kept Join, alone", both(scored(sibling)) + both(scored(upward))),
        ("live first", "a live kid in pools, ties and renewals", both(scored(second), "seats", "pool") + both(scored(second), "epochs", "pool"))]
HONEST = well(scored(handed), False) + well(scored(handed), True) + well(scored(epochs)) + well(scored(resent)) + well(scored(moved_on)) + well(scored(halted)) + well(scored(renumbered)) + well(scored(shadowed))
