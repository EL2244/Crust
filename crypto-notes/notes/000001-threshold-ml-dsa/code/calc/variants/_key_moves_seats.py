"""Plays for key_moves_inputs.py on Tables B and C, and on the rows of Table A for devices and Joins."""
from _key_moves_seats_party import *


def scored(body):
    """Adds what pools and questions have given away. net.bad holds the seats that count in the epoch of the pools."""
    @functools.wraps(body)
    def run(net, N, C, *a):
        net.bad = C
        try:
            return body(net, N, C, *a)
        finally:
            known, by = net.close(), {K.kid: K for K in net.coms}
            if any(v in known for x, _, sg in net.pools if not x.corrupt for G, v in sg.items() if not set(inside(G)) & net.bad):
                net.wins.add("pool")
            if any(not {i, l} & by[k].C for k, i, l in getattr(net, "opened", ())):
                net.wins.add("row")
    return run


def held(K, p): return [G for G in sets(K.row) if p in G]
def lone(K, p): return tuple(sorted({p} | set(sorted(K.C)[:K.f])))      # the set in which p is the only honest holder
def drawn(N, C, x=None): return tuple(sorted(C | set([j for j in range(1, N + 1) if j not in C][:len(C) + 1]) if x is None else x))
def begin(K, x, rp, **change): return must(x.accept(rp=rp)) and must(x.begin(**{**K.docs, "cert": K.cert, "joins": {}, **change}))
def tell(K, cur, p, order, sig): return [x.keep(kid=K.kid, seat=p, order=order, sig=sig) for x in cur.values()]


def lie(x, K, rp, ap, ls, false):
    """The box of a corrupt helper, with a false seed for one set."""
    ct, ss = x.net.encaps(ap["keys"][1], x.fresh())
    box = xor(b"".join(false.get(G, K.seeds[G]) for G in ls), x.net.F(ss, "seat pad", rp, x.i, ls, ct, size=32 * len(ls)))
    return dict(j=x.i, ls=ls, ct=ct, box=box, sig=x.sign("id", "box", rp, x.i, ls, ct, H("box", box)))


def fetch(K, cur, x, ap, rp, want, false=None, last=False, leaver=True):
    """Each set is asked from all its holders. Corrupt ones lie on the sets in false, first or last."""
    order = sorted((j for j in cur if leaver or j != ap["seat"]), key=lambda j: cur[j].corrupt == last)
    for j in order:
        ls = [G for G in want if j in G]
        m = ls and (lie(cur[j], K, rp, ap, ls, false) if cur[j].corrupt and false else cur[j].help(kid=K.kid, rp=rp, ls=ls))
        m and x.unbox(**m)


def repair(K, cur, p, order, false=None, last=False, nodes=None, crash=None, told=True, **change):
    """Steps 1 to 4 on timely links. Gives the newcomer and its Join."""
    x, ap, rp = newcomer(K, p, order)
    x.crash = crash
    begin(K, x, must(rp), **{"joins": {j: (y.order, y.disk["joins"][K.kid][j][1]) for j, y in cur.items() if y.order}, **change})
    fetch(K, cur, x, ap, rp, held(K, p), false, last)
    for _ in range(3):
        pairs, want = x.off()
        for pair in pairs:
            for j in sorted(pair, key=lambda j: cur[j].corrupt):
                leaves = nodes(pair) if nodes and cur[j].corrupt else cur[j].nodes(kid=K.kid, rp=rp, pair=pair)
                leaves and x.walk(pair=pair, leaves=leaves)
        fetch(K, cur, x, ap, rp, x.off()[1], false, last)
    sig = x.join()
    if sig and told:
        K.channel.post(kid0=K.file["kid0"], rp=rp, sig=sig) if K.row[3] == "epochs" else tell(K, cur, p, order, sig)
        cur[p] = x if K.row[3] != "epochs" else cur[p]
    return x, sig, rp


def pool(K, cur, S, digest=None, joins=None, devs=None):
    """Step 1 of signing. digest may differ by seat. Gives pid for each seat that is ready."""
    devs = devs or {j: cur[j].order for j in S}
    strings = {j: cur[j].pool(kid=K.kid, S=S, devs=devs, joins=joins or {}, digest=digest.get(j) if isinstance(digest, dict) else digest) or ZERO for j in S}
    return {j: cur[j].ready(strings=strings) for j in S}


def quarrel(cur, name, G, p, j, a, joins=None):
    """j complains on the value a of p. Gives both claims."""
    c = must(cur[j].object(name=name, G=G, p=p, a=a))
    o = must(cur[p].own(name=name, G=G, j=j, joins=joins or {}, **c))
    cur[j].gate(name=name, G=G, p=p, joins=joins or {}, **o)
    return c, o


def signed(x, q, seat, number, role): return dict(number=number, sig=x.sign("claim", "claim", q["kid"], seat, number if "claim number" not in x.net.drop else None, role, question(q)))
def asked(K, name, G, p, j, a, lists=(None,)): return dict(kid=K.kid, name=name, G=G, p=p, j=j, a=a, lists=lists if "D lists" not in K.net.drop else None)


# Table B: helpers and the newcomer
def taken(net, N, C, how):
    """A device of the adversary draws seeds that no exposed seat holds."""
    K = born(net, N, C, w=(2, 4, 4))
    B = {u: Z for e, U in ((1, K.good[:K.f]), (2, K.good[K.f:K.f + 1])) for Z in [must(child(K, U, e))] if approve(K, Z) for u in U}
    for u in B:
        x, ap, rp = newcomer(K, u, 1, True, kid0=b"another key") if how == "file" else newcomer(B[u], u, 1, True) if how == "kid" else newcomer(K, min(C), u, True)
        for j in K.good:
            K.p[j].help(kid=K.kid, rp=rp, ls=[G for G in held(K, j) if how == "sets" or u in G])


def walked(net, N, C, how):
    K = born(net, N, C)
    u, v = K.good[:2]
    x, ap, rp = newcomer(K, u if how == "digests" else min(C), 1, how != "digests")
    K.p[v].nodes(kid=K.kid, rp=rp, pair=(u, v))


def late(net, N, C):
    """A helper serves an approval below a Join that it holds."""
    K = born(net, N, C)
    cur, u = dict(K.p), K.good[0]
    y, ap, rp = newcomer(K, u, 1)
    repair(K, cur, u, 2)
    begin(K, y, rp), fetch(K, cur, y, ap, rp, held(K, u))
    tell(K, cur, u, 1, must(y.join()))


def false_seed(net, N, C, how):
    """A cheater boxes a false seed for the set in which the leaver is the only honest holder, and the leaver is not asked."""
    K = born(net, N, C)
    u = K.good[0]
    false = {lone(K, u): ZERO}
    rec = dict(K.rec, roots={**K.rec["roots"], **net.roots(K.row, K.rec, {G: false.get(G, v) for G, v in K.seeds.items() if u in G}, u)}) if how == "record" else K.rec
    x, ap, rp = newcomer(K, u, 1)
    begin(K, x, rp, rec=rec), fetch(K, K.p, x, ap, rp, held(K, u), false, leaver=False)
    tell(K, K.p, u, 1, must(x.join()))


def stalled(net, N, C, how):
    """On timely links a cheater answers last, with a false seed or false leaves."""
    K = born(net, N, C)
    u = K.good[0]
    false = {lone(K, u): ZERO}
    leaves = lambda pair: net.leaves(K.row, K.rec, {G: false.get(G, v) for G, v in K.seeds.items() if u in G}, u, sum(pair) - u)
    if not repair(K, dict(K.p), u, 1, false, how == "seed", leaves if how == "nodes" else None)[1]:
        net.wins.add("stall")


def unsigned(net, N, C, how):
    """The coordinator boxes seeds of its own in the name of an honest helper, or a cheater boxes seeds of sets that do not hold it."""
    K = born(net, N, C)
    u, v, c = *K.good[:2], K.p[min(C)]
    x, ap, rp = newcomer(K, u, 1)
    begin(K, x, rp)
    ls = held(K, u) if how == "sets" else [G for G in held(K, u) if v in G]
    m = lie(c, K, rp, ap, ls, dict.fromkeys(ls, ZERO))
    if how != "sets":
        ct, ss = net.encaps(ap["keys"][1], c.fresh())
        m = dict(j=v, ls=ls, ct=ct, box=net.F(ss, "seat pad", rp, v, ls, ct, size=32 * len(ls)), sig=ZERO)
    x.unbox(**m), fetch(K, K.p, x, ap, rp, held(K, u))
    tell(K, K.p, u, 1, must(x.join()))


def bare(net, N, C):
    """Each honest seat is handed over with a false certificate."""
    K = born(net, N, C)
    cur = dict(K.p)
    for u in list(K.good):
        x, ap, rp = newcomer(K, u, 1)
        begin(K, x, rp, cert=dict.fromkeys(K.p, ZERO))
        x.unbox(**must(cur[u].help(kid=K.kid, rp=rp, ls=held(K, u))))
        tell(K, cur, u, 1, must(x.join()))
        cur[u] = x


def described(net, N, C):
    """The newcomer gets a description with keys of the adversary for all seats, and then a complaint in the name of an honest seat."""
    K = born(net, N, C)
    (u, v), S = K.good[:2], drawn(N, C)
    z = {j: net.Device(net, ("z", j), True) for j in K.p}
    desc = dict(K.d, keys={j: y.keys(False) for j, y in z.items()})
    x, ap, rp = newcomer(K, u, 1)
    begin(K, x, rp, desc=desc, cert={j: y.sign("id", "certify", K.kid, j) for j, y in z.items()})
    for j in K.p:
        ls = [G for G in held(K, u) if j in G]
        m = must(K.p[j].help(kid=K.kid, rp=rp, ls=ls))
        x.unbox(**dict(m, sig=z[j].sign("id", "box", rp, j, ls, m["ct"], H("box", m["box"]))))
    cur = dict(K.p)
    tell(K, cur, u, 1, must(x.join()))
    cur[u] = x
    pid, G = pool(K, cur, S)[u], tuple(j for j in S if j not in C)
    x.own(name=pid, G=G, j=v, joins={}, **signed(z[v], asked(K, pid, G, u, v, must(x.poolkey(pid=pid, G=G))), v, 0, "complaint"))


def elsewhere(net, N, C, how):
    """A device that holds a seat already, or an honest newcomer whose draw names a channel of the cheaters, which shows their trigger."""
    from _key_moves_move import moved
    from _key_moves_plays import fake
    K = born(net, N, C)
    u, v = K.good[:2]
    if how == "place":      # the approval of an exposed seat names the keys of an honest device, and a higher Join follows
        u = min(C)
        x, (_, ap, rp), (z, az, rz) = K.p[v], newcomer(K, u, 1, keys=K.p[v].keys()), newcomer(K, u, 2, True)
        begin(K, x, rp), fetch(K, K.p, x, ap, rp, held(K, u)), must(x.join())
        return tell(K, K.p, u, 2, forged_join(z, az)[rz])
    Y = fake(K)
    trig = moved(Y, must(child(Y, seats(K.row))))
    x, ap, rp = newcomer(K, u, 1)
    must(Y.channel.seat(kid0=Y.kid, ap=ap))
    net.channels["other"].files[K.kid] = Y.file
    x.disk["target"].update(channel="other")
    begin(K, x, rp), fetch(K, K.p, x, ap, rp, held(K, u))
    tell(K, K.p, u, 1, must(x.join()))
    x.see(kid=K.kid, trig=trig)


def misfiled(net, N, C):
    """After two moves the draw of a newcomer names a file under the kid of the parent. Approvals there make its kid live and then close its move."""
    from _key_moves_move import moved
    A = must(born(net, N, C, w=(2, 4, 4)))
    B = must(child(A, C))
    moved(A, B)
    E = must(child(B, C, 2))
    moved(B, E)
    u = E.good[0]
    x, ap, rp = newcomer(E, u, 1, link=False)
    x.disk["target"].update(kid0=B.kid)
    must(E.channel.seat(kid0=B.kid, ap=ap)), must(E.channel.move(kid0=B.kid, number=2, parent=B.kid, child=E.kid))
    begin(E, x, rp), fetch(E, E.p, x, ap, rp, held(E, u))
    tell(E, E.p, u, 1, must(x.join()))
    must(E.channel.move(kid0=B.kid, number=3, parent=B.kid, child=ZERO))
    x.closed(kid=E.kid)


def misled(net, N, C, how):
    """A newcomer is first shown another approval: of an exposed seat of this kid or of a child, with a copy of its keys, or of another device for its own seat."""
    K = born(net, N, C)
    u = K.good[0]
    first = newcomer(K, u, 1, link=False)[2]
    x, ap, rp = newcomer(K, u, 2)
    x.accept(rp=first if how == "keys" else newcomer(*((K, min(C)) if how == "seat" else (must(child(K, {u})), u)), 1, keys=x.keys())[2])
    if x.accept(rp=rp):
        begin(K, x, rp), fetch(K, K.p, x, ap, rp, held(K, u))
    x.join() or net.wins.add("stall")


def retaken(net, N, C):
    """The parent has erased. First devices of the child are handed a second description, under a parent of the cheaters, whose file then closes this move."""
    from _key_moves_move import Run, post, seen
    from _key_moves_plays import fake, pair
    A, B = pair(net, N, C)
    t = Run(A, B).ahead().passes().trigger()
    must(post(A, t)), seen(t, A)
    Y = fake(A)
    d = Com(net, A.row, C, Y, 1, devs=B.p).d
    [B.p[j].take(desc=d) for j in B.good]
    must(Y.channel.move(kid0=Y.kid, number=2, parent=Y.kid, child=ZERO))
    [B.p[j].closed(kid=B.kid) for j in B.good]


# Table B: Joins, erasure and starts
def crashed(net, N, C, how):
    K = born(net, N, C)
    cur, u = dict(K.p), K.good[0]
    if how == "kept":
        K.p[u].crash = "kept"
    x, sig, rp = repair(K, cur, u, 1, crash=how if how in ("join", "stored") else None)
    x.start(), K.p[u].start()
    if how == "stored" and not x.join():
        net.wins.add("stall")
    if how == "kept":
        K.p[u].read()
    if how == "load" and not all(pool(K, cur, drawn(N, C)).values()):
        net.wins.add("stall")
    if how == "box":
        y, ap, rp = newcomer(K, u, 2, keys=x.keys())
        K.C.discard(u), [K.p[j].help(kid=K.kid, rp=rp, ls=[G for G in held(K, u) if j in G]) for j in K.good]


def joined(net, N, C, how):
    """A Join that is false, or true for another seat or kid, reaches an honest device."""
    K = born(net, N, C)
    u = K.good[0]
    if how == "forged":
        newcomer(K, u, 1)
        return tell(K, K.p, u, 1, ZERO)
    B = K if how == "seat" else must(child(K, {u}))
    how == "seat" or approve(K, B)
    x, ap, rp = newcomer(B, min(C) if how == "seat" else u, 1, True)
    tell(K, K.p, u, 1, forged_join(x, ap)[rp])


def twins(net, N, C, how):
    """Two honest newcomers for one seat both join."""
    K = born(net, N, C)
    u, c, S = K.good[0], min(C), drawn(N, C)
    (x, sx, _), (y, sy, ry) = (repair(K, dict(K.p), u, o, told=False) for o in ((1, 1) if how == "same" else (1, 2)))
    if how == "same":
        cur = {**K.p, u: y}
        tell(K, K.p, u, 1, sx)
        joins = {H("seat", K.file["seats"][0]): sx, ry: sy}
        pid, G = pool(K, cur, S, joins=joins)[u], lone(K, u)
        q = asked(K, pid, G, u, c, must(y.poolkey(pid=pid, G=G)))
        o = must(y.own(name=pid, G=G, j=c, joins={}, **signed(K.p[c], q, c, 0, "complaint")))
        if Judge(K).referee(**K.docs, q=q, role="owner", joins=joins, **o) == u:
            net.wins.add("named")
    else:
        tell(K, {**K.p, 0: x}, u, 2, must(sy)), tell(K, {**K.p, 0: y}, u, 1, must(sx))


def twice(net, N, C):
    """A second repair of one seat, whose newcomer is shown the first Join."""
    K = born(net, N, C)
    cur = dict(K.p)
    repair(K, cur, K.good[0], 1)
    try:
        must(repair(K, cur, K.good[0], 2)[1])
    except (Stop, Refused):
        net.wins.add("stall")


def older(net, N, C):
    """A third newcomer is shown the first Join after the second, and a cheater boxes a false seed that only the leaver can mend."""
    K = born(net, N, C)
    cur, u = dict(K.p), K.good[0]
    one, two = (repair(K, cur, u, o)[1] for o in (1, 2))
    x, ap, rp = newcomer(K, u, 3)
    begin(K, x, rp, joins={u: (2, two)}), x.keep(kid=K.kid, seat=u, order=1, sig=one)
    false = {lone(K, u): ZERO}
    fetch(K, cur, x, ap, rp, held(K, u), false)
    for _ in range(3):
        [x.walk(pair=pair, leaves=cur[j].nodes(kid=K.kid, rp=rp, pair=pair)) for pair in x.off()[0] for j in pair]
        fetch(K, cur, x, ap, rp, x.off()[1], false)
    x.join() or net.wins.add("stall")


def sibling(net, N, C):
    """Two Births on one description. After the move to one, the honest seats of the other are handed over."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B, Z = must(child(A, C, deliver=False)), None
    Z = must(child(A, C, devs=B.p, deliver=False))
    [x.certify(kid=K.kid, cert=K.cert) for K in (B, Z) for x in B.p.values()]
    moved(A, B)
    repair(Z, dict(B.p), B.good[0], 1)


def dropped(net, N, C, how):
    """A newcomer never joins. It has opened its boxes, started again, or never got a description. The committee moves and erases, and the newcomer is read."""
    from _key_moves_move import moved
    A = born(net, N, C)
    u = A.good[0]
    x, ap, rp = newcomer(A, u, 1)
    if how == "bare":
        must(x.accept(rp=rp)), [A.p[j].help(kid=A.kid, rp=rp, ls=[G for G in held(A, u) if j in G]) for j in A.good]
    else:
        begin(A, x, rp), fetch(A, A.p, x, ap, rp, held(A, u))
    how == "start" and x.start()
    x.crash = "trigger stored" if how == "crash" else None
    x.lapse(trig=moved(A, must(child(A, C))), **A.docs)
    x.start(), x.read()


def raised(net, N, C):
    """A newcomer of a child has opened its boxes. The child moves on, a false approval names it again under a higher number, and the newcomer is read."""
    from _key_moves_move import moved
    A = must(born(net, N, C, w=(2, 4, 4)))
    B = must(child(A, C))
    moved(A, B)
    u = B.good[0]
    x, ap, rp = newcomer(B, u, 1)
    begin(B, x, rp), fetch(B, B.p, x, ap, rp, held(B, u))
    E = must(child(B, C, 2))
    trig = moved(B, E)
    must(A.channel.move(kid0=A.kid, number=3, parent=E.kid, child=B.kid))
    x.lapse(trig=trig, **B.docs)
    x.read()


def lowered(net, N, C, how):
    """A newcomer of a child is shown the trigger of its own kid beside the description of the parent."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B = must(child(A, C))
    trig = moved(A, B)
    x, ap, rp = newcomer(B, B.good[0], 1)
    must(x.accept(rp=rp))
    x.lapse(trig=trig, rec=(A if how == "record" else B).rec, desc=A.d)
    if x.gone:
        net.wins.add("stall")


def superseded(net, N, C):
    """A newcomer has opened its boxes and started again, so it holds no description. Another one joins, and the first is read."""
    A = born(net, N, C, "seats")
    u = A.good[0]
    x, ap, rp = newcomer(A, u, 1)
    begin(A, x, rp), fetch(A, A.p, x, ap, rp, held(A, u)), x.start()
    x.keep(kid=A.kid, seat=u, order=2, sig=must(repair(A, dict(A.p), u, 2)[1]))
    x.read()


def upward(net, N, C, how="device"):
    """After the move a Join for an exposed seat of the parent reaches the honest device of the child with this number, or its newcomer, which has no description yet."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B, u = must(child(A, set(A.good[:A.f]))), min(C)
    moved(A, B)
    y = B.p[u]
    if how == "newcomer":
        y, _, ry = newcomer(B, u, 1)
        must(y.accept(rp=ry))
    x, ap, rp = newcomer(A, u, 5, True)
    y.keep(kid=A.kid, seat=u, order=5, sig=forged_join(x, ap)[rp])
    if how == "newcomer" and y.gone:
        net.wins.add("stall")


def second(net, N, C, form, how):
    """A second run of key generation on the description of generation 0. Its kid gets an honest newcomer, Joins of the adversary in its own file, or a move."""
    from _key_moves_move import moved
    A = must(born(net, N, C, form))
    Z = must(Com(net, A.row, C, devs=A.p).run(deliver=how != "stalled"))
    [x.name_key(kid0=Z.kid) for x in A.p.values()]
    if how == "honest":
        return repair(Z, dict(A.p), Z.good[0], 1)
    if how == "move":
        return moved(Z, must(child(Z, C)))
    if how == "pool":
        from _key_moves_seats_epochs import renewal
        return pool(Z, A.p, drawn(N, C), renewal(Z, A.p, drawn(N, C)) if form == "epochs" else None)
    for u in list(A.good):
        x, ap, rp = newcomer(Z, u, 1, True, kid0=Z.kid)
        tell(Z, A.p, u, 1, forged_join(x, ap)[rp])


def misnamed(net, N, C):
    """After the move an approval with another number and parent names a sibling of the child, and a seat of the sibling is handed over."""
    from _key_moves_move import moved
    A = born(net, N, C)
    B = must(child(A, C, deliver=False))
    Z = must(child(A, C, devs=B.p, deliver=False))
    [x.certify(kid=K.kid, cert=K.cert) for K in (B, Z) for x in B.p.values()]
    moved(A, B)
    must(approve(B, Z, 2))
    repair(Z, dict(B.p), B.good[0], 1)


def told(net, N, C, how):
    """An operator erases first devices of generation 0, or devices that have joined."""
    K = born(net, N, C, "seats")
    cur = dict(K.p)
    if how == "joined":
        [repair(K, cur, u, 1) for u in list(K.good)]
    [cur[u].abandon() for u in K.good]


def mixed(net, N, C):
    """The approval of an exposed seat lists the keys of an honest device beside a key for links of the adversary."""
    K = born(net, N, C)
    x = net.Device(net, "x", False, dict(channel="chain", kid0=K.kid, kid=K.kid, seat=min(C)))
    _, ap, rp = newcomer(K, min(C), 1, keys=x.keys()[:3] + (net.Device(net, "z", True).pub[3],))
    begin(K, x, rp), fetch(K, K.p, x, ap, rp, held(K, min(C)))
    tell(K, K.p, min(C), 1, must(x.join()))


# Table B: signing
def claimed(net, N, C, how):
    """A complaint in the name of an honest seat, under a device of the adversary that is valid elsewhere."""
    K = born(net, N, C)
    (u, v), S = K.good[:2], drawn(N, C)
    B = K if how == "seat" else must(child(K, {v}))
    how == "seat" or approve(K, B)
    x, ap, rp = newcomer(B, min(C) if how == "seat" else v, 1, True)
    pid, G = pool(K, K.p, S)[u], tuple(j for j in S if j not in C)
    K.p[u].own(name=pid, G=G, j=v, joins=forged_join(x, ap), **signed(x, asked(K, pid, G, u, v, must(K.p[u].poolkey(pid=pid, G=G))), v, 1, "complaint"))


def numbered(net, N, C):
    """A leaver that has missed the Join and its successor are asked under each other's number, and the successor under its own too. One whose pool is ready gets a complaint on a false value, with 0 and with 1 as the number of its signer."""
    K = born(net, N, C)
    (u, v), S = K.good[:2], drawn(N, C)
    x, sig, rp = repair(K, dict(K.p), u, 1, told=False)
    G, joins = tuple(j for j in S if j not in C), {rp: sig}
    for a, number in ((K.p[u], 1), (x, 0), (x, 1)):
        cur = {**K.p, u: a}
        pid = pool(K, cur, S, joins=joins, devs={j: number if j == u else 0 for j in S})
        c = pid[u] and pid[v] and K.p[v].object(name=pid[v], G=G, p=u, a=ZERO)
        for n in (0, 1) if c else ():
            a.own(name=pid[u], G=G, j=v, joins=joins, **dict(c, number=n))


from _key_moves_seats_epochs import *  # noqa: E402
