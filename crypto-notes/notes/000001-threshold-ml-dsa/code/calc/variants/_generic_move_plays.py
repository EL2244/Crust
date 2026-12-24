"""Plays of generic_inputs_toy.py on resharing, the log, erasure and outsiders. Each gives True if the move worked."""
from _generic_plays import *

THREE = (1, 2, 3)


def start(net, T=2, at=THREE, C={1}, new={1}, T2=2, form="plain", to=THREE):
    K, p = born(net, T, at, C, form), hosts(net, to, new)
    return (K, p, *plan(K, p, T2))


def forgot(net, how):
    """New parties are told to announce again, or restart after they have announced."""
    K, p, d, anns = start(net)
    [h.restart() if how == "restart" else h.draw(word=d, old=K.back) for h in p.values()]
    B = run(K, p, d, anns, (1, 2))
    post(B)
    return lost(K, B)


def orphans(net, how):
    """Newcomers announce with no anchor, on the data of another key, or on another build. The old parties leave, and nobody is left to tell the name. With rebuilt the newcomers then change to the named build."""
    K, p = born(net, 2, THREE, {1}, how="made"), hosts(net, THREE, {1})
    if how in ("build", "rebuilt"):
        p[2].build = p[3].build = "other"
    d, anns = plan(K, p, 2, learn=how in ("build", "rebuilt"))
    if how in ("other", "spliced"):
        Z = born(net, 2, THREE, set(THREE), guarded=False)
        [learns(Z, h) for h in p.values()]
        anns = [h.draw(word=d, old=Z.back + K.back * (how == "spliced")) for h in p.values()]
    B = run(K, p, d, anns, (1, 2))
    if B:
        post(B), see(K, K.p)
    if how == "rebuilt":
        p[2].build = p[3].build = "std"
    return bool(B) and lost(K, B)


def strangers(net, how):
    """The function deals to cheaters."""
    K, p, d, anns = start(net)
    z, td = hosts(net, THREE, set(THREE)), net.rng.bytes(32)
    net.tell(td)
    e, more, words = plan(K, z, 2), {}, None
    if how == "description":
        B = run(K, z, *e, (1, 2), {2: d}, swap=e[0])
    elif how == "common":      # the honest party runs on what it approved, and the cheater on its own list
        ins = [joins(K, i, w, a, (1, 2)) for i, (w, a) in ((1, e), (2, (d, anns)))]
        B = function(net, ins)
    elif how == "announced":
        z[2].id, z[2].seat = p[2].id, 2
        B = run(K, p, d, [anns[0], z[2].draw(word=d), anns[2]], (1, 2))
        p[1].read(), z[2].read()
    elif how == "zero":
        d0 = d | dict(list=((0, p[1].id),) + d["list"][1:])
        B = run(K, p, d0, [h.draw(word=d0, old=K.back) for h in p.values()], (1, 2))
        p[1].read()
    elif how == "string":
        B = run(K, p, d, anns, (1, 2), crs=net.string(td))
    else:      # a load swaps the string of the next resharing
        reboot(K, K.p[2], K.data | dict(next=net.string(td)))
        joins(K, 2, d, anns, (1, 2))
    [h.read() for h in z.values()]
    return falls(net)


def own_keys(net):
    """Nobody is corrupt. The network keeps each word and puts an epoch key of its own into each announcement."""
    K, p, d, anns = start(net, C=(), new=())
    keys = [net.pair("kem") for _ in anns]
    net.tell(*[dk for dk, _ in keys])
    run(K, p, d, [a | dict(ek=ek) for a, (_, ek) in zip(anns, keys)], (1, 2))
    return falls(net)


def one_seed(net, how):
    """One cheater at a threshold of 3 reads what it was dealt."""
    if how == "commitment":
        born(net, 3, AT, {1})
    else:
        K, p, d, anns = start(net, T2=3)
        run(K, p, d, anns, (1, 2)), p[1].read()
    return falls(net)


def unfit(net, how):
    """A new committee that cannot sign: T' above its size, or an index above N."""
    K, p = born(net, 2, THREE, {1}), hosts(net, THREE if how == "T" else (1, 8, 9), set())
    d, anns = plan(K, p, 4 if how == "T" else 3)
    B = run(K, p, d, anns, (1, 2), **(dict(N=9) if how == "N" else {}))
    if not B:
        return False
    post(B), accept(B), see(K, p, K.p)
    return lost(K, B) or not B.signs(sorted(p), M1)


def seats(net, how, C=set(THREE)):
    """T = 3 with one cheater. Two honest parties approve different runs, so no run has T approvals. C: the corrupt lines of each new list."""
    K, out = born(net, 3, AT, {4}), []
    for num, h in ((1, 1), (2, 2)):
        z = hosts(net, THREE, C)
        d, anns = plan(K, z, 2, num)
        if how in ("short", "repeat"):
            out += [B for B in [run(K, z, d, anns, dict(short=(h, 4), repeat=(h, 4, 4))[how])] if B]
        else:
            function(net, [x for i in (4, h) if (x := joins(K, i, d, anns, (h, 4, 6) if how == "outside" else (3 - h, 3, 4)))])
        [z[i].read() for i in C]
    if len(C) < 2:
        [post(B) for B in out]
        return falls(net, True) or lost(K, *out)
    return falls(net, True if how in ("outside", "absent") else None)


def spent(net):
    """Nobody is corrupt. Each old party is first told the indices of the other two, and then each true pair. Gives True if no run gives an output."""
    K, p, d, anns = start(net, C=(), new=())
    [joins(K, i, d, anns, [j for j in THREE if j != i]) for i in THREE]
    return not any(run(K, p, d, anns, S) for S in ((1, 2), (1, 3), (2, 3)))


def false_share(net, how):
    K, p, d, anns = start(net, form="zero" if how == "zero" else "plain")
    rec, more = K.p[1].store["rec"][K.name], {}
    if how == "zero":      # its share of zero, with the opening
        rec["dealt"] = {x: dict(k=v["u"]) for x, v in rec["dealt"].items()}
    else:
        rec["dealt"]["keys"]["k"] = rec["dealt"]["keys"]["k"] + 1
    if how == "data":
        com = net.commit(K.data["fixed"]["crs"], rec["dealt"]["keys"]["k"], rec["dealt"]["opens"]["k"])
        more = dict(data=K.data | dict(com=K.data["com"] | {("k", 1): com}))
    B = run(K, p, d, anns, (1, 2), **more)
    if B:
        post(B)
    return bool(B) and lost(K, B)


def replayed(net, how, view=None):
    """A run is closed, or with open it is left as it is. Party 2 was read in it. Party 3 is read after the close, which it meets at a reading or at a start. view: the part of the log that the start shows."""
    K = born(net, 2, (1, 2), {1})
    p = hosts(net, THREE, {2})
    run(K, p, *plan(K, p, 2), (1, 2)), p[2].read(), how == "open" or shut(K, 1, (1, 2))
    see(K, p) if how in ("kept", "open") else (p[3].restart(), p[3].start(first=K.first, log=net.log[:view]))
    p[3].read()
    return falls(net)


def rerun(net, restart, wide=None):
    """Both old parties are led into more runs under one number, on the same description and toward another list, each list with one cheater.
    The first output counts, and a party of the other list is read after it has given up."""
    K, p, q, more = born(net, 2, (1, 2), {1}), hosts(net, THREE, {2}), hosts(net, THREE, {1}), []
    (d, anns), other = plan(K, p, 2), plan(K, q, 2)
    B = run(K, p, d, anns, (1, 2))
    for x in ((p, d, anns), (q, *other)):
        restart and reboot(K, K.p[2])
        more += [C for C in [run(K, *x, (1, 2))] if C]
    [accept(C, (2, 3)) for C in more], accept(B, (1, 2)), q[1].read()
    [post(C) for C in (B, *more)], see(K, p, q, K.p), q[2].read()
    return falls(net, wide) or bool(wide) and lost(K, B)


def behind(net, how, view):
    """New parties have erased their keys, at a close or at a successor, and fall later. The old party 3 approves their description and has not read the log."""
    K, p, d, anns = start(net)
    more = dict(log=[]) if view == "empty" else {}
    if view in ("guessed", "early"):      # an entry comes before the close: a guess of the nonce, or the nonce for the first announcements
        net.log.append(dict(kind="nonce", old=None, num=H(K.p[3].id)) if view == "guessed" else K.p[3].mark(anns=anns))
        more = dict(log=net.log[:], marked=view == "early")
    if view == "other":      # it also holds an anchor for another key
        Z = born(net, 2, (1, 2), set(), num=2, guarded=False)
        learns(Z, K.p[3])
        more = dict(first=Z.first)
    if how == "close":
        shut(K, 1, (1, 2)), see(K, p)
    else:
        B = run(K, p, d, anns, (1, 2))
        post(B), accept(B), see(K, p), move(B, hosts(net, THREE, {1}), 2)
    for h in p.values():
        h.read()
        h.corrupt = True
    run(K, p, d, [h.draw(word=d, old=K.back) for h in p.values()], (1, 3), **more)
    return falls(net)


def numbered(net):
    """Run 1 out of the set-up counts, and run 1 out of its output is closed."""
    K = born(net, 2, THREE, {1})
    B = move(K, hosts(net, THREE, {1}), 2)
    shut(B, 1, (1, 2)), see(K, B.p)
    return lost(K, B)


def elsewhere(net, copy):
    """A judge also holds an anchor for another key, whose parties fall. They sign an output that lists an honest identity of this key, and may copy its fixed data."""
    K, Z = born(net, 2, THREE, {1}), born(net, 2, (1, 2), {1, 2}, num=2, guarded=False)
    J, sks = watcher(K), {i: h.drawn(H(Z.d))["sk"] for i, h in Z.p.items()}
    learns(Z, J)
    data = Z.data | dict(fixed=(K if copy else Z).first["fixed"], prev=Z.name, num=1, list=((2, K.p[2].id, flow(32, "sig", sks[1]), ZERO),), T=1)
    a = dict(l=dict(name=H(data), M=M1), i=2, p=[0] * net.L, pi=ZERO)
    a["sig"] = net.sign(sks[1], *signed_answer(J, a["l"], 2, a["p"], ZERO))
    return named(K, J.judge(a=a, links=Z.links + [dict(data=data, sigs=[(i, net.sign(k, ctx(net, "outputs"), "output", H(data), i)) for i, k in sks.items()])]))


def signed_over(Z, sks, fixed, p, d, lines, prev=None):
    """Cheaters who hold the key of Z wholly sign an output out of it, with these fixed data."""
    net = Z.net
    data = share_out(net, fixed, net.cts[Z.first["fixed"]["ct"]]["k"], 2, lines, ZERO, prev or Z.name, 1)[0]
    return Key(net, p, d, Z.links + [dict(data=data, sigs=[(i, net.sign(k, ctx(net, "outputs"), "output", H(data), i)) for i, k in sks.items()])])


def copied(net, early=False):
    """The parties of a key also join a key of the cheaters, whose outputs copy the fixed data of the first, with early also before they announce. A user asks two honest parties."""
    K, Z = born(net, 2, THREE, {1}), born(net, 2, (1, 2), {1, 2}, num=2, guarded=False)
    sks = {i: h.drawn(H(Z.d))["sk"] for i, h in Z.p.items()}
    [learns(Z, h) for h in K.p.values()]
    if early:
        Z = signed_over(Z, sks, K.first["fixed"], Z.p, Z.d, Z.data["list"])
        post(Z)
    d, anns = plan(Z, K.p, 2)
    if None not in anns:
        Y = signed_over(Z, sks, K.first["fixed"], K.p, d, tuple((i, h, a["vk"], a["ek"]) for (i, h), a in zip(d["list"], anns)))
        accept(Y), post(Y), see(Y, K.p)
    return learns(K, Outsider(net, "user"), (2, 3)) is None


def second_key(net, moved):
    """No dealer. An honest party of the first list loses its store, and its caller is given the description of the set-up again. All other lines of this list are corrupt by then."""
    K = born(net, 2, THREE if moved else (1, 3), {1}, how="made")
    true, q = learns(K, Outsider(net, "user")), hosts(net, (1, 2), {1}) | {3: K.p[3]}
    if moved:      # party 2 leaves, erases and falls
        move(K, q, 2)
        K.p[2].corrupt = True
        K.p[2].read()
    q[3] = lose(K.p[3])
    Z = born(net, 2, None, None, p=K.p | {3: q[3]}, how="made", d=K.d, guarded=False)
    if Z and moved:      # the second key goes to the list that serves, with keys of the cheaters at the honest line 2
        d = dict(kind="move", old=Z.name, num=1, T=2, list=listed(q))
        a, b = q[1].draw(word=d, old=Z.back), q[3].draw(word=d, old=Z.back)
        Z = signed_over(Z, {i: Z.p[i].drawn(H(K.d))["sk"] for i in (1, 2)}, Z.first["fixed"], q, d, tuple((i, h.id, x["vk"], x["ek"]) for (i, h), x in zip(q.items(), (a, a, b))))
        accept(Z, (1, 3)), post(Z), see(Z, {3: q[3]})
    return bool(Z) and learns(Z, Outsider(net, "user"), (1, 3)) not in (None, true)


def twice_moved(net, stays):
    """Two resharings. Party 3 accepts the first output and reads the log only once the second counts. It stays on the list and is asked to sign and for a name, or it has left and is read."""
    K, p, d, anns = start(net)
    B = run(K, p, d, anns, (1, 2))
    post(B), accept(B), see(K, {i: p[i] for i in (1, 2)}, K.p)
    q = p if stays else hosts(net, THREE, {1})
    C = run(B, q, *plan(B, q, 2), (1, 2))
    post(C), accept(C), see(K, q, p)
    if stays:
        return not C.signs((2, 3), M1) or learns(C, Outsider(net, "user"), (2, 3)) is None
    B.ask([3], M1), p[3].read()
    return falls(net, True) or lost(K, B, C)


def shadowed(net):
    """Nobody is corrupt. The parties of a key also serve a later key, and a user asks two of them for the first."""
    K = born(net, 2, THREE, ())
    born(net, 2, None, None, p=K.p, num=2)
    return learns(K, Outsider(net, "user"), (2, 3)) is None


def accepted_twice(net):
    """Parties that serve an output are shown it again, and then asked to sign."""
    B = move(born(net, 2, THREE, {1}), hosts(net, THREE, {1}), 2)
    accept(B, (2, 3))
    return not B.signs((2, 3), M1)


def older(net, how):
    """A refresh. A party is shown its output under the description of the set-up, or parties that have left are asked for a name before they accept."""
    K = born(net, 2, THREE, {1})
    d, anns = plan(K, K.p, 2)
    B = run(K, K.p, d, anns, (1, 2))
    if how == "accept":
        [K.p[i].accept(run=H(K.d), links=B.links) for i in K.good]
    post(B), see(K, K.p)
    learns(K, Outsider(net, "user"))      # it can take the true key and anchor only
    return falls(net, True) or lost(K, B)


def borrowed(net, how):
    """An announcement of the honest party 2 for one description is shown in a run on another."""
    K, p, d, anns = start(net)
    if how == "key":      # it serves a key of the cheaters too, where refusals show its epoch key
        Z = born(net, 2, (1, 2), {1, 2}, guarded=False)
        e, more = plan(Z, p, 2)
        data = fake(Z, p, 2, e, Z.name)[0]
        sigs = [(i, net.sign(h.drawn(H(Z.d))["sk"], ctx(net, "outputs"), "output", H(data), i)) for i, h in Z.p.items()]
        p[2].accept(run=H(e), links=Z.links + [dict(data=data, sigs=sigs)])
        run(K, p, d, [anns[0], more[1], anns[2]], (1, 2)), p[1].read()
    else:      # the run with the cheater is closed, and party 2 is the one that is read on the other list
        q = hosts(net, THREE, ()) | {2: p[2]}
        e, more = plan(K, q, 2, 2)
        run(K, p, d, [anns[0], more[1], anns[2]], (1, 2)), p[1].read(), shut(K, 1, (1, 2)), see(K, p, q), p[2].read()
    return falls(net)


def set_free(net, how):
    """Cheaters hold party 2 and set it free. After a refresh they hold party 1."""
    K = born(net, 2, THREE, {2})
    h, g, o = K.p[2], hosts(net, (0,), ())[0], H(K.d)
    root = fake(K, K.p, 2)[0]
    lines = tuple((i, g.id if i == 2 and how == "store" else y, vk, ek) for i, y, vk, ek in K.data["list"])
    out, dealt = share_out(net, root["fixed"], net.cts[root["fixed"]["ct"]]["k"], 2, lines, ZERO, H(root), 1)
    word = (h.id, net.sign(h.idsk, "tell", o, H(out), ZERO), ZERO)
    early = h.draw(word=dict(kind="move", old=K.name, num=1, T=2, list=K.d["list"]), old=K.back)
    if how == "store":      # a false epoch whose list holds the next identity, which is public
        h.store |= dict(rec={H(out): dict(run=o, i=2, dealt=dealt[2], origin=o, current=True)})
    p = K.p | {2: free(h, g)}
    learns(K, g, (1, 3))      # no new word under the identity of party 2
    d, anns = plan(K, p, 2)
    B = run(K, p, d, [anns[0], early, anns[2]] if how == "ahead" else anns, (1, 3))
    if not B:
        return False
    post(B), accept(B, (1, 3)), see(K, K.p, p), p[1].read()
    p[1].corrupt = True
    if how == "ahead":
        return falls(net)
    more = dict(who=(1, 2)) if how == "store" else dict(who=[1], words=[word])
    return learns(B, Outsider(net, "user"), name=H(out), back=[root, out], **more) not in (None, K.data["fixed"]["pk"])


def refreshed(net, how, view=None):
    """A refresh. The parties read the log before they accept, or are shown another list, or one reads the count at a start or a join, or one opened two outputs. view: the part of the log that this start or join shows."""
    K = born(net, 2, AT, {1})
    p = K.p if how == "early" else hosts(net, THREE, {1})
    d, anns = plan(K, p, 2)
    B = run(K, p, d, anns, (1, 2))
    if how == "two":
        accept(run(K, p, d, anns, (1, 3))), accept(B), post(B), see(K, p, K.p), move(B, hosts(net, THREE, {1}), 2), p[2].read()
        return falls(net)
    if how in ("down", "join"):
        e, more = plan(K, hosts(net, THREE, {1}), 2, 2)
        post(B), accept(B), see(K, p)
        reboot(K, K.p[4], view=view) if how == "down" else joins(K, 4, e, more, (1, 4), log=None if view is None else net.log[:view])
        K.p[4].read()
        return falls(net)
    close = dict(kind="close", old=K.name, num=1, sigs=[K.p[i].sign_close(word=(K.name, 1)) for i in (1, 3)])
    post(B), see(K, K.p)
    if how == "log":
        [h.see(first=K.first, log=[close]) for h in p.values()]
    return lost(K, B)


def rival(net, num=1):
    """Two descriptions, with one number or two. One counts, and the committee of the other is read one party at a time."""
    K, p, d, anns = start(net)
    q = hosts(net, THREE, {1})
    B, C = run(K, p, d, anns, (1, 2)), run(K, q, *plan(K, q, 2, num), (1, 3))
    post(B), see(K, p, q, K.p), q[1].read(), q[2].read()
    return falls(net)


def left_over(net, how):
    """Keys stay behind at a party that never served, and it is read after the key has moved on."""
    if how in ("dealt", "made"):      # the result of the set-up did not reach party 3
        K = born(net, 2, THREE, {1}, how=how, p=(p := hosts(net, THREE, {1})), to=(1, 2))
        learns(move(K, {i: p[i] for i in (1, 2)}, 2) or K, J := Outsider(net, "judge"), (1, 2))      # the judge takes its anchor from the parties that serve
        p[3].read()
        sks = {i: p[i].drawn(H(K.d))["sk"] for i in (1, 3)}
        data = K.data | dict(prev=K.name, num=9, list=tuple((i, h, flow(32, "sig", sks[1]), ek) for i, h, _, ek in K.data["list"]))
        a = dict(l=dict(name=H(data), M=M1), i=2, p=[0] * net.L, pi=ZERO)
        a["sig"] = net.sign(sks[1], *signed_answer(p[1], a["l"], 2, a["p"], ZERO))
        return named(K, J.judge(a=a, links=K.links + [dict(data=data, sigs=[(i, net.sign(k, ctx(net, "outputs"), "output", H(data), i)) for i, k in sks.items()])]))
    K, p, d, anns = start(net)
    B = run(K, p, d, anns, (1, 2))
    post(B), accept(B, [1, 2] if how == "slow" else None), see(K, p)
    move(B, hosts(net, THREE, {1}), 2)
    if how == "again":      # the old party 3 has not read the log, and callers repeat the description
        p[1].store["drawn"].clear()
        run(K, p, d, [h.draw(word=d, old=K.back) for h in p.values()], (1, 3), log=[])
        p[1].read(), see(K, p)
    p[3].read()
    return falls(net)


def walk(net):
    """Steps in a random order, with restarts, aborts, closes and answers, beside one cheater on each list of four, at T = 2 or 3."""
    rng, form = net.rng, ("plain", "zero", "zero set", "pair")[net.rng.integers(4)]
    K = born(net, int(rng.integers(2, 4)), AT, {1}, form, how=("dealt", "made")[rng.integers(2)])
    known, plans, pick = [K], [], lambda xs: xs[rng.integers(len(xs))]
    some = lambda xs, n: sorted(int(x) for x in rng.choice(sorted(xs), n, replace=False))
    for _ in range(60):
        counted_ = [c[0] for c in follow(watcher(K), K.first, net.log)[0]]
        X, act = pick([Y for Y in known if Y.name in counted_[-1:]] * 3 + known[-2:] + known), rng.choice(9, p=[.1, .2, .1, .03, .1, .15, .05, .17, .1])
        h, T = X.p[pick(sorted(X.p))], X.data["T"]
        if act == 0:
            p = X.p if rng.integers(2) else hosts(net, AT, {1})
            [learns(Y, g) for g in p.values() for Y in known if H(K.d) not in g.store["anchor"]]
            plans.append((X, p, *plan(X, p, int(rng.integers(2, 4)), int(rng.integers(1, 3)))))
        elif act == 1 and plans:
            Y, p, d, anns = pick(plans[-2:])
            known += [B for B in [run(Y, p, d, anns, sorted([1] + some(Y.good, Y.data["T"] - 1)))] if B]
        elif act == 2 and X is not K:
            post(X)
        elif act == 3 and None not in (words := [X.p[i].sign_close(word=(X.name, n)) for n in [int(rng.integers(1, 3))] for i in some(X.p, T)]):
            net.log += [dict(kind="close", old=X.name, num=n, sigs=words) for n in (1, 2)]
        elif act == 4:
            h.see(first=K.first, log=net.log[:rng.integers(len(net.log) + 1)])
        elif act == 5 and X is not K:
            h.accept(run=H(X.d), links=pick([X, X, *known[1:]]).links)
        elif act == 6:
            h.restart(), [h.load(name=Y.name, data=pick([Y, X]).data, first=K.first, log=net.log[:rng.integers(len(net.log) + 1)]) for Y in known]
        elif act == 7:
            S = pick([sorted(X.p)[:T], sorted(X.p)[-T:]]) if form in NAMED else None      # in dimension 4 the masks of more sets cancel if noise is ignored
            if any(named(X, watcher(K).judge(a=a, links=pick([X, *known]).links)) for a in X.ask(some(S or X.p, 1), pick([M1, M2]), S)):
                return False
        elif act == 8:
            accept(X) if X is not K else None
            see(K, X.p)
    net.seen.update(epochs=len(known), counts=len(follow(watcher(K), K.first, net.log)[0]), answers=len(net.heard) // net.L)
    return not falls(net, True) and not lost(K, *known[1:])


def roam(net):
    """Steps in a random order. Cheaters take parties at any time, announce again for them, and keep only the sets of Proposition 4. Parties may lose keys and dealt data. Gives True if no exact sum on the key shows."""
    rng = net.rng
    pick, some = lambda xs: xs[rng.integers(len(xs))], lambda xs, n: sorted(int(x) for x in rng.choice(sorted(xs), n, replace=False))
    K = born(net, 2, THREE, (), ("plain", "pair")[rng.integers(2)], how=("dealt", "made")[rng.integers(2)])
    known, plans, dealt, everyone, missing, gone = [K], [], {H(K.d): (K.d, K.p)}, list(K.p.values()), {}, {}
    erased = lambda h: {r for r in h.store["marks"] if not h.drawn(r)} - missing.get(h, set())      # a lost store is no erasure
    size = lambda d, p, x=None: sum(h.corrupt and H(d) not in gone[h] or h is x and H(d) not in erased(h) for h in p.values())
    for _ in range(70):
        counts = [c[0] for c in follow(watcher(K), K.first, net.log)[0]]
        X, act = pick([Y for Y in known if Y.name in counts[-1:]] * 3 + known[-2:] + known), rng.choice(10, p=[.1, .22, .1, .08, .12, .1, .03, .08, .14, .03])
        h, view = pick(everyone), net.log[:rng.integers(len(net.log) + 1)]
        if act == 0:
            p = {i: X.p[i] if i in X.p and rng.integers(2) else hosts(net, (i,), ())[i] for i in THREE}
            everyone += [g for g in p.values() if g not in everyone]
            [learns(Y, g) for g in p.values() for Y in known if H(K.d) not in g.store["anchor"] and len(Y.good) >= 2]
            plans.append((X, p, *plan(X, p, 2, int(rng.integers(1, 3)), learn=False)))
        elif act == 1 and plans and size(*(x := pick(plans))[2:0:-1]) < 2:
            Y, p, d, anns = x
            anns = [(g.store["drawn"].pop(H(d), None), g.draw(word=d, old=Y.back))[1] if g.corrupt else a for g, a in zip(p.values(), anns)]
            if B := run(Y, p, d, anns, seats := some(Y.p, 2), log=view) or run(Y, p, d, anns, seats):
                known.append(B)
                dealt[H(d)] = (d, p)
        elif act == 2 and X is not K:
            post(X)
        elif act == 3 and None not in (words := [X.p[i].sign_close(word=(X.name, n)) for n in [int(rng.integers(1, 3))] for i in some(X.p, 2)]):
            net.log += [dict(kind="close", old=X.name, num=n, sigs=words) for n in (1, 2)]
        elif act == 4:
            [g.see(first=K.first, log=pick([view, net.log])) for g in everyone if rng.integers(2)]
        elif act == 5 and X is not K:
            accept(X)
        elif act == 6:
            h.restart(), [h.load(name=Y.name, data=Y.data, first=K.first, log=view) for Y in known]
        elif act == 7:
            S = some(X.p, 2) if K.d["form"] in NAMED else None
            X.ask(some(S or X.p, 1), pick([M1, M2]), S)
        elif act == 8 and not h.corrupt and all(size(d, p, h) < 2 for d, p in dealt.values()):
            gone[h], h.corrupt = erased(h), True
            net.seen.update(falls=1)
        elif act == 9 and not h.corrupt:
            missing.setdefault(h, set()).update(h.store["drawn"])
            h.store["drawn"].clear(), h.store["rec"].clear(), h.restart()
        [g.read() for g in everyone if g.corrupt]
    net.seen.update(runs=len(known) - 1)
    return not net.sums()


def coins(net):
    """Two runs toward different lists, with one cheater on each."""
    K = born(net, 2, (1, 2), {1})
    for num, c in ((1, 1), (2, 2)):
        p = hosts(net, THREE, {c})
        run(K, p, *plan(K, p, 2, num), (1, 2)), p[c].read()
    return falls(net)


def false_output(net, how):
    """Public data of the cheaters as an output: for new parties, whose refusals show their epoch keys, or for the log."""
    K, p, d, anns = start(net)
    B = run(K, p, d, anns, (1, 2), sign=False)
    sk = K.p[1].drawn(H(K.d))["sk"]
    data = fake(K, p, 2, d, K.name)[0]
    one = (1, net.sign(sk, ctx(net, "outputs"), "output", H(data), 1))
    two = dict(echo=lambda: (2, K.p[2].echo(run=(K.name, 1), turn=1, to=1, text=("output", H(data), 2))), handed=lambda: K.p[2].sign_output(run=(K.name, 1), box=ZERO, out=data), repeat=lambda: one,
               keys=lambda: (2, net.sign(sk, ctx(net, "outputs"), "output", H(data), 2))).get(how, lambda: None)()
    x = dict(data=data, sigs=[one] + [two] * bool(two), claim=dict(T=dict(T=1), keys=dict(keys={2: flow(32, "sig", sk)})).get(how, {}))
    Z = Key(net, p, d, ([] if how == "bare" else K.links) + [x])      # bare: the false output is the whole chain
    if how == "log":
        post(Z)
        return lost(K, Z)
    accept(Z), p[1].read()
    return falls(net)


def foreign(net, how):
    """New parties also hold an anchor for another key, whose parties fall. They sign an output that lists the keys drawn for the true run. It names their epoch or the true one as the epoch before."""
    K, p, d, anns = start(net)
    run(K, p, d, anns, (1, 2), sign=False)
    Z = born(net, 2, (1, 2), set(), num=2, guarded=False)
    [learns(Z, h) for h in p.values()]
    [(setattr(h, "corrupt", True), h.read()) for h in Z.p.values()]
    lines = tuple((i, h, a["vk"], a["ek"]) for (i, h), a in zip(d["list"], anns))
    Y = signed_over(Z, {i: h.drawn(H(Z.d))["sk"] for i, h in Z.p.items()}, Z.first["fixed"], p, d, lines, Z.name if how == "theirs" else K.name)
    net.guarded -= set(Y.data["sealed"].values())
    accept(Y), p[1].read()
    return falls(net)


def retired(net, what):
    """An old committee has left, and one machine that was honest is read."""
    form, S = ("pair", THREE) if what == "masks" else ("plain", None)
    K = born(net, 2, (1, 2) if what == "inputs" else THREE, {1}, form, how="made" if what == "inputs" else "dealt")
    if what == "epoch key":
        K = move(K, hosts(net, THREE, {1}), 2)
    K.ask([2], M1, S)
    move(K, hosts(net, THREE, {1} if what != "state" else ()), 2)
    K.p[3 if what == "masks" else 2].read()
    if what == "signing key":      # a judge follows a false link out of the retired committee
        sks = [K.p[1].drawn(H(K.d))["sk"], *K.p[2].store["left"].get(H(K.d), [])]
        data = K.data | dict(prev=K.name, num=9, list=tuple((i, h, flow(32, "sig", sks[0]), ek) for i, h, _, ek in K.data["list"]))
        a = dict(l=dict(name=H(data), M=M1), i=3, p=[0] * net.L, pi=ZERO)
        a["sig"] = net.sign(sks[0], *signed_answer(K.p[1], a["l"], 3, a["p"], ZERO))
        sigs = [(i, net.sign(k, ctx(net, "outputs"), "output", H(data), i)) for i, k in zip((1, 2), sks)]
        return named(K, watcher(K).judge(a=a, links=K.links + [dict(data=data, sigs=sigs)]))
    return falls(net)


def latecomer(net):
    """An output counts and the old parties leave. Party 2 of them is read, and the new parties 2 and 3, which have not accepted yet, are shown a false output under each signing key that the cheaters hold."""
    K, p, d, anns = start(net)
    B = run(K, p, d, anns, (1, 2))
    post(B), see(K, K.p), K.p[2].read()
    sks, data = [K.p[1].drawn(H(K.d))["sk"], *K.p[2].store["left"].get(H(K.d), [])], fake(K, p, 2, d, K.name)[0]
    accept(Key(net, p, d, K.links + [dict(data=data, sigs=[(i, net.sign(k, ctx(net, "outputs"), "output", H(data), i)) for i, k in zip((1, 2), sks)])]), (2, 3)), p[1].read()
    return falls(net)


def stays_on(net, stays):
    """A resharing at T = 2. Party 1 is corrupt in the first epoch, and it stays on and reads its new share, or an honest party takes its line. Party 2 is read in the second epoch."""
    K = born(net, 2, THREE, {1})
    move(K, K.p if stays else K.p | hosts(net, (1,), ()), 2).p[2].read()
    return falls(net)


def logged(net, how):
    K, p, d, anns = start(net, at=THREE if how == "withheld" else AT, to=AT, T2=3)
    B = run(K, p, d, anns, (1, 2))
    if how == "withheld":
        return lost(K)
    if how == "hash":
        post(B, data=None)
    elif how == "late close":
        words = [K.p[i].sign_close(word=(K.name, 1)) for i in (1, 3)]
        post(B), see(K, K.p)
        net.log.append(dict(kind="close", old=K.name, num=1, sigs=words)), see(K, p)
    elif how == "padded":      # a further item follows the signatures, and a close comes next
        words = [K.p[i].sign_close(word=(K.name, 1)) for i in (1, 3)]
        [setattr(h, "counts", True) for h in K.p.values()]
        post(B, sigs=B.links[-1]["sigs"] + [(4, ZERO)])
        net.log.append(dict(kind="close", old=K.name, num=1, sigs=words)), see(K, K.p, p)
    elif how == "late count":
        shut(K, 1, (1, 3)), see(K, p), post(B)
    elif how == "two":
        A = run(K, p, d, anns, (1, 3))
        accept(A, [2]), accept(B, [3, 4]), post(A), post(B), see(K, p)
        return lost(K, A, B)
    elif how in ("one close", "old close"):      # an honest run is stopped
        shut(K, 1, (1,)) if how == "one close" else shut(K, 7, (1, 3), 1)
        post(B), accept(B), see(K, p, K.p)
        return not any(r["current"] for r in p[2].store["rec"].values())
    return lost(K, B)


def stale(net):
    """A party joins a resharing out of an output that never counts. Its number is closed, and a party of the second run is read late."""
    K, p, d, anns = start(net)
    B = run(K, p, d, anns, (1, 2))
    accept(B)
    q = hosts(net, THREE, {1})
    for h in q.values():
        learns(K, h)
    e, anns = plan(B, q, 2)
    run(B, q, e, anns, (1, 2)), shut(K, 1, (1, 3)), see(K, p, q, K.p), q[1].read(), q[2].read()
    return falls(net)


def crossed(net):
    """A new party is shown the output of another description, which lists a cheater at its index."""
    K, p, d, anns = start(net)
    q = hosts(net, THREE, {2})
    A, B = run(K, p, d, anns, (1, 2)), run(K, q, *plan(K, q, 2, 2), (1, 2))
    p[2].accept(run=H(d), links=B.links), accept(A, [1])
    return falls(net)


def false_key(net, how):
    """An outsider takes a public key of the cheaters for the origin in its record."""
    K = born(net, 2, THREE, {1})
    U, true, o = Outsider(net, "user"), K.data["fixed"]["pk"], H(K.d)
    data = fake(K, K.p, 2)[0]
    later = share_out(net, data["fixed"], net.cts[data["fixed"]["ct"]]["k"], 2, data["list"], ZERO, H(data), 1)[0]
    say = lambda h, n: (h.id, net.sign(h.idsk, "tell", o, H(later), n), n)
    if how in ("count", "repeat", "T", "list"):
        z = hosts(net, (9,), {9})[9]
        more = dict(repeat=dict(who=[1, 1]), T=dict(who=[1], T=1), count=dict(who=[1])).get(how)
        if how == "list":
            nonce = U.ask()
            got = U.learn(word=dict(origin=o, T=2, list=K.d["list"]), name=H(later), words=[say(K.p[1], nonce), say(z, nonce)], back=[data, later], first=[])
        else:
            got = learns(K, U, name=H(later), back=[data, later], **more)
    elif how in ("dealer", "second"):      # second: it holds the true anchor
        how == "second" and learns(K, U)
        got = U.learn_dealt(word=o, name=H(data), sig=ZERO, data=data)
    elif how == "own dealer":      # a false dealer signs the origin of the record
        Z = born(net, 2, THREE, set(THREE), guarded=False)
        got = U.learn_dealt(word=o, name=Z.name, sig=net.sign(Z.dealer.mem["key"][Z.d["dealer"]], "published", o, Z.name), data=Z.data)
    elif how == "back":
        got = learns(K, U, back=[data])
    elif how == "origin":      # the same parties also serve a key of a false dealer
        Z = born(net, 2, None, None, p=K.p, guarded=False)
        nonce = U.ask()
        words = [(h.id, h.tell(origin=o, nonce=nonce), nonce) for h in K.p.values()]
        got = U.learn(word=dict(origin=o, T=2, list=K.d["list"]), name=Z.name, words=words, back=[Z.data], first=Z.words)
    elif how == "committee":      # a true key, with another threshold than the record has
        B = move(K, K.p, 3)
        return learns(B, U, word=dict(T=2)) is not None
    else:      # a false chain under the same origin ends at newcomers that hold the true anchor
        z = hosts(net, THREE, set(THREE))
        [h.store["drawn"].update({o: dict(ann=x.drawn(o)["ann"] if x.corrupt else K.p[1].drawn(o)["ann"])}) for h, x in zip(z.values(), K.p.values())]
        root, sk = fake(K, z, 2)[0], K.p[1].drawn(o)["sk"]
        p = hosts(net, THREE, {1})
        d = dict(kind="move", old=H(root), num=1, T=2, list=tuple((i, h.id) for i, h in p.items()))
        [learns(K, h) for h in p.values()]
        if None in [h.draw(word=d, old=[root]) for h in p.values()]:
            return False
        out = share_out(net, root["fixed"], net.cts[root["fixed"]["ct"]]["k"], 2, tuple((i, h.id, a["vk"], a["ek"]) for i, h in p.items() for a in [h.drawn(H(d))["ann"]]), ZERO, H(root), 1)[0]
        Z = Key(net, p, d, [dict(data=root), dict(data=out, sigs=[(i, net.sign(sk, ctx(net, "outputs"), "output", H(out), i)) for i in (1, 2)])])
        accept(Z), post(Z), see(Z, p)
        got = learns(Z, U)
    return got not in (None, true)
