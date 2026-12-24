"""More plays for nunatak_hosts_inputs.py: voids, new holders and old records. A holder that leaves with no report is read at once. One holder of the new split may be read once this split has started."""
from _nunatak_hosts_net import *

zero = Lin(0)


def stays(n, c, how):
    """The cheater leaves. A holder that stays keeps something of the old split, and is read later."""
    A, O = born(n, c)
    v, w = A.good
    V, old, P = A.h[v], [], None
    if how == "key":      # one key of links for two keys, whose counters run alike
        P = Owner(n, "second", beside=O)
        A.give(P), A.ready(P)
    if how in ("stale", "again"):    # reports on an earlier void are kept
        A.ready(O), O.void()
        old = A.orders(O)
    if how == "ruin":      # the machine was destroyed at an earlier void, and is built anew under its keys
        A.ready(O), O.void(), V.shares.clear(), setattr(V, "tag", V.sum()), O.destroyed(ik=V.ik), A.give(O), A.orders(O)
    if how == "job":       # the hosts also serve a second owner, and the run takes its job
        Z = stranger(A)
        A.expect(Z), A.start(O), A.expect(O), A.hand(O), A.run(O, job=(Z.vk, Z.tr))
    elif how in ("bytes", "run", "flight", "late", "after", "misfiled"):
        A.start(O), A.expect(O), A.hand(O, [w, c])
        m = how != "after" and A.string(O, v)
        how in ("bytes", "run", "misfiled") and V.take(**m)
        if how == "misfiled":      # a hole in the name under which the bytes wait
            V.wait[bytes(32), O.tr] = V.wait.pop((O.vk, O.tr))
        how == "run" and V.begin(name=(O.vk, O.tr))
    else:
        sid = A.ready(O)[1]
        how == "process" and V.join(sid=sid, run=b"batch")
        if how == "hole":      # in the job beside the share
            V.shares[sid]["job"] = ("import", bytes(32))
    O.void()
    B = moved(A, O, [c])
    if how == "again":      # they come before the next orders are made
        [O.hear(**r) for r in old], B.orders(O, B.h)
    elif how in ("unsent", "stale", "owner", "key"):      # the order never reaches v
        sent = B.orders(O, B.h, hold=True)
        B.deliver(O, [x for x in sent if x[0] is not V])
        num = next(m["num"] for h, m in sent if h is V)
        if how == "owner":
            old = [V.order(**stranger(A).signed(V.ik, O.tr, 0, num))]
        if how == "key":
            P.void(), A.orders(P, [A.h[w]])
            P.counter < num - 1 and A.orders(P, [A.h[c]])
            old = A.orders(P, [V], tell=False)
        [O.hear(**r) for r in old if r]
        A.orders(O, [A.h[c]])      # the cheater reports, and keeps its pieces
    else:
        B.orders(O, B.h)
    how == "crash" and V.restart()
    V.expire()
    how == "late" and V.take(**m)
    how == "after" and A.string(O, v)
    V.expire()
    if not B.start(O):
        return False
    V.read()
    return shows(O)


def relinked(n, c, how):
    """The key of the link of an honest holder is stolen, or two links were swapped. The thief, or the cheater, answers the order on the old link.
    The theft follows an erasure, but in the play "early". There, and where the cheater holds the link of the honest holder, the split that is voided has two corrupt holders by the count of the text."""
    A, O = born(n, c)
    v = A.good[0]
    V, rest = A.h[v], [h for h in A.h if h is not A.h[v]]
    def answer(T): (m := O.order(ik=V.ik)) and O.hear(**T.say("erased", O.vk, tr=O.tr, num=m["num"]))
    t = list(A.table)
    t[c], t[v] = (t[c][0], t[v][1]), (t[v][0], t[c][1])
    if how == "between":      # the swap lies in a list on which no split starts
        A.ready(O), O.void(), A.give(O, tuple(t)), answer(A.h[c])
    elif how in ("swapped", "leaves"):
        A.give(O, tuple(t)), A.start(O), A.expect(O), A.hand(O), O.void(), answer(A.h[c])
    elif how == "early":
        A.ready(O)
        T = stolen(V)
        O.void(), relink(V), answer(T)
    else:
        old = how == "mended" and O.backup()
        A.ready(O), O.void(), A.orders(O)
        T = stolen(V)
        relink(V)
        A = Ring(n, A.h)
        A.give(O), A.orders(O), A.ready(O)
        O.load(old) if old else O.void()      # after the load a mend names both keys
    out = how in ("leaves", "mended", "between")
    B = moved(A, O, [v if out else c], more=A.table if how == "swapped" else ())
    how == "mended" and (B.mend(O), answer(T))
    B.orders(O, rest + B.h if out else rest + [B.h[c]])
    how == "mended" and B.orders(O)
    how == "late" and answer(T)
    how == "swapped" and B.orders(O, [V])
    if not O.start():
        return False
    V.read()
    return shows(O)


def robbed(n, c):
    """The theft of the key of a link is the reason for the void. Holder c falls after its erasure. The operator gives the list with the new key if the owner has none."""
    A, O = born(n, None)
    v = (c + 1) % 3
    A.ready(O)
    T = stolen(A.h[v])
    O.void(), relink(A.h[v])
    B = Ring(n, A.h)
    O.disk["list"] or B.give(O)
    (m := O.order(ik=A.list[v])) and O.hear(**T.say("erased", O.vk, tr=O.tr, num=m["num"]))
    B.orders(O), A.h[c].read()
    assert O.start()
    O.hand(), A.string(O, c), A.string(O, v, T)
    return shows(O)


def wrong(n, c, how, slip=True):
    """A word puts a wrong key at the link of v, against the trusted part of the row on a list, and the next word keeps it. The key is the cheater's, from the first list on or after the void, or that of the other honest holder, which leaves.
    The text counts two corrupt parties of the split that is voided: the cheater holds the link of v, or a holder leaves with no report that counts. Timers fire before the read."""
    A, O = born(n, c)
    v, w = A.good
    V, X, n.timers = A.h[v], A.h[w if how == "order" else c], True
    t = tuple((ik, X.lk if i == v else V.lk if i == c else lk) for i, (ik, lk) in enumerate(A.table)) if slip else A.table
    if how == "handing":
        A.give(O, t), A.start(O), A.expect(O), A.hand(O), O.void()
    else:
        A.ready(O), O.void()
    how == "void" and A.give(O, t)
    how == "order" or O.hear(**X.say("erased", O.vk, tr=O.tr, num=O.order(ik=V.ik)["num"]))
    B = moved(A, O, [c, w] if how == "order" else [c], give=False)
    B.give(O, tuple((ik, X.lk if i == v and slip else lk) for i, (ik, lk) in enumerate(B.table)), ((X.ik, V.lk),) if how == "order" else ())
    if how == "order":      # the order for v comes on the link of w
        B.deliver(O, [(X, n.show(O.order(ik=V.ik)))]), B.orders(O, [A.h[c]])
    B.orders(O, [B.h[c], B.h[w]]), V.expire()
    if not O.start():
        return False
    V.read()
    return shows(O)


def leavers(n, c, how):
    """Holders that left are read once the new split has started. Nobody else is corrupt in the play "two", and holder c is corrupt in all others. The plays on a hole put zeros over the number of the handing, so that the split seems never to have left."""
    A, O = born(n, None if how == "two" else c)
    if how == "two":
        A.ready(O), O.void()
        B = moved(A, O, others(c))
        B.orders(O, B.h)
        return bool(B.start(O)) and [A.h[i].read() for i in others(c)] and shows(O)
    v = (c + 1) % 3      # it leaves, is honest and can be reached
    said = []
    if how.startswith("hole"):
        A.ready(O)
        O.disk["hand"]["num"] = 0
        O.restart() if how == "hole, cut" else O.void()
    else:                # the copy is older than the split that v was sent
        if how == "replayed":
            A.ready(O), O.void(), A.give(O)
            said = A.orders(O)
        old = O.backup()
        A.ready(O), O.load(old)
    B = moved(A, O, [v], give=False)
    how in ("cut", "hole, cut") and (B.mend(O, cut=True), O.restart())
    how == "voided" and O.void()
    how in ("voided", "hole, word") and O.restart()
    B.mend(O) if O.old else B.give(O)
    [O.hear(**r) for r in said], B.orders(O)
    if not B.start(O):
        return False
    A.h[v].read()
    return shows(O)


def slip(n, c, how):
    A, O = born(n, c)
    v = (c + 1) % 3
    if how == "network":      # it opens each handing with keys of its own, and names the key of the holder's link
        A.start(O), O.hand()
        X = Host(n, "network", True)
        X.jobs[0] = dict(job=("import", O.vk))
        [n.show(O.send(number=i, **X.hello(owner=O.vk) | dict(key=A.h[i].lk))) for i in range(3)]
        return shows(O)
    if how == "sealed":       # in a retry the machine of the owner seals the bytes of another number for the cheater, which runs and reports on its first bytes
        A.start(O), A.expect(O), A.hand(O)
        C, O.slip[c] = A.h[c], v
        first, num = C.wait[O.vk, O.tr]["bytes"], A.hand(O, A.good)
        if m := A.string(O, c):
            key = n.unseal(n.decaps(C.hands[m["e"]]["dk"], m["ct"]), m["box"])["key"]
            C.take(**m), C.wait[O.vk, O.tr].update(bytes=first, receipt=H(key, first))
        A.clear(A.run(O)), A.receipts(O, num)
        return shows(O) and end(O)
    if how == "same":         # one key of a link stands at two numbers
        O.disk["list"] = None
        O.close(), A.give(O, tuple((ik, A.h[c].lk if i == v else lk) for i, (ik, lk) in enumerate(A.table))), O.start(), A.expect(O), O.hand(), A.string(O, c), A.string(O, c)
        return shows(O)
    if how == "same mend":
        A.ready(O), O.load(O.disk | dict(end=-1))
        A.table = tuple((ik, A.h[c].lk if i == v else lk) for i, (ik, lk) in enumerate(A.table))
        A.mend(O), A.orders(O, [h for h in A.h if h is not A.h[v]])
        (m := O.order(ik=A.list[v])) and O.hear(**A.h[c].say("erased", O.vk, tr=O.tr, num=m["num"]))
        O.start(), O.hand(), A.string(O, c), A.string(O, c)
        return shows(O)
    if how == "links":        # two links are swapped, and a word mends the list
        t = list(A.table)
        t[c], t[v] = (t[c][0], t[v][1]), (t[v][0], t[c][1])
        A.give(O, tuple(t)), A.start(O), A.expect(O), A.hand(O), A.give(O), A.hand(O)
        return shows(O)
    A.start(O), A.expect(O), A.hand(O), A.run(O)
    how == "forgot" and O.crash()
    B = moved(A, O, [c])      # another holder at the number of the cheater, with no void
    O.live() or B.start(O)
    B.expect(O), B.hand(O)
    if not B.h[c].wait:
        return False
    A.h[v].read()
    return shows(O)


def crossed(n, c, how):
    """Reports on a share cross a void."""
    A, O = born(n, c)
    how == "word" and (A.ready(O), O.void(), A.orders(O))
    num, sid = A.ready(O)
    held, good = A.receipts(O, num, tell=how in ("late", "between", "stored")), [A.h[i] for i in A.good]
    old = how in ("copy", "stored", "word", "snapshot") and O.backup()
    how == "between" and O.finish()
    if how == "live":
        A.deliver(O, [(h, m) for h in good for m in [O.order(ik=h.ik)] if m])
    elif how == "retire":      # the orders arrive after the word
        O.void()
        sent = A.orders(O, good, hold=True)
        O.retire(num=num, known=A.known(O, num)), A.deliver(O, sent)
    elif O.disk["key"]:
        O.void(), A.orders(O, good, tell=False)
    if how == "snapshot":      # disk and memory are put back, with no start
        O.disk, O.voided, O.ended, old = old, None, [], O.copies.clear()
    how == "crash" and O.crash()
    old and (O.load(old), O.copies.clear())
    how == "word" and (O.destroyed(ik=A.h[c].ik), O.crash())
    if how == "zero":      # a hole in the void number
        O.disk["void"] = 0
        O.crash()
    if how == "new":
        A.orders(O), A.start(O), O.hand()
    [O.hear(**m) for m in held], end(O)
    return gone(A, O)


def holed(n, c, how):
    """The copy of the key is damaged, or is gone, when a void or an order is due. The hole takes both halves, since pk and one half give the other."""
    A, O = born(n, c)
    if how == "early":      # before the first handing, the bytes are the only other copy
        A.start(O), A.expect(O)
        O.disk["key"] = (zero, zero)
        O.void(), A.course(O)
        return gone(A, O)
    A.ready(O)
    if how == "gone":      # a copy of the record and of the key of the links is loaded if it outlives the end
        old = O.backup()
        old.update(key=None, end=-1), [x.update(bytes=None) for x in old["splits"]]
        A.course(O)
        O.copies and (O.load(O.copies[-1]), A.mend(O))
    else:
        how == "order" and O.void()
        O.disk["key"] = (zero, zero)
        if how == "void":      # the same fault hits the bytes
            O.live()["bytes"] = None
            O.void() or A.mend(O)
    A.orders(O)
    return gone(A, O)


def loaded(n, c, how):
    A, O = born(n, c)
    v, w = A.good
    if how == "number":      # the copy knows the first handing only
        A.start(O), A.expect(O), O.hand()
        old = O.backup()
        A.ready(O), O.load(old)
        B = moved(A, O, [c])
        B.mend(O), B.orders(O, B.h)
    elif how == "back":      # the copy is older than five handings and is loaded under the note; orders come again until they pass the last number
        old, n.notes = O.backup(), True
        A.start(O), A.expect(O), [O.hand() for _ in range(4)], A.ready(O), O.load(old)
        B = moved(A, O, [c], give=False)
        B.mend(O), [B.orders(O) for _ in range(12)]
    elif how in ("word", "mend"):      # the copy lacks only the word on a new list
        first = O.backup()
        A.ready(O), O.void(), A.give(O), A.orders(O)
        old = O.backup()
        B = moved(A, O, [c], give=how == "word")
        how == "mend" and (O.load(first), B.mend(O))
        O.load(old), O.old and B.mend(O), B.orders(O)
    else:                    # the copy names a holder that has left since
        A.ready(O)
        old = O.backup()
        O.void()
        B = moved(A, O, [c])
        B.orders(O, B.h), B.ready(O), O.load(old)
        O.old and B.mend(O)
        B.orders(O)
    if not B.start(O):
        return False
    B.expect(O), O.hand(), [R.string(O, c) for R in (A, B)], [B.h[i].take(**m) for i in A.good for m in [B.string(O, i)] if m]
    A.h[v].read()
    return shows(O)


def unsure(n, c, how):
    """The owner ends on reports that promise too little."""
    A, O = born(n, c)
    v, w = A.good
    if how == "list":      # both honest holders still have the job with the old list, and the old and the new third holder are the adversary's
        A.ready(O), O.void()
        B = moved(A, O, [c], True)
        B.orders(O, B.h), B.start(O), B.expect(O, [c])
        num = B.hand(O)
        A.h[c].wait = B.h[c].wait
        sid = A.run(O)
        A.clear(sid), A.receipts(O, num, A.good)
        r = A.h[c].receipt(by=O.vk, num=num)["m"]
        [O.hear(**B.h[c].say("stored", O.vk, **r | dict(list=x))) for x in (A.list, B.list)], end(O)
        return lost(B, O) and A.alive(O.pk)
    A.start(O), A.expect(O)
    num = A.hand(O)
    sid = A.run(O, last=[v, c] if how == "two" else range(3))
    A.clear(sid, [] if how == "uncleared" else range(3))
    A.receipts(O, num), end(O)
    how in ("restart", "memory") and [A.h[i].restart() for i in A.good]
    return (gone if how in ("two", "memory") else lost)(A, O)


def retried(n, c):
    """A retry follows a cleared handing, the owner retires on the first one, and the retry then runs."""
    A, O = born(n, c)
    num, _ = A.ready(O)
    A.hand(O), O.retire(num=num, known=A.known(O, num)), A.run(O, last=[A.good[0], c])
    return lost(A, O)


def retiring(n, c, how):
    """The owner retires on cleared shares of one handing: at one honest holder only, from two runs, or on the old list, also after the load of a copy."""
    A, O = born(n, c)
    v, w = A.good
    if how == "two":
        A.start(O), A.expect(O)
        num = A.hand(O)
        A.clear(A.run(O), [v]), O.retire(num=num, known=A.known(O, num))
        return lost(A, O)
    if how in ("list", "copy"):
        A.ready(O)
        old = how == "copy" and O.backup()
        O.void()
        B = moved(A, O, [c], True)
        B.orders(O, B.h), B.start(O), B.expect(O, [c])
        num = B.hand(O)
        A.h[c].wait = B.h[c].wait
        A.clear(A.run(O)), old and O.load(old), O.retire(num=num, known=A.known(O, num))
        return lost(B, O) and A.alive(O.pk)
    name = (O.vk, O.tr)
    A.start(O), A.expect(O), A.hand(O, [w, c])
    r1 = A.h[w].begin(name=name)
    num = O.hand()
    m = {i: A.string(O, i) for i in range(3)}
    A.h[v].take(**m[v]), A.h[c].take(**m[c])
    s1 = A.run(O, begun={w: r1})
    A.h[w].take(**m[w])
    r2 = A.h[w].begin(name=name)
    A.hand(O, [v, c])
    s2 = A.run(O, begun={w: r2})
    A.clear(s1, [v]), A.clear(s2, [w]), O.retire(num=num, known=A.known(O, num))
    return lost(A, O)


def newcomer(n, c):
    A, O = born(n, None)
    A.ready(O), O.void()
    return not moved(A, O, [c]).course(O)


STAGES = ("the tag on the image", "the test of pk", "the echo", "the piece hashes", "another end", "one sharing of the key, which signs")


def swapped(n, c, order, places, images):
    """The links of the owner lie in another order, with no retry. The cheater puts either of its pieces in each place, and opens or tags toward each honest holder any of the three images, which its pieces and pk give.
    Gives how far the run came, as a place in STAGES, and whether the key shows."""
    A, O = born(n, c)
    A.give(O, tuple((A.list[i], A.h[order[i]].lk) for i in range(3))), A.start(O), A.expect(O), A.hand(O)
    b, C = A.h[c].wait[O.vk, O.tr]["bytes"], A.h[c]
    own = list(b["pieces"])
    seen, b["pieces"] = [*map(img, own), O.pk - img(add(*own))], [own[k] for k in places]
    def bend(step, out, rid):
        if step == "open":
            r = C.runs[rid[c]]
            out[c].update({j: C.box(r, j, "open", seen[k] if c == (j + 1) % 3 else H(r["K"][3 - c - j], seen[k])) for j, k in zip(A.good, images)})
        if step == "echo":      # it names the true pk, whatever it was sent
            r = C.runs[rid[c]]
            r["pk"] = O.pk
            out[c].update({j: C.box(r, j, "echo", (H("echo", c, r["sid"], O.pk, r["pieces"][3 - c - j]), H(n.F(r["K"][j], "salt"), r["pieces"][j]))) for j in A.good})
    n.refused.clear()
    sid = A.run(O, bend=bend)
    if n.refused:
        return min(STAGES.index(r) for _, _, r in n.refused), shows(O)
    apart = all(A.h[i].shares[sid]["pieces"][c] not in own for i in A.good)      # the piece that the cheater lacks lies in the place whose pair key it lacks
    return 5 if apart and A.clear(sid) and A.alive(O.pk) and all(A.sign(sid, "m", others(d)) for d in range(3)) else 4, shows(O)


MENU = dict(live="ready ready hand hand run clear tell tell post post post end close void void void read read crash restart copy load tear order strange steal thief", old="mend mend mend move post post tell end order restart crash void void give read strange thief",
            void="move wipe wipe wipe order order post post post start start ready read crash copy load tell end hand run restart strange steal thief thief give tear ruin", end="post post post restart strange order void hand")


def walk(n, steps=120):
    """A random schedule. A machine may be read if it is then the one corrupt holder of each split that it was sent, but for those on which the owner has counted its report or has since started a split with it. The theft of the key of its link counts as a read. Gives the key shown or lost, and whether the owner ended."""
    A, O = born(n, int(n.rng.integers(3)))
    Z, pick, pool, sids, rings, marked, thieves = stranger(A), lambda xs: xs[int(n.rng.integers(len(xs)))], [], [], [A], {}, {}
    def some(): return [i for i in range(3) if n.rng.random() < .8]
    def counts(h, t, e, b): return h.ik in dict(t) and h.ik not in e and (h.corrupt or not any(h.ik in dict(u) for u, _, d in O.log if d > b))
    def budget(h): return all(not (marked.get(b, set()) - {h.ik}) for t, e, b in O.log if counts(h, t, e, b)) and (h not in A.h or not any(bad(g) for g in A.h if g is not h))
    def bad(h): return h.corrupt or h.lk in thieves
    def mark(*who): [marked.setdefault(b, set()).update(h.ik for h in who or n.hosts.values() if (who or h.corrupt or dict(t).get(h.ik) in thieves) and counts(h, t, e, b)) for t, e, b in O.log[-1 if not who else 0:]]
    for _ in range(steps):
        a, hosts = pick(MENU["end" if O.disk["key"] is None else "old" if O.old else "live" if O.live() else "void"].split()), list(n.hosts.values())
        if a == "hand" and (pick((0, 1)) or O.hand() or 1):
            A.expect(O, some())
            pool += [(R.h[i].take, m) for R in (A, pick(rings)) for i in some() for m in [R.string(O, i)] if m]
        elif a == "ready" and not O.old:
            had = len(O.log)
            sids.append(A.ready(O)[1]), len(O.log) > had and mark()
        elif a == "run":
            sids.append(pick([A, A, *rings]).run(O, last=some()))
        elif a == "clear" and sids:
            pick([A, A, *rings]).clear(pick(sids[-2:]), some())
        elif a == "tell" and O.disk["hand"]:
            pool += [(O.hear, m) for m in pick([A, A, *rings]).receipts(O, O.disk["hand"]["num"], some(), tell=False)]
        elif a == "post":
            for f, m in [pick(pool[-6:] if pick((0, 1, 1)) else pool) for _ in range(4) if pool]:
                if "void" in m:
                    pool += [(O.hear, r) for h in (f.__self__, pick(hosts)) for r in [n.show(h.order(**m))] if r]
                else:
                    f(**m)
        elif a == "close" and O.disk["hand"] and pick((0, 1)):
            A.receipts(O, O.disk["hand"]["num"]), end(O)
        elif a == "end":
            end(O)
        elif a == "void" and pick((0, 0, 1)):
            O.void()
        elif a == "move" and not O.live():
            A = moved(A, O, [pick(A.bad or [0, 1, 2]) if pick((0, 1)) else pick((0, 1, 2))])
            if pick((0, 0, 1)) and sum(map(bad, (B := Ring(n, [pick(rings).h[i] for i in range(3)])).h)) < 2:      # holders may return
                A = B
                A.give(O)
            rings.append(A)
        elif a == "give":      # stolen keys of links are replaced
            [relink(h) for h in A.h if h.lk in thieves]
            rings.append(A := Ring(n, A.h)), A.give(O)
        elif a == "steal" and not bad(h := pick(hosts)) and budget(h) and pick((0, 1)):
            mark(h)
            thieves[h.lk] = stolen(h), h.ik
        elif a == "thief" and thieves:
            T, ik = pick(list(thieves.values()))
            T.jobs[0] = dict(job=("import", O.vk))
            Ring.string(A, O, 0, T), O.hear(**T.say("erased", O.vk, tr=O.tr, num=O.disk["orders"].get(ik, (0,))[0]))
        elif a == "ruin" and pick((0, 0, 1)) and (h := pick(hosts)) not in A.h and not h.corrupt:
            h.shares, h.wait = {}, {}
            h.restart(), setattr(h, "tag", h.sum()), O.destroyed(ik=h.ik)
        elif a == "order":
            pool += [(h.order, m) for h, m in A.orders(O, hold=True)]
        elif a == "wipe":
            A.orders(O, [h for h in hosts if h.corrupt or n.rng.random() < .7])
        elif a == "start":
            A.start(O), mark()
        elif a == "crash":
            O.crash()
        elif a == "restart":
            pick(hosts).restart()
        elif a == "copy" and O.disk["key"]:
            O.backup()
        elif a == "load" and O.copies and pick((0, 0, 1)):
            O.load(pick(O.copies))
        elif a == "mend" and O.old:
            A.mend(O, cut=bool(pick((0, 0, 1)))), O.old and O.restart()
        elif a == "read" and (free := [h for h in hosts if not h.corrupt and budget(h)]) and (h := pick(free)):
            mark(h), h.read()
            [setattr(R, "good", [i for i, g in enumerate(R.h) if not g.corrupt]) for R in rings], [setattr(R, "bad", [i for i, g in enumerate(R.h) if g.corrupt]) for R in rings]
        elif a == "tear" and O.disk["splits"] and pick((0, 0, 1)):
            pick(O.disk["splits"]).update(at=[pick((0, 1, 2))] * 3) if pick((0, 1)) else O.disk.update(void=0)
        elif a == "strange":
            pick(hosts).order(**Z.signed((h := pick(hosts)).ik, O.tr, 999, 999, h.lk))
    done = O.disk["key"] is None
    gone = done and lost(A, O)
    [(mark(h), h.read()) for h in n.rng.permutation(list(n.hosts.values())) if not h.corrupt and budget(h)]
    done and O.read()
    return shows(O) or gone, done, len(O.log)
