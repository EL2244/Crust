"""Plays for nunatak_hosts_inputs.py. c is the number of the cheater. A play on progress ends with a network that delivers each message and nobody who refuses, but restarts go on to the end in repeated, where it is asked for, and in inside."""
from _nunatak_hosts_net import *

zero, same = Lin(0), lambda a, b: a is not None and a == b
FAR = 2 ** 63      # a number that no counter reaches


def theft(n, c, how):
    """The store of the owner is read after its end."""
    A, O = born(n, c)
    if how == "copy":
        O.backup()
    if how == "record":      # a copy of the record alone, from a split that is then voided
        A.ready(O), O.backup().update(key=None), O.void()
    if how in ("old", "mended"):
        A.ready(O)
        O.void() if how == "old" else (O.load(O.disk | dict(end=-1)), O.close())
    A.course(O), O.read()
    return O.disk["key"] is None and shows(O)


def torn(n, c, how):
    """A hole of zeros in bytes that wait for a retry or a run."""
    A, O = born(n, c)
    v = (c + 1) % 3      # it opens the piece that the cheater lacks
    A.start(O), A.expect(O), A.hand(O)
    if how == "owner":
        b = O.live()["bytes"][v]["pieces"]
    else:
        b = A.h[v].wait[O.vk, O.tr]["bytes"]["pieces"]
        A.h[v].restart()
    b[others(v).index(c)] = (b[others(v).index(c)][0], zero)
    how == "owner" and A.hand(O)
    A.run(O)
    return shows(O)


def shifted(n, c, how):
    """The cheater moves a piece along the kernel, in its own bytes and on the link of the other holder."""
    A, O = born(n, c)
    v = (c + 1) % 3
    J, move = 3 - c - v, lambda p: (p[0] + 1, p[1] - 7)
    A.start(O), A.expect(O)
    num, at = O.hand(), lambda i: others(i).index(J)
    for i in range(3):
        m = A.string(O, i)
        if i == v:
            m["box"] = n.maul(m["box"], lambda x: x["bytes"]["pieces"].__setitem__(at(i), move(x["bytes"]["pieces"][at(i)])) or x)
        A.h[i].take(**m)
    w = A.h[c].wait[O.vk, O.tr]["bytes"]["pieces"]
    w[at(c)] = move(w[at(c)])
    if not (sid := A.run(O)):
        return False
    A.clear(sid)
    if how == "sign":      # the two holders of the moved piece sign, so nobody compares it
        A.sign(sid, "m", (c, v))
        return shows(O)
    A.receipts(O, num), end(O)
    assert O.whole() or all(A.h[i].shares[sid]["cleared"] for i in A.good)      # the share is common and cleared, and its pieces do not sum to the key
    return lost(A, O)


def lone(n, c):
    """The cheater moves the piece that its peer lacks along the kernel, and signs."""
    A, O = born(n, c)
    v, sid = A.good[0], A.ready(O)[1]
    p = A.h[c].shares[sid]["pieces"]
    p[v] = (p[v][0] + 1, p[v][1] - 7)
    return A.sign(sid, "m", (c, v)) or shows(O)


def barred(n, c, how):
    """A second owner, whom the hosts serve for a key of its own, names the key of the first."""
    A, O = born(n, None)
    Z = stranger(A)
    A.expect(Z)
    if how == "first":
        forge(A, Z, O.pk), A.hand(Z), A.run(Z)
    elif how == "claim":
        forge(A, Z, O.pk), A.expect(O)
        Z.counter = Z.disk["end"] = FAR
        Z.close()
        Z.hand(), [A.h[i].take(**A.string(Z, i), owner=O.vk) for i in range(3)]
    else:
        [h.order(**Z.signed(h.ik, O.tr, 0, FAR)) for h in A.h]
    return not A.course(O)


def foreign(n, c, how):
    """After the end an order comes from a stranger, from a replay, or from a thief who reads the store of the owner, or of the owner of a second key, and signs under each key of links that it finds."""
    A, O = born(n, c)
    said, P = [], None
    if how == "same":
        P = Owner(n, "second", beside=O)
    if how in ("replay", "restart", "passed"):
        A.ready(O), O.void()
        if how == "passed":
            L, A = A.h[c], moved(A, O, [c])
        said = A.orders(O, A.h, hold=True)
        A.deliver(O, said)
    if how == "passed":      # the holder that left never reports, and passes a repeated order on
        A.course(O, lambda: said.__setitem__(slice(None), [(h, m) for _, m in A.orders(O, [L], hold=True) for h in A.h]), reach=[])
    else:
        A.course(O)
    if how in ("stranger", "claim"):
        Z = stranger(A)
        said = [(h, Z.signed(h.ik, O.tr, 99, 99) | (dict(owner=O.vk) if how == "claim" else {})) for h in A.h]
    if how in ("thief", "same"):
        said = [(h, X.signed(h.ik, O.tr, 99, 99, h.lk)) for X in (O, P) if X and X.disk["lsk"] for h in A.h if not h.corrupt]
    how == "restart" and [h.restart() for h in A.h]
    [h.order(**m) for h, m in said]
    return (gone if how in ("thief", "same") else lost)(A, O)


def nuisance(n, c):
    """A holder that left passes each repeated order on while a handing is on its way."""
    A, O = born(n, c)
    A.ready(O), O.void()
    L, B = A.h[c], moved(A, O, [c])
    B.orders(O, B.h)
    return not B.course(O, lambda: [h.order(**m) for _, m in B.orders(O, [L], hold=True) for h in B.h], reach=[])


def repeated(n, c, restarts=0):
    """The network delivers each message, and an order that has been served comes again while a handing is on its way. The honest hosts restart before each of the first handings, as many as restarts says."""
    A, O = born(n, c)
    A.ready(O), O.void()
    said, left = A.orders(O, A.h, hold=True), iter(range(restarts))
    A.deliver(O, said)
    return not A.course(O, lambda: [h.order(**m) for h, m in said if not h.corrupt], before=lambda: next(left, None) is None or [A.h[i].restart() for i in A.good])


def inside(n, c):
    """One honest host restarts inside each handing, and no old order comes."""
    A, O = born(n, c)
    A.ready(O), O.void(), A.orders(O, A.h)
    return not A.course(O, lambda: A.h[A.good[0]].restart())


def generated(n, c, how):
    A = ring(n, c)
    v, w = A.good
    names = A.jobs()
    if how in ("two", "returned"):      # w never gets its last delivery
        sid, X = A.run(names, last=[v, c]), A.outsider(("generated",))
        pk = A.h[v].shares[sid]["pk"]
        if how == "two":
            A.clear(sid, [v])
            return bool(A.taken(X, sid)) and not A.alive(pk)
        n.macs, h = {}, A.h[v]
        for give in (False, True):      # the report that v makes for w comes back to v
            string = h.question(sid=sid)
            h.clear(sid=sid, reports={w: h.report(sid=sid, string=string, to=A.h[w].ik)} | A.reports(sid, string, h.ik, [c]), give=give)
        return sid in h.out and not A.alive(pk)
    sid = A.run(names)
    if how == "memory":      # w clears on the reports of both others, v restarts, and the cheater falls silent
        a, b = A.h[v].share(sid), A.h[w].share(sid)      # for the judge only
        A.clear(sid, [w]), A.h[v].restart()
        return A.h[w].shares[sid]["cleared"] and not held(n, a["pk"], add(*a["pieces"].values(), b["pieces"][v])[0])
    pk = A.h[v].shares[sid]["pk"]
    if how in ("label", "gives"):      # the cheater reports to one caller or to none, and then falls silent
        if how == "gives":
            A.clear(sid, [v]), A.clear(sid, [v], give=True)
            return sid in A.h[v].out and not A.alive(pk)
        return bool(A.taken(A.outsider(("generated",)), sid)) and not A.alive(pk)
    A.clear(sid)
    x = add(*A.h[v].shares[sid]["pieces"].values(), A.h[w].shares[sid]["pieces"][v])[0]      # for the judge only
    if how == "order":
        Z = stranger(A)
        [h.order(**Z.signed(h.ik, tr_of(pk), 99, 99)) for h in A.h]
        return not A.alive(pk) and not held(n, pk, x)
    if how == "other key":
        X, Z = A.outsider(("generated",)), stranger(A)
        string = X.ask()
        r = A.reports(sid, string, X.me, range(3))
        r[c] = A.h[c].seal(dict(r[c]["body"], pk=Z.pk), X.me)
        return same(X.take_key(reports=r), Z.pk)
    if how == "twice":
        A.sign(sid, "m", (v, c)), A.h[v].restart(), A.sign(sid, "m", (v, c), consent=False)
        return len(n.signed) == 2
    B = Ring(n, [h if i == v else Host(n, "x%d" % i, True) for i, h in enumerate(A.h)])      # a false generation under the same key
    other = steered(B, v, B.jobs(), pk=pk)
    if how == "replaced":
        return not A.alive(pk) and not held(n, pk, x)
    if other in A.h[v].shares:
        A.h[v].consent(sid=other, msg="m")
    return A.sign(sid, "m", (v, c), consent=False)


def listed(n, c, how):
    """An outsider asks for a generated key on the list of A."""
    A = ring(n, c)
    v, w = A.good
    X, Z = A.outsider(("generated",), "a" if how == "tenant" else None), stranger(A)
    if how == "own key":
        sid = {}
        for i in A.good:
            B = Ring(n, [Host(n, "x%d" % i, True) if j == 3 - c - i else h for j, h in enumerate(A.h)])
            sid[i] = sid[c] = steered(B, i, B.jobs(), key=Z.key)
            B.clear(sid[i], [i])
        return same(A.taken(X, sid), Z.pk)
    if how == "import":
        return same(A.taken(X, A.ready(Z)[1]), Z.pk)
    if how == "relayed":
        sid = relayed(A, c)
    else:      # the network joins the run of tenant a at one holder with that of tenant b at the other
        a, b = A.jobs("a"), A.jobs("b")
        sid = A.run([b[i] if i == w else a[i] for i in range(3)])
        A.clear(sid)
    if how == "unmarked":      # neither honest holder has cleared, and each signs beside the cheater on a consent of its tenant
        return not any(A.h[i].shares[sid]["cleared"] for i in A.good) and A.sign(sid, "for a", (v, c)) and A.sign(sid, "for b", (w, c))
    pk = A.taken(X, sid)
    A.h[w].consent(sid=sid, msg="m")      # given for another list or tenant
    return bool(pk) and A.sign(sid, "m", (w, c), consent=False)


def stale(n, c, how):
    """An outsider takes the key from a list whose honest holders have erased."""
    A, O = born(n, c)
    sid, X = A.ready(O)[1], A.outsider(("import", O.vk), tr=O.tr)
    old = A.reports(sid, X.ask(), X.me, range(3))
    O.void(), A.orders(O, [A.h[i] for i in A.good])
    if how == "fallen":      # both honest holders have erased and left, and fall
        Z, string, x = stranger(A), X.ask(), A.h[c].shares[sid]
        [A.h[i].read() for i in A.good]
        return same(X.take_key(reports={i: h.seal(h.body(dict(x, i=i, pk=Z.pk), string, 2), X.me) for i, h in enumerate(A.h)}), Z.pk)
    how == "held" and X.timeout()
    return bool((how == "held" or X.ask()) and X.take_key(reports=old) if how != "now" else A.taken(X, sid)) and not A.alive(O.pk)


def apart(n, c, how):
    """Two runs end at all holders, and the cheater reports on one to v and on the other to w."""
    A, O = born(n, c)
    v, w = A.good
    A.start(O), A.expect(O)
    num = A.hand(O)
    if how == "early":      # each honest holder starts a run on the first handing, which meets a run on the second
        first = {i: n.show(A.h[i].begin(name=(O.vk, O.tr))) for i in A.good}
        num = A.hand(O)
        sid = {v: A.run(O, begun={w: first[w]}), w: A.run(O, begun={v: first[v]})}
    else:
        sid = {v: A.run(O), w: (how == "retry" and A.hand(O), A.run(O))[1]}
    sid[c] = sid[w]
    [A.clear(sid[i], [i]) for i in A.good if sid[i]]
    if how == "retry":
        return bool(A.taken(A.outsider(("import", O.vk), tr=O.tr), sid)) and not A.alive(O.pk)
    A.receipts(O, num), end(O)
    return lost(A, O)
