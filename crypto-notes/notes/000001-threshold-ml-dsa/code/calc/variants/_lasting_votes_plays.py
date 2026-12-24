"""Plays on Tables A and B and on the chain (Table C) for lasting_votes_inputs.py. A play gives True if its move worked."""
from _lasting_votes_lead import *

SEVEN = dict(N=7, f=2, C=(6, 7))


def split(W, **kw):
    """Two blocks, each for one half of the honest parties."""
    W.open(**kw)
    for k, who in enumerate((W.H[:2], W.H[2:])):
        b = W.block(1, 0, W.stock[1], body=bytes([k]))
        W.give(b, W.notarized(b, who), who), W.second_votes((1, 1), who)
    return W.falls()


def plain(W, **kw): return W.open(**kw).on(6)
def slot(W): W.open(slots=(4, Q - 2), count=0); return same(W.p[4].share, S1[0::2] % Q)
def wide(W): W.open(kappa=3); [W.view(silent=W.C) for _ in range(5)]; k = [r[0] for r in W.results]; return "miss" in k and "signature" not in k


def false_batch(W):
    W.open()
    F2 = Dealer(W, W.d, True)
    dg = W.deal(1, 0, 3, F=F2)
    for a, t in F2.truth.items():
        W.known_y[a], W.sig_[a, 0], W.sig_[a, 1] = t["y"], t["s0"], plus(t["s0"], t["dp"])
    W.half(W.block(1, 0, dg))
    return W.falls()


def foretold(W, phi_of):
    """The coalition names the challenge before any vote on the block."""
    b = W.block(W.u + 1, 0, W.stock[(W.u + 1) % 2], body=b"now")
    prop = W.proposal(b, (1, W.u + 1))
    ct = W.challenge(prop, phi_of(W.first(prop)), b["list"]["atts"][0])[2]
    x = W.half(b)
    return W.answered(x["u"], x["atts"][0], ct)


def false_locks(W):
    F2 = Dealer(W.open(), W.d, True)
    W.lock_view((1, 1), F2)
    return foretold(W, lambda d1: mix(d1, [S[0] for S in F2.sheets[0]]))


def six_views(W):
    W.open()
    seen = [(W.view(W.block(n)), W.last[1])[1] for n in range(1, 7)]
    got = solve([[1] + stream([F] * MULT, "multipliers", W.first(c["prop"])) for c in seen], [c["phi"] for c in seen], F)
    return foretold(W, lambda d1: mix(d1, [[int(x) for x in got[k]] for k in range(6)]))


def no_salt(W): return foretold(W.open(), lambda d1: [1, 2])


def other(W, form):
    """The online steps of a base and the chain on one attempt."""
    W.open()
    dg = W.stock[1] if form == FORM else W.deal(1, 0, 6, form=form)
    for a in [(dg, k) for k in range(6)]:
        out = {i: must(W.p[i].other_form(a=a, msg=b"file", ctx=b"")) for i in W.d.all}
        t = W.msgs[dg][4]["body"]["public"][a[1]]
        if out[1]["z"] is not None:
            W.c[out[1]["ct"]] = pick(mu_of(b"", b"file"), t["w"].tobytes(), t["order"].tobytes())
            W.z.setdefault(a, {})[out[1]["ct"]] = W.d.unpack({i: out[i]["z"] for i in W.H})
    W.view(W.block(1, 0, dg)), W.view()
    return W.view(W.block(3, must(W.p[1].start(3, W.p[1].chain(1))), dg)) and W.falls()


def other_final(W):
    """A base signs a proposal under a context of 32 bytes."""
    dg, b = W.open().deal(1, 0, 6, form="base"), W.block(1, body=b"no vote")
    prop = W.proposal(b, (1, 1))
    for k in range(6):
        out, t = {i: must(W.p[i].other_form(a=(dg, k), msg=repr(prop).encode(), ctx=bytes(32))) for i in W.d.all}, W.msgs[dg][4]["body"]["public"][k]
        sig = out[1]["z"] is not None and KEY.assemble(W.d.unpack({i: out[i]["z"] for i in W.H}).ravel(), pick(mu_of(bytes(32), repr(prop).encode()), t["w"].tobytes(), t["order"].tobytes()))
        if sig:
            return all(W.finalized(b, dict(prop=prop, sig=sig, salt=bytes(32)), W.H))


def at_view(W, b, n):
    """A block of a corrupt leader in view n, whatever view it names, final on the token."""
    u, W.u = (1, n), n
    c = W.cert(b, W.first_votes(b, W.d.all, n), n)
    W.give(b, c, W.d.all), W.deliver(u, W.second_votes(u, W.d.all), W.d.all), W.finalized(b, must(W.p[1].open_token(view=u)))
    W.tip = (n, c["prop"][3])


def earlier(W):
    W.open(D=3, count=12)
    x = W.stage(lambda W, atts: (atts[0], 0) in W.sig_, 10)
    W.rest(x, hide=True)
    n = x["u"][1]
    W.skip(n + 1, W.H[:2]), at_view(W, W.block(n + 1, records=[dict(kind="accept", view=n, at=1, sigma=[5, 0])]), n + 2)
    W.half(W.block(n + 3, x["b"]["start"] + 1, x["atts"][0][0]))
    return W.falls()


def later(W):
    """A block names the next view and lists an attempt whose accept is public. A record for that view then passes on this list."""
    res = W.open(count=15).until(lambda r: "at" in r)
    n, old = W.u, W.last[0]["list"]["atts"][res["at"] - 1]
    at_view(W, W.block(n + 2, 0, [old] * 3, records=[W.shows[n]]), n + 1)
    x = W.half(W.block(n + 2, must(W.p[1].start(n + 2, W.p[1].chain(1))), old[0]))
    W.rest(x, hide=True)
    W.view(W.block(n + 3, records=[dict(kind="accept", view=n + 2, at=1, sigma=res["sigma"])]))
    W.half(W.block(n + 4, x["b"]["start"] + 1, old[0]))
    return W.falls()


def changed(x): return x | dict(vals=[[(v[0] + 1) % F] + v[1:] for v in x["vals"]])


def posts(W, how):
    """One false post or sum on the first attempt. Party 2 is a corrupt speaker, 1 an honest one and 3 the adder."""
    W.open(C=(2,), count=0)
    def lie(a, g, x):
        if a[1]:
            return x
        if how == "table" and g == 1:
            y = changed(x)
            return y | dict(path=x["path"][:1] + [H(v) for v in y["vals"]])
        if how == "replay" and g == 1:
            return W.p[1].speak(a=(a[0], 4))
        if how == "off the root" and g == 2:
            return x | dict(adder=changed(x))
        if how in ("two roots", "values") and g == 2:
            y = W.p[2].rooted(a, x["table"], changed(x)["vals"])
            return x | dict(adder=y) if how == "two roots" else y
        if how == "sum" and g == 0:
            return x | dict(sums=changed(dict(vals=x["sums"]))["vals"])
        if how == "old sum" and g == 0:
            y = W.p[3].add(a=(a[0], 4), posts={h: W.p[h].speak(a=(a[0], 4)) for h in (1, 2)})
            return y | dict(roots=y["roots"] if W.uses("sum names the roots") else x["roots"])
        return None if how == "silence" and g == 2 else x
    W.stock = {1: W.deal(1, 0, 6, lie=lie), 0: W.deal(0, 0, 3)}
    W.view(r=4)
    return W.named()


def handed(W):
    """A collector hands the honest leader a false accept, and the cheater is silent."""
    W.open().view()
    W.shows[1] = dict(kind="accept", view=1, at=1, sigma=[1, 2])
    try:
        W.view(silent=W.C)
    except Halt:
        return W.refused[-1][1:] == ("notarize", "hashes of a record")


def for_one(W):
    """The cheater posts another hash to each party, and hands each leader a row that passes there only."""
    W.open(count=0)
    W.stock = {k: W.deal(k, 0, 9, fake=lambda a, j, i: [W.seed_hash(a, j, 1, i)] * 2) for k in (0, 1)}
    S, n, lost = W.until(lambda r: "at" in r)["sigma"], W.u, 0
    for _ in range(3):
        L = W.H[(W.u + 1) % 3]
        W.shows[n] = W.shows[n] | dict(sigma=through({L: ev(S, L), 4: L}))
        try:
            W.view(silent=W.C)
        except Halt:
            W.skip(W.u, W.H)
            lost += W.refused[-1][1:] == ("notarize", "hashes of a record")
    return lost == 3


def relist(W, how):
    """An opened attempt is listed again."""
    W.open().view()
    s = W.stock
    if how == "undefined":
        W.view(W.block(2, 0, s[0]))
        W.half(W.block(3, 0, s[1]))
    elif how == "lane":
        W.half(W.block(2, 0, s[1], lane=1))
    elif how == "epoch":
        W.epoch()
        W.half(W.block(1, 0, s[1]))
    elif how == "empty":
        W.view(), W.view(W.block(3, 0)), W.view()
        W.half(W.block(5, 0, s[1]))
    else:
        W.view()
        st, old = W.p[1].start(3, W.p[1].chain(1)), [(s[1], k) for k in range(3)]
        W.half(W.block(3, 0, old) if how == "start" else W.block(3, st, old, places=[0, 1, 2] if how == "places" else None))
    return W.falls()


def record(W, how, **kw):
    """A record of an accept that frees opened attempts. The view opened two positions or more."""
    W.open(count=0)
    fake = (lambda a, j, i: [W.seed_hash(a, j, b, 5) for b in (0, 1)]) if how == "planted" else None
    W.stock = {k: W.deal(k, 0, 12, fake=fake) for k in (0, 1)}
    x = W.stage(lambda W, atts: (atts[0], 0) in W.sig_ and ((atts[-1], 1) in W.sig_ if how == "zero" else (atts[1], 1) in W.sig_ if how == "attempt" else (atts[1], 0) in W.sig_ or (atts[1], 1) in W.sig_), 10)
    W.rest(x, hide=True, r=3)
    atts, n = x["atts"], x["u"][1]
    r = dict(kind="accept", view=n, at=1, sigma=[5, 0])
    r |= dict(zero=lambda: dict(at=0, sigma=W.sig_[atts[-1], 1]), attempt=lambda: dict(att=atts[1], sigma=W.sig_[atts[1], 1]), bit=lambda: dict(sigma=W.sig_[atts[0], 0]),
              handed=lambda: dict(hashes={j: [W.seed_hash(atts[0], j, 1, 5)] * 2 for j in W.d.all})).get(how, dict)()
    W.view(W.block(n + 1, records=[r]))
    st = x["b"]["start"] + r["at"]
    W.half(W.block(n + 2, st, atts[0][0]))
    return W.falls()


def lacks(W):
    """Party 1 restarts and party 3 gets the batch late, so that neither keeps a hash when a false record comes. The view opened two positions or more."""
    W.open(count=0)
    dg = W.deal(1, 0, 12, to=(1, 2, 4), hashes=(1, 2, 4))
    for st in (0, 3, 6):
        n = W.u + 1
        if must(W.view(W.block(n, st, dg), hide=True, r=2)).get("at") != 1:
            W.p[1].restart()
            W.view(W.block(n + 1, records=[dict(kind="accept", view=n, at=1, sigma=[5, 0])]), silent=(2,))
            must(W.p[3].take_batch(**W.msgs[dg][3])), [W.garble((dg, k)) for k in range(12)]
            W.half(W.block(n + 2, st + 1, dg))
            return W.falls()
        W.view(W.block(n + 1, records=[W.shows[n]]))


def second_record(W):
    """An accept is kept back, the next list opens, and a later block records the accept."""
    W.open(count=12)
    x = W.stage(lambda W, atts: (atts[0], 1) in W.sig_ or (atts[1], 1) in W.sig_, 4)
    W.rest(x, hide=True)
    late, n = W.accept, x["u"][1]
    W.view(), W.view(hide=True)
    W.view(W.block(n + 3, records=[late, W.shows[n + 2]]))
    W.half(W.block(n + 4, x["b"]["start"] + late["at"] + W.d.K, x["atts"][0][0]))
    return W.falls()


def gap(W):
    """Two honest parties miss one finalization, read its view as left out, and get it later."""
    W.open(count=15)
    x = W.stage(lambda W, atts: (atts[0], 1) in W.sig_ or (atts[1], 1) in W.sig_, 4)
    u, b, n = x["u"], x["b"], x["u"][1]
    W.deliver(u, W.second_votes(u, W.C) | x["votes"], W.d.all)
    res, fin = W.p[3].assemble(view=u), W.p[3].open_token(view=u)
    W.finalized(b, fin, (3, 4))
    W.tip, W.shows[n] = (n, fin["prop"][3]), dict(kind="accept", view=n, at=res["at"], sigma=res["sigma"])
    W.view(), W.view(W.block(n + 2, b["start"] + W.d.K, x["atts"][0][0])), W.finalized(b, fin)
    return W.on(4)


def late_clean(W):
    """True marks of a clean skip come after the first block above the view."""
    W.open(clean=True, count=9)
    marks, W.u = [x[:2] for x in W.skip(1, W.H, True)], 1
    W.view(), W.view(hide=True)
    W.view(W.block(4, records=[dict(kind="clean", view=1, sigs=marks), W.shows[3]]))
    W.half(W.block(5, 3, W.stock[1]))
    return W.falls()


def branch(W):
    """A list on the record of a block that is not final. Both views are skipped, and a final block records the accept."""
    W.open(count=12)
    x = W.stage(lambda W, atts: (atts[0], 1) in W.sig_, 6)
    W.rest(x)
    n, s, dg, tip = x["u"][1], x["b"]["start"], x["atts"][0][0], W.tip
    b = W.block(n + 1, records=[dict(kind="none", view=n)])
    c = W.notarized(b, W.H)
    W.give(b, c, W.d.all)
    W.notarized(W.block(n + 2, s + 3, dg, parent=(n + 1, c["prop"][3])), W.H)
    W.skip(n + 1, W.H), W.skip(n + 2, W.H)
    W.u = n + 2
    W.view(W.block(n + 3, records=[W.accept]))
    W.notarized(W.block(n + 4, s + 4, dg), W.H)
    return W.two_salts()


def again(W):
    """The last block of an epoch opens in private and is proposed again."""
    W.open(last=1)
    b = W.block(1, 0, W.stock[1])
    W.give(b, W.notarized(b, W.H), W.d.all), W.second_votes((1, 1), (1, 2))
    W.give(b, W.notarized(b, W.H, 2, 1), W.d.all), W.second_votes((1, 2), W.H)
    return W.falls()


def picks(W, how):
    """The leader reads the challenges of two blocks of one view and takes one."""
    W.open()
    b1, b2 = (W.block(1, 0, W.stock[1], body=bytes([k])) for k in (1, 2))
    if how == "twice":
        c = [W.notarized(b, W.H) for b in (b1, b2)]
        return W.give(b2, c[1], W.H) and W.second_votes((1, 1), W.H) and W.answered((1, 1), (W.stock[1], 0), W.challenge(c[1]["prop"], c[1]["phi"], (W.stock[1], 0))[2])
    v = W.first_votes(b1, (1, 4)) | W.first_votes(b2, (2,))
    ct = W.challenge(W.proposal(b2, (1, 1)), at({i: x["row"] for i, x in v.items()}, 0), (W.stock[1], 0))[2]
    W.give(b2, W.notarized(b2, (2, 3)), W.H), W.second_votes((1, 1), W.H)
    return W.answered((1, 1), (W.stock[1], 0), ct)


def clean(W, how):
    """A view whose first lock is full counts as a clean skip, and its attempts are listed again."""
    W.open(clean=True)
    n, dg, mark = 1, W.stock[1], lambda who, c=True: [must(W.p[i].nullify(view=(1, 1), clean=c))[:2] for i in who]
    if how in ("after", "restart"):
        marks = mark((1, 2, 4))
        how == "restart" and [W.p[i].restart() for i in (1, 2)]
    if how in ("other", "epoch"):      # view 1 is a true clean skip, and its marks serve again for view 3, or for view 1 of the next epoch
        marks, W.u = [x[:2] for x in W.skip(1, (1, 2), True)], 1
        W.view(W.block(2, records=[dict(kind="clean", view=1, sigs=marks)]))
        n, dg = (3, dg) if how == "other" else (W.epoch() or 1, W.deal(1, 0, 3))
    W.notarized(W.block(n, 0, dg), (1, 2))
    marks = dict(plain=lambda: mark((1, 2), False) + mark((4,)), before=lambda: mark((1, 2, 4)), few=lambda: mark((3, 4)), repeat=lambda: mark((4,)) * 3).get(how, lambda: marks)()
    W.skip(n, (1, 2))
    W.u = n
    W.view(W.block(n + 1, records=[dict(kind="clean", view=n, sigs=marks)]))
    W.notarized(W.block(n + 2, 0, dg), W.H)
    return W.two_salts()
