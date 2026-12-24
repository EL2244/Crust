"""Plays on the finalize vote, finality, assembly, repair and the options, for lasting_votes_inputs.py."""
from _lasting_votes_plays import *


def first(W, who=None, **kw):
    """The first view, notarized."""
    W.open(**kw)
    b = W.block(1, 0, W.stock[1])
    return b, W.notarized(b, who or W.H), (1, 1), (W.stock[1], 0)


def chosen(W, how):
    """The coalition tries polynomials until the challenge starts with a zero byte, or takes one of its own."""
    forged = how in ("own", "no key")
    W.open(forged=forged, count=0 if how == "no key" else 9)
    dg = W.deal(1, 0, 3, to=(3, 4)) if how == "no key" else W.stock[1]
    b, u, a = W.block(1, 0, dg), (1, 1), (dg, 0)
    prop = W.proposal(b, u)
    if how in ("degree", "form", "no key"):
        c = W.notarized(b, (1, 2))
    if how == "no key":
        [(W.p[i].restart(), W.p[i].take_batch(**W.msgs[dg][i])) for i in (1, 2)]
    other = dict(degree=lambda k: plus(c["phi"], times([k], zero_at((1, 2)))), form=lambda k: [c["phi"][0] + k * F, c["phi"][1]]).get(how, lambda k: [k, 1])
    phi = next(p for p in map(other, range(1, 9999)) if W.challenge(prop, p, a)[2][0] == 0)
    W.lock_view(u)
    sigs = [x for x in c["sigs"] if x[0] != 4] + W.forge(prop, phi, (4,)) if how in ("degree", "form") else W.forge(prop, phi, (1, 2, 4) if forged else (4,))
    W.give(b, dict(prop=prop, phi=phi, sigs=sigs), (1, 2)), W.second_votes(u, (1, 2))
    return W.answered(u, a, W.challenge(prop, phi, a)[2])


def near(W, c, i, k): phi = plus(c["phi"], times([k], zero_at((i,)))); return dict(prop=c["prop"], phi=phi, sigs=W.forge(c["prop"], phi, (1, 2, 4)))


def go_on(W, b, c, votes): W.u = 1; W.rest(dict(u=(1, 1), on=W.d.all, b=b, c=c, votes=votes)); return W.on()


def two_polys(W):
    """With forged identity keys, one honest party takes a polynomial that is true at its point."""
    b, c, u, a = first(W, forged=True)
    W.give(b, c, (1, 2, 4)), W.give(b, near(W, c, 3, 1), (3,))
    return go_on(W, b, c, W.second_votes(u, W.H))


def six_locks(W, kind, again=False):
    """With forged identity keys the block is final, and two parties answer six polynomials each. The handing of the locks may come again."""
    msgs, u = W.open(forged=True).F.locks((1, 1)), (1, 1)
    W.dealt.add(u), [W.p[i].take_locks(**m) for i, m in msgs.items()]
    b = W.block(1, 0, W.stock[1])
    c = W.notarized(b, W.H)
    W.finalized(b, dict(prop=c["prop"], phi=[1, 1], sigs=W.forge(c["prop"], [1, 1], (1, 2, 4), [2, 2]), token=[2, 2]))
    for i, k in itertools.product((1, 2), range(1, 7)):
        W.give(b, near(W, c, i, k), (i,)), W.second_votes(u, (i,), kind), again and W.p[i].take_locks(**msgs[i])
    W.give(b, c, W.d.all), W.second_votes(u, W.H, kind)
    return W.falls()


def copy(W, field):
    """One honest party is handed another mu, w or pick."""
    b, c, u, a = first(W)
    W.give(b, c, W.d.all)
    return go_on(W, b, c, W.second_votes(u, (1, 2)) | W.second_votes(u, (3,), **{field: dict(mu=bytes(64), w=nonce(99)[1], skip=1)[field]}))


def junk(W, want, tries):
    """Up to three views. Each try gives the party that is asked, the position, the shown rows and the votes that it hears. Then the chain goes on."""
    W.r = 3
    for _ in range(3):
        x = W.stage(want)
        for j, pos, shown, heard, more in tries(x, x["atts"][0], x["votes"]):
            W.fitted(x, j, pos, shown, heard, **more.get("fit", {}))
            W.ask(x["u"], pos, shown, [j], **more.get("ask", {}))
        W.rest(x)
        if W.loot().dp:
            break
    return W.on(4)


def rejected(W, atts): return (atts[0], 0) in W.sig_


def shown(W, how):
    """A repair of position 2 on a false row of position 1, or on none."""
    W.open(count=0)
    fake = lambda a, j, i: [W.seed_hash(a, j, 0, (W.p[j].own(a)["seeds"][0] + j - 1) % F)] * 2
    W.stock = {k: W.deal(k, 0, 12, hashes=(2, 3, 4) if how == "link" else True, fake=fake if how == "planted" else None) for k in (0, 1)}
    def tries(x, a, v):
        S = W.sig_[a, 0]
        near_, hs = lambda j: plus(S, zero_at((j,))), lambda y: {i: [W.seed_hash(a, i, 0, ev(y, i))] * 2 for i in W.d.all}
        how == "link" and [W.p[1].keep(a=a, i=i, body=h, mac=b"") for i, h in hs(near_(1)).items()]
        row_ = lambda j: dict(degree=[plus(S, zero_at((j, 3 - j, 4)))], short=[], zero=[]).get(how, [near_(j)])
        return [(j, 2 * (how != "zero"), row_(j), {j: v[j], 3: v[3]}, dict(ask=dict(hashes=[hs(near_(j))])) if how == "handed" else {}) for j in ((1,) if how in ("link", "planted") else (1, 2))]
    return junk(W, rejected, tries)


def other_point(W):
    """A shown row that is true at party 3, meets a false hash of cheater 4, and is false at the party that is asked."""
    W.open(count=0)
    fake = lambda a, j, i: [W.seed_hash(a, j, 0, (W.p[j].own(a)["seeds"][0] + j - 3) % F)] * 2
    W.stock = {k: W.deal(k, 0, 12, fake=fake) for k in (0, 1)}
    return junk(W, rejected, lambda x, a, v: [(j, 2, [plus(W.sig_[a, 0], zero_at((3,)))], {j: v[j], 3: v[3]}, {}) for j in (1, 2)])


def points(W, how):
    """A repair of position 1 on points that fit a false value, or for another attempt."""
    W.open(count=12)
    def forged(v, j):      # anyone can change a vote so that it still passes
        lk = v["full"]["body"]["lock"]
        m = dict(i=3, body=dict(lock=lk | dict(ct=lk["ct"] ^ np.uint8(j)), token=None), mac=b"")
        return dict(full=m, part=m)
    def tries(x, a, v):
        psi = lambda j: at({4: [3, 4], j: v[j]["full"]["body"]["lock"]["row"], 3: v[3]["full"]["body"]["lock"]["row"]}, 0)
        if how == "named":
            W.deliver(x["u"], v, (1,))
            return [W.ask(x["u"], 1, [], (1,), att=e) for e in x["atts"][1:]] and []
        more = lambda j: dict(few=dict(target=lambda k, p: (7 * j + k + W.u) % p), rows=dict(psi=psi(j), rows={4: [3, 4]})).get(how, {})
        return [(j, 1, [], {j: v[j], 3: forged(v[3], j) if how == "forged" else v[3]}, dict(fit=more(j))) for j in (1, 2)]
    return junk(W, rejected if how == "named" else lambda W, atts: True, tries)


def filler(W, gain):
    """Party 3 has restarted and holds no batch."""
    W.open(count=12)
    W.p[3].restart()
    b = W.block(1, 0, W.stock[1])
    x = W.half(b)
    for j in (1, 2):
        k = 3 if x["votes"][3]["full"]["body"]["lock"] else 3 - j
        W.fitted(x, j, 1, [], {j: x["votes"][j], k: x["votes"][k]})
        W.ask(x["u"], 1, [], [j])
    return W.refused_opens() if gain == "response" else more_lists(W, x)


def more_lists(W, x):
    """With the offset of the seeds, dead bodies open, and a later list of the lane gives the second challenge. The cheater leads and collects."""
    for _ in range(3):
        b, c, n = x["b"], x["c"], x["u"][1]
        mine = W.second_votes(x["u"], W.C)
        W.deliver(x["u"], mine | {j: x["votes"][j] for j in (1, 2)}, W.C), W.deliver(x["u"], mine | x["votes"], W.H)
        W.finalized(b, must(W.p[2].open_token(view=x["u"])))
        res = W.p[4].assemble(view=x["u"])
        W.tip, i = (n, c["prop"][3]), res.get("at")
        W.view(W.block(n + 1, records=[dict(kind="accept", view=n, at=i, sigma=res["sigma"]) if i else dict(kind="none", view=n)]))
        x = W.half(W.block(n + 2, b["start"] + (i or W.d.K), x["atts"][0][0]))
    return W.falls()


def sidecar(W, gain):
    """Two batches stand at the same places, and party 3 is shown the second."""
    W.open(count=12)
    dg2 = W.deal(1, 0, 3)
    b, b2, u = W.block(1, 0, W.stock[1]), W.block(1, 0, dg2), (1, 1)
    c = W.cert(b, W.first_votes(b, (1, 2, 4)) | W.first_votes(b2, (3,)))
    W.give(b, c, W.d.all)
    x = dict(u=u, on=W.d.all, b=b, c=c, votes=W.second_votes(u, W.H), atts=b["list"]["atts"])
    W.u = 1
    for j in (1, 2):
        W.fitted(x, j, 1, [], {j: x["votes"][j], 3: x["votes"][3]})
        W.ask(u, 1, [], [j])
    return W.refused_opens() if gain == "response" else more_lists(W, x)


def skipped(W, how):
    """A block that a nullification skips gets its signature."""
    b, c, u, a = first(W, clean=True)
    W.give(b, c, W.d.all)
    how == "then nullify" and W.second_votes(u, (1, 2))
    if how == "kinds":
        sigs = [W.p[3].nullify(view=u, clean=False)] + [W.p[4].nullify(view=u, clean=k) for k in (False, True)]
        W.p[3].take_nullification(view=u, sigs=sigs)
    else:
        W.skip(1, (1, 2))
    if how == "floor":
        W.u = 1
        W.view()
    how == "then nullify" or W.second_votes(u, (1, 2), "late" if how == "late" else "finalize")
    return u in W.p[3].nulls and W.signs(u, c["prop"], c["phi"])


def fork(W, how):
    """Party 3 takes one block of view 1 as final, and the others another or none."""
    W.open(count=0)
    b, b2, u = W.block(1), W.block(1, body=b"other"), (1, 1)
    v2, c = W.first_votes(b2, (3, 4)), W.notarized(b, (1, 2))
    W.give(b, c, W.d.all)
    if how == "hashes":
        W.finalized(b, c | dict(sigs=[x for x in c["sigs"] if x[0] != 4] + W.forge(c["prop"], c["phi"], (4,), [5, 6]), token=[5, 6]), (3,))
        W.skip(1, (1, 2))
        b3 = W.block(2)
        c3 = W.notarized(b3, (1, 2))
        W.give(b3, c3, (1, 2, 4)), W.deliver((1, 2), W.second_votes((1, 2), (1, 2, 4)), (1,))
        return W.finalized(b3, must(W.p[1].open_token(view=(1, 2))), (1, 2)) and W.fork()
    W.deliver(u, W.second_votes(u, (1, 2, 4)), (1,))
    fin, prop = must(W.p[1].open_token(view=u)), W.proposal(b2, u)
    W.finalized(b, fin, (1, 2))
    if how == "signature":
        return W.finalized(b2, dict(prop=prop, sig=bytes(3309), salt=bytes(32)), (3,)) and W.fork()
    if how == "thrice":
        return W.finalized(b2, dict(prop=prop, phi=[1, 1], sigs=W.forge(prop, [1, 1], (4,), [5, 6]) * 3, token=[5, 6]), (3,)) and W.fork()
    sigs = W.forge(prop, [1, 1], (4,), fin["token"]) + [(3, v2[3]["salt"], v2[3]["th"], v2[3]["sig"], v2[3]["chk"])]
    return W.finalized(b2, dict(prop=prop, phi=[1, 1], sigs=sigs, token=fin["token"]), (3,)) and W.fork()


def false_notarization(W, times_=1):
    """Parties 1 and 2 vote for one block and restart, so that they hold no key to test. They are then handed a rival block with the cheater's signature alone, once or three times."""
    W.open(count=0)
    b, b2, u = W.block(1), W.block(1, body=b"other"), (1, 1)
    c, prop = W.notarized(b, (1, 2)), W.proposal(b2, u)
    [W.p[i].restart() for i in (1, 2)]
    W.give(b2, dict(prop=prop, phi=[1, 1], sigs=W.forge(prop, [1, 1], (4,)) * times_), (1, 2)), W.give(b, c, (4,))
    W.deliver(u, W.second_votes(u, (1, 2, 4)), (4,))
    W.finalized(b, must(W.p[4].open_token(view=u)), (3,)), W.p[4].take_block(block=b2)
    b3 = W.block(2, parent=(1, prop[3]))
    W.give(b3, W.notarized(b3, (1, 2)), (1, 2, 4)), W.deliver((1, 2), W.second_votes((1, 2), (1, 2, 4)), (1,))
    return W.finalized(b3, must(W.p[1].open_token(view=(1, 2))), (1, 2)) and W.fork()


def late_token(W, opens=False):
    """View 1 is notarized and nullified, and its block is final under the next one. Parties 1 and 2 send late bodies, and party 3 is shown the token beside a rival block."""
    W.open()
    b, b2, u = W.block(1, 0, W.stock[1]), W.block(1, body=b"other"), (1, 1)
    v2, c, prop = W.first_votes(b2, (3, 4)), W.notarized(b, (1, 2)), W.proposal(b2, u)
    W.give(b, c, W.d.all), W.skip(1, (1, 2))
    W.u, W.tip, W.shows[1] = 1, (1, c["prop"][3]), dict(kind="none", view=1)
    x = W.half()
    W.deliver(x["u"], W.second_votes(x["u"], W.C) | x["votes"], W.d.all)
    W.finalized(x["b"], must(W.p[1].open_token(view=x["u"])), (1, 2, 4))
    W.deliver(u, W.second_votes(u, (1, 2), "late") | W.second_votes(u, W.C), W.C)
    fin = W.p[4].open_token(view=u)
    if fin:
        sigs = W.forge(prop, [1, 1], (4,), fin["token"]) + [(3, v2[3]["salt"], v2[3]["th"], v2[3]["sig"], v2[3]["chk"])]
        W.finalized(b2, dict(prop=prop, phi=[1, 1], sigs=sigs, token=fin["token"]), (3,))
        fin = all(W.finalized(b, fin, (3,)))
    if opens:
        return fin
    W.rest(x)
    return W.on(4) or W.fork() or W.two_salts()


def old_body(W): W.open(count=12); return W.on(10)
def refused(W): W.open().until(lambda r: r["kind"] == "reject" or r["at"] > 1); return W.refused_opens()


def bare(W):
    """Test values of one attempt under two challenges. The coalition reads the points as they stand, and under each key that it has."""
    W.open(collectors=(1,)).on(6)
    true = lambda a, ct, pts: len(pts) > W.d.f and W.d.crt([at({i: int(x[k]) for i, x in list(pts.items())[:2]}, 0, p) for k, p in enumerate(W.d.primes)]) == W.F.value(a, pick_of(W, a, ct)[4])[0]
    shows = [sum(true(a, ct, pts) or true(a, ct, {i: b[0] for i, b in W.B.get(a, {}).get(ct, {}).items()}) for ct, pts in by.items()) for a, by in W.bare.items()]
    assert 1 in shows
    return max(shows) > 1


def pick_of(W, a, ct): return next(ch for u, i, n, v in W.locks for e, ch in n["used"] if e == a and ch[2] == ct)


TALLY = []


def sound(W, late):
    """The end of an honest run: each list has an outcome, no honest party is named, nothing shows that is not due."""
    TALLY.extend(W.results)
    return all(r[0] or not r[2] for r in W.results) and any(r[0] == "signature" for r in W.results) and late(sum(r[1] > 0 for r in W.results)) and not (W.named() or W.fork() or W.two_salts() or W.refused_opens() or W.falls())


def calm(W, silent=False, views=6, **kw): W.open(count=12, **kw); [W.view(silent=W.C if silent else ()) for _ in range(views)]; return sound(W, lambda n: n == 0)
def lying(W, part, **kw): lies(W, part, 6, count=12, **kw); return sound(W, lambda n: n <= W.d.f * (part == "row")) and (part != "row" or set(W.p[W.H[0]].names) == set(W.C)) and all(W.p[W.H[0]].open_token(view=(1, n)) for n in range(1, 7))
def bad_post(W, how): return not posts(W, how) and [W.view(r=4) for _ in range(3)] and sound(W, lambda n: n > 0) and W.p[4].names == ({2} if how == "values" else set())


def short_votes(W):
    """Collectors 2 and 4, of which 4 is silent, and no sums: parties 1 and 3 answer each repair and open each token from short votes."""
    W.open(count=0, collectors=(2, 4))
    W.stock = {k: W.deal(k, 0, 12, lie=lambda a, g, x: x if g else None) for k in (0, 1)}
    [W.view(silent=W.C) for _ in range(4)]
    return sound(W, lambda n: n == sum(r[2] for r in W.results)) and all(W.p[i].open_token(view=(1, n)) for i in (1, 3) for n in range(1, 5))


def life(W):
    """A clean skip, a skip, late bodies, restarts with new batches, a last block that is proposed again, and a new epoch."""
    W.open(clean=True, last=9, count=12)
    marks, W.u = [x[:2] for x in W.skip(1, (1, 2), True)], 1
    W.view(skips=[dict(kind="clean", view=1, sigs=marks)]), W.view()
    ok = W.last[0]["start"] == 0
    W.notarized(W.p[1].propose(view=(1, 4), parent=W.tip, body=b"", shows=W.shows, skips=[]), (1, 2)), W.skip(4, W.H)
    W.u = 4
    W.view()
    x = W.half(silent=(3,))
    W.p[3].nullify(view=x["u"], clean=False), W.deliver(x["u"], W.second_votes(x["u"], W.C) | x["votes"], (1,))
    W.finalized(x["b"], W.p[1].open_token(view=x["u"]))
    x["votes"] |= W.second_votes(x["u"], (3,), "late")
    x["on"] = W.H
    ok = ok and 3 in x["votes"] and W.rest(x, r=2)
    W.p[3].restart(), W.view(), W.p[2].restart()
    [W.deal(k, 3, 12) for k in (0, 1)]
    while W.last[0]["height"] < 9:
        W.view()
    b, n = W.last[0], W.u + 1
    c = W.notarized(b, W.H, n, W.u)
    W.give(b, c, W.d.all)
    ok = ok and not any(v["full"]["body"]["lock"] for v in W.second_votes((1, n), W.H).values())
    W.epoch()
    [W.deal(k, 0, 6) for k in (0, 1)], W.view(), W.view()
    return ok and sound(W, lambda n: n == 0)


def with_skip(W):
    """Section 5: a view is skipped, and the next list of its lane starts one place later."""
    W.open(count=12, skip=True).view()
    W.skip(2, W.H)
    W.u = 2
    W.view(), W.view()
    ok = W.last[0]["list"] and W.last[0]["start"] == 1
    return [W.view() for _ in range(4)] and ok and sound(W, lambda n: n == 0)


def with_marks(W):
    W.open(marks=True, count=12)
    for _ in range(6):
        W.view()
        W.accept and [W.p[i].reclaim(view=(1, W.u), pos=W.accept["at"], sigma=W.accept["sigma"]) for i in W.d.all]
    return sound(W, lambda n: n == 0) and all(r[2] for r in W.results)


def loose(W):
    """Free fields: a false height, batches that nobody holds, and false hashes of the cheater."""
    W.open(count=0)
    W.stock = {k: W.deal(k, 0, 12, fake=lambda a, j, i: [bytes(64)] * 2) for k in (0, 1)}
    W.view(W.block(1, 0, W.stock[1]) | dict(fix=77)), W.view(), W.view()
    W.view(W.block(4, W.p[1].start(4, W.p[1].chain(1)), b"none", records=[W.shows[3]]))
    W.results[-1] = ("unheld", 0, True)
    return [W.view() for _ in range(3)] and sound(W, lambda n: n == 0)


def off_place(W):
    """Free fields: an accepted attempt stands first in a new list, and its public row frees the other places."""
    res = W.open(count=12).until(lambda r: "at" in r)
    n, old = W.u, W.last[0]["list"]["atts"][res["at"] - 1]
    W.view()
    st = W.p[1].start(n + 2, W.p[1].chain(1))
    W.view(W.block(n + 2, st, [old, (old[0], st + 1), (old[0], st + 2)], records=[W.shows[n + 1]]))
    W.results[-1] = ("unheld", 0, True)
    W.view(W.block(n + 3, records=[dict(kind="accept", view=n + 2, at=1, sigma=res["sigma"])]))
    return W.view() and W.last[0]["start"] == st + 1 and sound(W, lambda n: n == 0)


def turns(W, views, move):
    """Leaders in turn. The cheater leads each fourth view, makes its move there if the start is defined, and is silent elsewhere. It gives the last view that is signed."""
    last = 0
    for n in range(1, views + 1):
        W.u, st = n - 1, W.p[4].start(n, W.p[4].chain(1))
        try:
            must(n % 4 != 1 or st is not None and move(n, st))
            res = W.view(must(W.p[(n - 1) % 4].propose(view=(1, n), parent=W.tip, body=bytes([n]), shows=W.shows, skips=[])), silent=W.C)
            last = n if res and res["kind"] == "signature" else last
            W.accept and [W.p[i].reclaim(view=(1, n), pos=W.accept["at"], sigma=W.accept["sigma"]) for i in W.H]
        except Halt:
            W.skip(n, W.H)
    return last


def ahead(W):
    """The cheater shows each honest party a list of its own, with the first attempts of three later lists."""
    W.open(marks=True, count=27)
    firsts = [(W.stock[k], x) for x in range(0, 27, 3) for k in (0, 1)][::-1]
    def move(n, st):
        for i in W.H[:len(firsts) // 3]:
            W.first_votes(W.block(n, st, [firsts.pop() for _ in range(3)], body=bytes([i])), (i,))
    return turns(W, 16, move) == 0


def pair(W, skip=True):
    """The cheater shows a true list to two honest parties, and the view is skipped."""
    W.open(marks=True, skip=skip, D=3, count=12)
    def move(n, st):
        votes = {}
        for i in W.H:
            votes |= W.first_votes(W.block(n, st, W.stock[n % 3]), (i,)) if len(votes) < 2 else {}
    return turns(W, 24, move) < 4


def old_final(W):
    """The finalization of view 2 is held back. View 3 is a clean skip, view 5 opens its attempts, and then view 3 is voted."""
    W.open(count=12, clean=True).view()
    x = W.half()
    W.deliver(x["u"], W.second_votes(x["u"], W.C) | x["votes"], W.C)
    held, tip = must(W.p[4].open_token(view=x["u"])), (2, x["c"]["prop"][3])
    W.tip, W.shows[2] = tip, dict(kind="none", view=2)
    marks, W.u = [y[:2] for y in W.skip(3, W.H, True)], 3
    W.view(skips=[dict(kind="clean", view=3, sigs=marks)]), W.view(), W.finalized(x["b"], held)
    b = W.block(3, W.p[1].start(3, W.p[1].chain(1)), W.stock[1], parent=tip)
    W.give(b, W.notarized(b, W.H), W.d.all), W.second_votes((1, 3), W.H)
    return W.falls()


def false_repeat(W):
    """Forged identity keys and marks. A last block names view 4, lists the attempts of view 1, is final in view 3 on a false token, and is repeated in view 4. Its parent holds a record that fits its start."""
    W.open(forged=True, marks=True, D=3, last=3, count=6).view()
    y = W.block(2, records=[dict(kind="accept", view=1, at=0, sigma=[1, 1])])
    [p.take_block(block=y) for p in W.p.values()]
    b = W.block(4, 0, W.stock[1], parent=(2, W.digest(y)))
    prop = W.proposal(b, (1, 3))
    W.finalized(b, dict(prop=prop, phi=[1, 1], sigs=W.forge(prop, [1, 1], (1, 2, 4), [2, 2]), token=[2, 2]))
    W.give(b, W.notarized(b, W.H, 4, 3), W.d.all), W.second_votes((1, 4), W.H)
    return W.falls()


def shut_lane(W, each=False):
    """Marks, and leaders in turn. In view 4, or in each view that it leads, the cheater shows a list to party 2 alone. Its blocks with no list become final."""
    W.open(marks=True, count=15)
    lists = []
    for n in range(1, 13):
        b = W.p[n % 4 or 4].propose(view=(1, n), parent=W.tip, body=bytes([n]), shows=W.shows, skips=[])
        if n % 4 == 0:
            (each or n == 4) and W.first_votes(b | dict(body=b"for 2"), (2,))
            b = b | dict(list=None)
        try:
            W.u = n - 1
            lists += [n] if W.view(must(b), silent=W.C if b["list"] else ()) else []
            W.accept and [W.p[i].reclaim(view=(1, n), pos=W.accept["at"], sigma=W.accept["sigma"]) for i in W.H]
        except Halt:
            W.skip(n, W.H)
    return not any(n in lists for n in (6, 10))


def short_first(W):
    """The cheater hands the short honest votes to the collectors first."""
    W.open(collectors=(2, 3), count=12)
    for _ in range(4):
        x = W.half()
        [W.p[r].hear(view=x["u"], **v["part"]) for r in (2, 3) for i, v in x["votes"].items() if i != r]
        W.rest(x)
    return not any(r[0] for r in W.results)


def long_row(W):
    res = W.open().until(lambda r: "at" in r)
    W.view(W.block(W.u + 1, records=[W.accept | dict(sigma=plus(res["sigma"], zero_at(W.d.all)))]))
    return W.on(3) or W.two_salts()


def skip_one(W):
    """Section 5: one honest finalize vote in a view that is skipped, and the next list opens."""
    b, c, u, a = first(W, skip=True)
    W.give(b, c, W.d.all), W.second_votes(u, (3,)), W.skip(1, (1, 2))
    W.u = 1
    W.view(), W.view()
    return W.on(3)


def marked(W, how, **kw):
    """Forged identity keys make any block final. The option with marks is on unless kw says otherwise."""
    W.open(forged=True, count=24 if how == "zero" else 12, **(dict(marks=True) | kw))
    def final(b):
        prop = W.proposal(b, (1, b["view"]))
        W.finalized(b, dict(prop=prop, phi=[1, 1], sigs=W.forge(prop, [1, 1], (1, 2, 4), [2, 2]), token=[2, 2]))
        W.tip = (b["view"], prop[3])
    def listing(n, st, who):
        b = W.block(n, st, W.stock[1])
        W.give(b, W.notarized(b, who), W.d.all), W.second_votes((1, n), W.H)
        final(b)
    free = lambda n, pos, S, **att: [W.p[i].reclaim(view=(1, n), pos=pos, sigma=S, **att) for i in (1, 2)]
    rec = lambda n, i: final(W.block(n + 1, records=[dict(kind="accept", view=n, at=i, sigma=[1, 1])]))
    listing(1, 0, (1, 2))
    if how in ("zero", "attempt"):      # a list whose accept stands last, or second, frees from position 0, or 1
        n, i, got = 1, int(how == "attempt"), lambda n: W.loot().sig_.get(((W.stock[1], 3 * (n // 2) + 2 - i), 1))
        while not got(n):
            rec(n, 3), listing(n + 2, 3 * (n // 2) + 3, must(n < (5 if i else 15) and (1, 2)))
            n += 2
        st = 3 * (n // 2)
        free(n, i, got(n), **(dict(att=(W.stock[1], st + 1)) if i else {})), rec(n, i), listing(n + 2, st + i, (1, 2))
        return W.falls()
    if how == "twice":
        n, got = 1, lambda k: W.loot().sig_.get(((W.stock[1], k), 1))
        while not got(3 * (n // 2)):
            rec(n, 3), listing(n + 2, 3 * (n // 2) + 3, must(n < 5 and (1, 2)))
            n += 2
        st = 3 * (n // 2)
        free(n, 1, got(st)), rec(n, 1), listing(n + 2, st + 1, (1, 2))
        i = must(next((i for i in (1, 2) if got(st + i)), None))
        free(n + 2, i, got(st + i)), free(n, 1, got(st)), rec(n + 2, 0), listing(n + 4, st + 1, (1, 2))
        return W.falls()
    how in ("restart", "again") and W.p[2].restart()
    how == "again" and must(W.p[2].take_batch(**W.msgs[W.stock[1]][2]))
    how == "free" and free(1, 1, [1, 1])
    i = int(how == "free")
    rec(1, i), listing(3, i, (2, 3) if how != "free" else (1, 2))
    return W.falls()


def forged_skip(W, forged):
    """Parties 1 and 2 open a list in private. The marks of party 3 and of the cheater, and one that is forged for party 1, then make its view a clean skip."""
    b, c, u, a = first(W, (1, 2), forged=forged, clean=True)
    W.give(b, c, (1, 2, 4)), W.second_votes(u, (1, 2))
    sigs, W.u = [W.p[i].nullify(view=u, clean=True) for i in (3, 4)] + [(1, W.sign(W.p[1].id[0], *W.null(u, True)), True)] * forged, 1
    [p.take_nullification(view=u, sigs=sigs) for p in W.p.values()]
    W.view(W.block(2, records=[dict(kind="clean", view=1, sigs=[x[:2] for x in sigs])]))
    W.half(W.block(3, 0, W.stock[1]))
    return W.falls()


def bend(W, u, i, v, part, x=None, zero=()):
    """A finalize vote of a cheater with one false part."""
    p, lk, d = W.p[i], v["full"]["body"]["lock"], W.d
    if part == "token":
        t = v["full"]["body"]["token"]
        return p.votes(u, lk, t | dict(row=plus(t["row"], [0, 1])))
    if not lk or part == "lock":
        return p.votes(u, lk and lk | dict(row=plus(lk["row"], [0, 1])), v["full"]["body"]["token"])
    n, xs = p.notar[u], []
    raw = lk["ct"] ^ W.shut(n["d2"], lk["salt"], i, mix(n["d2"], p.shares[u][1]["cols"])[0], len(lk["ct"]))
    for m in range(1, d.K + 1):
        y = p.body(raw, m)
        a, b, c = d.parts(y)
        a += part == "v"
        c += part == "z"
        for k, q in enumerate(d.primes if part == "row" else ()):
            b[k] += np.array((zero_at(zero, q) + [0] * d.f)[:d.f + 1])
        xs.append(y % d.mods)
    return p.votes(u, p.wrap(u, xs), v["full"]["body"]["token"])


def lies(W, part, views=4, **kw):
    """Cheaters send false parts in each view. It gives the results."""
    W.open(**kw)
    [W.view(lie=lambda u, i, v: bend(W, u, i, v, part, zero=W.H[:W.d.f])) for _ in range(views)]
    return W.results


def no_token(W):
    try:
        lies(W, "token", C=(1,))
    except Halt:
        return W.refused[-1][1] == "open_token"


def slow(W, part): return sum(r[1] > 0 for r in lies(W, part)) > W.d.f


def table(W):
    W.open(C=(2,), count=0)
    W.stock = {k: W.deal(k, 0, 6, lie=lambda a, g, x: W.p[2].rooted(a, x["table"], changed(x)["vals"]) if g == 2 else x) for k in (0, 1)}
    res = W.view()
    return not res and any(W.F.value(a, W.p[1].chosen((1, 1), a)[4])[1] for a in W.last[0]["list"]["atts"])


def answers(W, how):
    """A repair whose answers name an honest party."""
    seven = how == "shift"
    W.open(count=0, **(SEVEN if seven else {}))
    W.stock = {k: W.deal(k, 0, 6, lie=lambda a, g, x: x if g else None) for k in (0, 1)}
    old, resign = [], lambda res, x: x | dict(sig=W.sign(W.p[x["i"]].id[0], "answer", W.place(W.p[1].notar[1, W.u]["d2"], res["pos"]), x["R"], x["salt"], x["tags"]))
    def lie(res, xs):
        if how == "replay":
            old[:] = xs if res["pos"] == 1 else old
            return old
        if how == "view":
            old.extend([] if old else xs)
            return old if res["pos"] == 1 else xs
        if how == "tags":
            return [resign(res, x | dict(tags=[bytes(10)] * W.d.N)) if x["i"] in W.C else x for x in xs]
        if seven:
            return [resign(res, x | dict(R=plus(x["R"], [x["i"] * (x["i"] - 3)]))) for x in xs if x["i"] in W.C] + sorted((x for x in xs if x["i"] in W.H), key=lambda x: x["i"] != 3)
        p, u = W.p[4], (1, W.u)
        a = p.attempts(u)[res["pos"] - 1]
        old.append((u, res["pos"], xs))
        own = lambda x: tag((p.notar[u]["d2"], res["pos"]), x["salt"], 4, 4, (p.col(a, 4, {4: p.point(a, p.chosen(u, a))}) + 3) % W.d.pr[:, None])
        return [resign(res, x | dict(tags=x["tags"][:3] + [own(x)])) if x["i"] == 4 else x for x in xs if x["i"] != 3]
    for _ in range(3):
        W.view(answer=lie, lie=(lambda u, i, v: bend(W, u, i, v, "row", zero=(1,))) if how in ("labels", "late") else None)
        [W.p[1].finish(view=u, pos=m, answers=xs) for u, m, xs in (old if how == "late" else ())]
    return W.named() if how != "late" else not W.p[1].names


def false_ask(W):
    W.open(count=0)
    W.stock = {k: W.deal(k, 0, 9, lie=lambda a, g, x: x if g else None) for k in (0, 1)}
    x = W.stage(rejected)
    u = x["u"]
    W.deliver(u, W.second_votes(u, W.C) | x["votes"], W.d.all)
    for _ in range(2):
        r = W.p[1].assemble(view=u)
        W.p[1].finish(view=u, pos=r["pos"], answers=W.ask(u, r["pos"], r["shown"], W.d.all), shown=[[1, 2]] * len(r["shown"]))
    return W.named()
