"""Plays on Tables A and B for plain_pads_inputs.py. Each gives True if the move worked. Committees have 3 of 4 unless a play says otherwise."""
from _plain_pads_lead import *


def plus(v, by=1): return [a + by for a in v]
def leak(net, g, ps, o=1, T=3): return bool(g.approve(g.desc(o, ps, T)) and g.deals(g.good) is not None) and g.falls()
def gain(g, count): return g.fixed() if count else g.falls()      # the number of sums on the key, or whether all of it shows


class G(Game):
    good = property(lambda g: [j for j, p in g.old.items() if not p.corrupt])


# Table A

def fresh_keys(net):
    """A machine enrols on the keys of its old place, and is read as a new place after the erasure."""
    g = G(net, bad=(3, 4))
    ps = [g.enrol(g.make("a", False, g.old[1]))] + g.cands(bad=(2,))[1:]
    g.move(ps)
    ps[0].read()
    return g.falls()


def told(net, how):
    """An honest candidate is told a false committee, code or number, and is named beside two corrupt ones."""
    g = G(net, bad=(3, 4) if how in ("hash", "lengths") else ())
    ps, K, x = g.cands(bad=(1, 2)), dict(g.K), g.make("x", False)
    if how == "hash":
        K["keys"] = [(g.make("y", True).ek, K["keys"][0][1])] + K["keys"][1:]
        g.enrol(x, K=K, hash=hashK(g.K))
    elif how == "lengths":
        (ek, vk), rest = K["keys"][0], K["keys"][1:]
        g.enrol(x, K=dict(K, keys=[(ek[:31], ek[31:] + vk)] + rest))
    elif how == "K":
        g.enrol(x, K=dict(K, keys=[(g.make("y", True).ek, vk) for _, vk in K["keys"]]))
    else:
        g.enrol(x, **dict(code=dict(code=SMALL[:3] + (114, 21)), number=dict(orders=[2]))[how])
    return leak(net, g, ps[:2] + [x if x.post else ps[2], ps[3]])


def thin(net):
    """The first record comes with a code that opens as many columns in one proof as the blinding bears in all."""
    g = G(net, bad=(3, 4), spec=SMALL[:2] + (12, 112, 21))
    ps = g.ok and g.cands(bad=(1, 2))
    return bool(ps and g.move(ps) and g.move(g.cands(orders=(3,)), 3)) and g.falls()


def other_code(net):
    """A description brings a code that opens as many columns as a row and its blinding have values."""
    g, wide = G(net, bad=(3, 4)), SMALL[:2] + (21, 112, 21)
    g.move(g.cands(bad=(1, 2)))
    ps = g.cands(orders=(3,), code=wide)
    g.approve(g.desc(3, ps, code=wide))
    g.deals()
    return g.falls()


def too_few(net):
    g = G(net, T=5)
    return bool(g.ok) and Hh(rebuild(g.points(), (1, 2, 3, 4))) != Hh(g.key)


def one_secret(net): return G(net, bad=(1,)).falls()


def second_record(net, how):
    """A false dealer comes first with a record of its own. Or a second record for the same places follows a deal: from the true dealer, on a key that the adversary knows, or from a false dealer."""
    g, z = G(net, bad=(3, 4), start=how != "first"), Dealer(net, True)
    known = [val(np.ones(v.x.shape), v.p) for v in g.key]
    if how == "first":
        for j, m in z.deal(g.K, known, g.form, g.spec).items():
            g.old[j].take(**m)
        return not g.hand_out(g.dealer, g.key)
    ps, first = g.cands(), g.src
    g.drop(ps, 1, [1])
    if g.hand_out(g.dealer if how == "again" else z, known):
        g.board = [p.post for p in ps]
    else:
        g.src = first
    g.drop(ps, 1, [1])
    return g.falls()


def false_record(net, stuck=False):
    """All are shown the true name with a record in which the offset of a cheater is moved."""
    def change(m):
        e = [dict(x) for x in m["rec"]["entries"]]
        e[0]["off"] = plus(e[0]["off"])
        return dict(m, rec=dict(m["rec"], entries=e))
    g = G(net, bad=(1,), start=False)
    if not g.hand_out(g.dealer, g.key, change):
        return False
    g.src, g.old[1].lie = g.old[2].disk["hold"]["src"], dict(share=plus(g.old[1].disk["hold"]["share"]))
    new = g.move(g.cands())
    return not new if stuck else bool(new) and g.lost()


def false_source(net):
    """The old places hold the true record. Candidates are first shown the true name with such a record, on which the cheater deals a false share."""
    g = G(net, bad=(1,))
    x, ps, e = g.old[1], g.cands(), [dict(v) for v in g.src["rec"]["entries"]]
    e[0]["off"] = plus(e[0]["off"])
    x.lie = dict(share=plus(x.disk["hold"]["share"]), entry=e[0])
    g.approve(g.desc(1, ps))
    g.deals()
    early = {k: g.wake(p, src=dict(g.src, rec=dict(g.src["rec"], entries=e))) for k, p in enumerate(ps, 1)}
    g.turn(ps)
    g.old.update({k: p for k, p in early.items() if p})
    return g.lost()


def other_key(net):
    """The list shows a signing key of the adversary beside the KEM key of an honest place. If this place refuses, the network holds back the word that the hand-over failed."""
    g = G(net, bad=(3, 4), start=False)
    z = g.make("z", True)
    g.K["keys"][1] = (g.old[2].ek, z.vk)
    g.hand_out(g.dealer, g.key)
    d = g.desc(1, g.cands(bad=(1, 2, 3)))
    g.approve(d, [3, 4])
    g.post(signed(net, z.disk["sk"], dict(kind="approve", j=2, desc=d)))
    g.deals([1])
    return g.falls()


def damaged(net):
    """The link hands a place another share than its entry gives."""
    g = G(net, start=False)
    m = g.dealer.deal(g.K, g.key, g.form, g.spec)[1]
    return bool(g.old[1].take(**dict(m, share=plus(m["share"]))))


def again(net, how, by=(1, 2), count=False):
    """The places are asked to commit again: on the same output of the engine, or under the same identifier after a cut run on a key that the adversary knows."""
    g = G(net, bad=() if how == "nu" else (3, 4), start=False)
    key, g.key = g.key, g.key if how == "nu" else [v.bare() * 0 for v in g.key]
    g.generate(upto=3)
    if how == "nu":
        for _ in range(2):
            g.ident = net.rng.bytes(32)
            g.commit() and g.finish(g.roots, upto=3)
        return g.falls()
    net.show([g.engine.rows[j] for j in (3, 4)])
    g.key = key
    g.generate(g.ident) and g.drop(g.cands(), 1, list(by))
    return gain(g, count)


def overlap(net):
    """Two runs overlap. The second brings in a key that the adversary knows, and ends first."""
    g = G(net, bad=(3, 4), start=False)
    g.generate(upto=3)
    ys, g.key = g.ys, [v.bare() * 0 for v in g.key]
    if not g.generate():
        return g.falls()
    net.show([g.engine.rows[j] for j in (3, 4)])
    ps = g.cands()
    g.drop(ps, 1, [1])
    [p.resume() for p in g.old.values()]
    g.board = ys + [p.post for p in ps]
    g.close()
    g.drop(ps, 1, [1])
    return g.falls()


def lists(net, how):
    """Two lists of roots: one after the other, or one for each honest place; or y(0) under other weights."""
    g = G(net, bad=(3, 4), start=False, zero=how == "zero")
    g.generate(upto=1)
    other = g.roots[:3] + [bytes(32)]
    if how == "split":
        sigs = [p.sign_list(roots=other if j == 2 else g.roots) for j, p in g.old.items()]
        net.show([g.old[j].post_y(sigs=sigs) for j in g.good])
    else:
        g.finish(g.roots, upto=3)
        if how == "twice":
            g.finish(other, upto=3)
        else:
            w = [gamma(code(g.spec), 0, b"", b"", other)]
            g.engine.open({p: p.ask_zero(sigs=g.sigs, weights=w) for p in g.old.values()})
    return g.fixed() > 0


def shifted(g, by):
    """Corrupt places commit to shifted shares."""
    g.generate(upto=1)
    m = len(g.key[0].x)
    for j, d in by.items():
        g.old[j].lie = dict(rows=[glue([v[:m] + d, v[m:]], 0) for v in g.engine.rows[j]], share=[v[:m] + d for v in g.engine.rows[j]])
        g.roots[j - 1] = g.old[j].commit(K=g.K, j=j, rows=g.engine.rows[j], form=g.form, code=g.spec, ident=g.ident)


def false_first(net, how):
    """A cheater commits to a false share after a key generation, and deals it."""
    g = G(net, N=3 if how in ("zero", "told") else 4, bad=(1,), start=False, zero=how == "told")
    shifted(g, {1: 1})
    m = len(g.key[0].x)
    if how == "proof":
        g.old[1].lie["y"] = [v[m:] + v[:m].left(gamma(code(g.spec), 0, hashK(g.K), g.ident, g.roots)) for v in g.engine.rows[1]]
    g.finish(g.roots, upto=3)
    g.board += g.ys[1:] if how == "missing" else g.ys
    if how == "told":
        g.engine.open({p: p.ask_zero(sigs=g.sigs) for p in g.old.values()})
    told = dict(zero=rebuild({y["j"]: y["y"] for y in g.ys}, (1, 2, 3))) if how == "told" else {}
    return g.close(**told) and bool(g.move(g.cands())) and g.lost()


def stolen_y(net):
    """The list shows a root of the adversary at an honest place, with a post of y in its name."""
    g = G(net, bad=(1,), start=False)
    g.generate(upto=1)
    z = g.make("z", True)
    z.ek = g.old[2].ek
    g.roots[1] = z.commit(K=g.K, j=2, rows=[v.bare() * 0 for v in g.engine.rows[2]], form=g.form, code=g.spec, ident=g.ident)
    g.finish(g.roots, upto=3)
    z.sign_list(roots=g.roots)
    g.board += [y for y in [z.post_y(sigs=g.sigs)] + g.ys if y]
    return None not in g.ys and g.close()


def junk_y(net):
    """No place is corrupt, and a changed post of y under a junk signature comes first."""
    g = G(net, start=False)
    g.generate(upto=3)
    g.board += [dict(g.ys[0], y=plus(g.ys[0]["y"]), sig=bytes(32))] + g.ys
    return not g.close()


def split(net):
    """A cheater shows a second post of y to place 3 alone."""
    g = G(net, bad=(4,), start=False)
    g.generate(upto=3)
    g.old[4].lie = dict(y=plus(g.ys[3]["y"]))
    other, g.board = g.old[4].post_y(sigs=g.sigs), list(g.ys)
    [g.post(p.test(view=g.board, shown=g.ys[:3] + [other] if j == 3 else g.ys)) for j, p in g.old.items()]
    [p.end(view=g.board) for p in g.old.values() if "gen" in p.disk]
    return 0 < len(g.points()) < 3


def tested(net, bad):
    g = G(net, bad=bad, start=False)
    g.generate(upto=3)
    g.board = list(g.ys)
    words = [p.test(view=g.board) for p in g.old.values()]
    g.src = g.old[1].disk["hold"]["src"]
    return g, words


def unended(net, how):
    """A cheater says dropped: after the end, or before it and beside a late read, or while holders already act."""
    g, words = tested(net, (4,) if how == "acted" else (3, 4))
    live = how == "acted" and g.approve(g.desc(1, g.cands()), [1, 2, 3]) and read(net, g.src, g.board)["live"]
    g.board += [g.old[4].say(None)] * (how != "after") + words + [g.old[4].say(None)] * (how == "after")
    [g.old[j].end(view=g.board) for j in g.good]
    if how != "before":
        return not g.points() and (how == "after" or bool(live))
    g.old[2].read()
    return g.falls()


def left_out(net, how):
    """A view lacks the word dropped of a cheater, or all words once place 1 has read the end."""
    g, words = tested(net, (4,) if how == "dropped" else ())
    if how == "dropped":
        g.board += [g.old[4].say(None)] + words
        ends = [g.old[1].end(view=g.without(lambda x: x.get("word", 1) is None))] + [g.old[j].end(view=g.board) for j in (2, 3)]
    else:
        g.board += words
        ends = [g.old[1].end(view=g.board)] + [g.old[j].end(view=g.without(lambda x: x["kind"] == "word") + [g.old[j].say(None)]) for j in (2, 3, 4)]
    return "ended" in ends and len(g.points()) < 3


def never_ended(net):
    """Place 2 has said stored and sleeps. It wakes on the output, reads the end and erases, on a view that may lack the words."""
    g, words = tested(net, (3, 4))
    g.board += words
    [g.old[j].end(view=g.board) for j in (1, 3, 4)]
    g.approve(g.desc(1, g.cands()), [1, 3, 4])
    g.deals([1, 3, 4])
    view = g.without(lambda x: x["kind"] == "word")
    g.old[2].end(view=view)
    g.old[2].erase(view=view)
    g.old[2].read()
    return g.falls()


def two_roles(net):
    """A first holder enrols on its own place, claims, and is read as a new place."""
    g = G(net, bad=(3, 4))
    ps = [g.enrol(g.old[1])] + g.cands(bad=(2,))[1:]
    if not ps[0].post:
        return False
    g.approve(g.desc(1, ps))
    g.deals()
    g.wake(ps[0]).read()
    return g.falls()


def both_forms(net):
    """A key with the coin and with chains, in its second term."""
    g = G(net, chain=True, coin=True)
    ps = g.ok and g.cands(orders=(1, 2))
    return bool(ps and g.move(ps, asleep=(4,))) and not g.move(g.cands(3, orders=(2,)) + [ps[3]], 2)


# Table B: enrolment, names and approvals

def coins(net):
    g = G(net, bad=(3, 4))
    return leak(net, g, g.cands(bad=(1, 2)))


def dropped(net, times=1, bad=(3, 4), new=(), N=4, by=(1, 2), count=False):
    """Honest places deal under namings that are then dropped."""
    g = G(net, bad=bad)
    g.move(g.cands(bad=bad))
    ps = g.cands(N, orders=range(3, 4 + times), bad=new)
    for o in range(3, 4 + times):
        g.drop(ps if o % 2 else ps[::-1], o, list(by))
    return gain(g, count)


def copied(net, how, N=4, T=3, a=1, b=2, bad=(3,), count=False):
    """Place b holds a copy of the post at place a, whole or under the signing key of a cheater, beside the corrupt places in bad. In the case unsigned, place b is corrupt with its own post, and a cheater at place a states the signing key of an honest candidate.
    A copy gives h(a) = h(b) for each deal. Beside T' - 2 known points this fixes h(0) only at some places, as when 0 and these points lie evenly around the middle of a and b."""
    g = G(net)
    ps = g.cands(N, bad=(b,) + bad)
    x, z = ps[a - 1].post, ps[b - 1]
    if how == "same":
        ps[b - 1] = ps[a - 1]
    elif how == "unsigned":
        ps[a - 1] = g.make("y", True)
        ps[a - 1].vk = x["vk"]
        g.enrol(ps[a - 1])
    else:
        z.post = g.post(signed(net, z.disk["sk"], dict(x, vk=z.vk, ek=x["ek"] if how == "vk" else z.ek)))
    all_of_it = leak(net, g, ps, T=T)
    return g.fixed() if count else all_of_it


def unstored(net):
    g = G(net)
    x = g.make("x", False)
    x.crash = True
    new = g.move([g.enrol(x)] + g.cands()[1:])
    return bool(new) and 1 not in new


def posts_twice(net):
    g = G(net)
    ps = g.cands()
    d = g.desc(1, ps)
    [g.post(p.enrol(K=g.K, form=g.form, code=g.spec, orders=[1, 3], term=0)) for p in ps[:2]]
    g.approve(d)
    g.deals()
    return len(g.turn(ps)) < 3


def short_key(net):
    """A cheater posts a key that is one byte short."""
    g = G(net)
    b = g.make("b", True)
    b.lie = dict(ek=b.ek[:31])
    return bool(g.move([g.enrol(b)] + g.cands(3))) and not g.move(g.cands(orders=(2,)), 2)


def lost_approval(net):
    g = G(net)
    d = g.desc(1, g.cands())
    g.post(g.old[1].approve(desc=d, view=g.board), False)
    g.approve(d, [1, 2, 3])
    return not read(net, g.src, g.board)["live"]


def too_high(net):
    g = G(net)
    return bool(g.move(g.cands(), T=5)) and len(g.points()) == 4 and Hh(rebuild(g.points(), (1, 2, 3, 4))) != Hh(g.key)


def no_posts(net):
    g = G(net)
    return leak(net, g, g.cands(1) + [None] * 3)


def withheld(net):
    g = G(net)
    ps = g.cands(bad=(1, 2))
    return leak(net, g, ps[:2] + [g.enrol(g.make("x", False), final=False), ps[3]])


def late_post(net, how):
    """A named post for another number or code turns final after the approvals."""
    g = G(net)
    ps = g.cands(bad=(1, 2))
    x = g.enrol(g.make("x", False), final=False, **dict(number=dict(orders=[2]), code=dict(code=SMALL[:3] + (114, 21)))[how])
    d = g.approve(g.desc(1, ps[:2] + [x, ps[3]]))
    g.post(x.post)
    g.approve(d)
    g.deals()
    return g.falls()


def unfit(net, how):
    """Two corrupt old places want a committee with three corrupt places."""
    g = G(net, bad=(3, 4))
    d = g.approve(g.desc(1, g.cands(bad=(1, 2, 3))), [3, 4] + [4] * (how == "twice"))
    if how == "forged":
        g.post(signed(net, g.old[3].disk["sk"], dict(kind="approve", j=1, desc=d)))
    g.deals([1])
    return g.falls()


def two_namings(net):
    """One honest place approves two descriptions under one number, one on each side of a fork, and each gets T approvals there."""
    g = G(net, bad=(4,))
    ps, ends = g.cands(), []
    base = list(g.board)
    for order, by in ((ps, [1, 2, 4]), (ps[::-1], [1, 3, 4])):
        B = list(base)
        g.approve(g.desc(1, order), by, B)
        ends.append(read(net, g.src, B)["live"])
    return None not in ends


def fork(net, how):
    """Place 1 deals on one side of a fork, and is then shown the other side, with a second description under the same number."""
    g = G(net, bad=(3, 4))
    ps = g.cands(6, bad=(1, 2, 5, 6))
    A, B = list(g.board), list(g.board)
    g.approve(g.desc(1, ps[:4]), [1, 3, 4], A)
    g.approve(g.desc(1, [ps[4], ps[2], ps[5], ps[3]]), [2, 3, 4], B)
    g.old[1].crash = how == "crash"
    A += g.deals([1], A, False)
    g.old[1].crash = False
    if how == "lower":
        g.approve(g.desc(2, ps[:4]), [1, 3, 4], A)
        g.deals([1], A, False)
    g.deals([1], B, False)
    return g.falls()


def asked_twice(net, how, by=(3, 4), count=False):
    """Place 1 is asked again for a deal under the number of its last deal, which stands. The key then moves and honest new places deal, or place 4 is silent and the others run on."""
    g = G(net, bad=(3, 4) if how == "key" else ())
    ps = g.cands(bad=(1, 2) if how == "key" else ())
    g.approve(g.desc(1, ps), [1, 2, 3])
    g.deals([1, 1])
    if how == "key":
        g.deals([3, 4])
        g.turn(ps) and g.drop(g.cands(orders=(3,)), 3, list(by))
        return gain(g, count)
    g.approve(g.desc(2, ps), [1, 2, 3])
    for _ in range(3):
        g.deals([1, 2, 3])
    return not g.out()


def lost_deal(net):
    """A deal on a dropped naming is lost. Place 4 is silent, and the others run on."""
    g = G(net)
    ps = g.cands()
    g.approve(g.desc(1, ps), [1, 2, 3])
    g.deals([1], final=False)
    g.approve(g.desc(2, ps), [1, 2, 3])
    for _ in range(3):
        g.deals([1, 2, 3])
    return not g.out()


def wrong_tree(net):
    """The store of a dealer holds another secret for its tree."""
    g = G(net, bad=(3, 4))
    g.old[1].disk["hold"]["secrets"] = [net.rng.bytes(64)]
    g.drop(g.cands(bad=(1, 2)), 1, [1])
    return g.fixed() > 0


def junk(net, how):
    """A junk deal takes the slot of an honest place. Place 4 is silent."""
    g = G(net)
    g.approve(g.desc(1, g.cands()))
    it = g.deals([1], final=False)[0]
    rest = dict(it["rest"], mroot=bytes(32))
    g.post(dict(it, rest=rest) if how == "rest" else dict(it, rest=rest, head=dict(it["head"], rest=Hh("rest", rest)), sig=bytes(32)))
    g.deals([1, 2, 3])
    return not g.out()


def two_deals(net):
    """One corrupt place fills two of the three deals. No weights exist for a point that comes twice, and the reader of this toy then gives it the weight zero."""
    g = G(net, bad=(1,))
    ps = g.cands()
    g.approve(g.desc(1, ps))
    g.deals([1])
    g.old[1].lie, g.old[1].disk["hold"]["note"] = dict(open={4}), None
    g.deals([1, 2, 3])
    return bool(g.turn(ps)) and g.lost()


def revived(net):
    """A late deal of a cheater completes a dropped naming, whose candidates have left."""
    g = G(net, bad=(4,))
    xs, ys = g.cands(orders=(1,)), g.cands(orders=(2,))
    d = g.desc(1, xs)
    g.drop(xs, 1, [1, 2])
    g.approve(g.desc(2, ys))
    [g.wake(x) for x in xs]
    g.old[4].lie = dict(desc=d)
    g.deals([4, 1, 2, 3])
    return not g.turn(ys) and not any("hold" in p.disk for p in g.all if not p.corrupt)
