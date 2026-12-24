"""Plays on signers, fields and chains (Tables A, C and E) for plain_pads_inputs.py."""
from _plain_pads_false import *


def one_stream(net):
    """A short key moves modulo two primes. Two corrupt places on each side guess each value, and keep the guesses under which the pads of both fields are equal."""
    key = net.rng.integers(-4, 5, (3, SMALL[1]))
    g = G(net, N=5, bad=(3, 5), spec=TWO, key=[val(key, p) for p, _, _ in TWO[0]])
    old = {j: g.old[j].disk["hold"]["share"] for j in (3, 5)}
    ps = g.cands(bad=(1, 2))
    g.approve(g.desc(1, ps))
    c = g.deals([1])[0]["rest"]["c"][3]
    pad = [tree(net, code(TWO), secret(net, p.post, 1, 1, 0, p.disk["cand"]["start"][0]), tree_label(net, p.post, 1, 1)).pad() for p in ps[:2]]
    fit = []
    for s in range(-4, 5):
        side = []
        for f, (p, _, _) in enumerate(TWO[0]):
            a, b = weights([0, 3, 5], 1, p), weights([0, 1, 2], 3, p)
            side.append(((old[3][f] * a[1] + old[5][f] * a[2] + s * a[0]) * b[0] + pad[0][f] * b[1] + pad[1][f] * b[2] - c[f]).x)
        fit.append(side[0] == side[1])
    fit = np.array(fit)
    return bool((fit.sum(0) == 1).all() and (fit.argmax(0) - 4 == key).all())


def keyed(net, f=2, **more):
    """A key in two parts. The first moves, and A and t = A s1 + s2 are public."""
    s1, A = net.key((3, SMALL[1]), PRIME), net.rng.integers(0, PRIME, (3, 3))
    s2 = net.draw(net.rng.bytes(32), "s2", (3, SMALL[1]), PRIME)
    g = G(net, key=[s1], data=dict(A=A, t=net.show(s1.left(A) + s2).x, f=f), **more)
    g.both = [s1, s2]
    return g


def loaded(g, **more):
    pts = {k: p.load(**more) for k, p in g.old.items() if not p.corrupt}
    return Hh(rebuild(pts, tuple(pts)[:g.src["K"]["D"]])) != Hh(g.both)


def false_data(net, both):
    """New places are told another t, beside a true description or one with the hash of the false data."""
    g = keyed(net)
    ps, true = g.cands(), g.data
    lie = dict(true, t=(true["t"] + 1) % PRIME)
    g.approve(g.desc(1, ps, data=Hh(lie if both else true)))
    g.deals()
    g.data = lie
    return bool(g.turn(ps)) and loaded(g)


def false_hash(net):
    """A description with the hash of another t is named above a true one. No place is corrupt."""
    g = keyed(net)
    ps = g.cands()
    g.approve(g.desc(1, ps))
    g.approve(g.desc(2, ps, data=Hh(dict(g.data, t=(g.data["t"] + 1) % PRIME))))
    g.deals()
    return not g.out()


def dealt_again(net):
    """In a session each member deals its share again with no proof, and a cheater adds one."""
    g = keyed(net, 1, T=3, D=2)
    g.move(g.cands(bad=(1,)), T=3, D=2)
    parts = {i: share_out(net, plus(p.disk["hold"]["share"], i == 1), 2, 4, net.rng.bytes(32)) for i, p in g.old.items()}
    pts = {k: g.old[k].load(dealt={i: parts[i][k][0] for i in parts}) for k in g.good}
    return Hh(rebuild(pts, (2, 3))) != Hh(g.both)


def high_degree(net):
    """A first record at degree f + a = 2, with one share revealed, and two attempts under masks of degree f = 1."""
    g = keyed(net, 1, D=3, bad=(4,))
    net.show(g.old[3].disk["hold"]["share"])
    for _ in range(2):
        seed, c = net.rng.bytes(32), net.rng.integers(0, PRIME, (3, 3))
        xi = share_out(net, [net.draw(seed, "mask", (3, SMALL[1]), PRIME)], 2, 4, seed)
        net.show([xi[4]] + [xi[j][0] + v[0].left(c) for j, p in g.old.items() for v in [p.load()] if v])
    return g.falls()


def storage(net):
    """A first committee on a log, whose shares stand in public under storage seeds. One late read follows the move."""
    g = keyed(net, 1, D=3, bad=(4,))
    for p in g.old.values():
        p.disk["storage"], v = p.fresh(), p.disk["hold"]["share"][0]
        net.show(v + net.draw(p.disk["storage"], "storage", v.x.shape, v.p))
    net.show(g.old[3].disk["hold"]["share"])
    g.move(g.cands(), T=3, D=2)
    g.gone[1].read()
    return g.falls()


def counts(net, how):
    """At degree f: T' = 1 beside f' = 1, or f' + 1 = 5 among four."""
    g = G(net, D=2)
    if how == "high":
        return bool(g.move(g.cands(), T=3, D=5)) and len(g.points()) == 4 and Hh(rebuild(g.points(), (1, 2, 3, 4))) != Hh(g.key)
    if not g.move(g.cands(bad=(1,)), T=1, D=2):
        return False
    g.approve(g.desc(2, g.cands(bad=(1, 2, 3, 4), orders=(2,)), T=3, D=2), [1])
    g.deals([2])
    return g.falls()


def late_peer(net):
    """Place 2 has posted no ciphertexts, and the coordinator makes its tag."""
    g = G(net)
    g.move(g.cands(bad=(3,)))
    for k in (1, 3):
        g.post(g.old[k].greet())
    tags = {2: Hh("tag", bytes(32), b"sid", 2, 1), 3: g.old[3].tag(view=g.board, members=[1, 3], sid=b"sid")[1]}
    return bool(g.old[1].echo(view=g.board, members=[1, 2, 3], sid=b"sid", tags=tags))


def degree(net, how):
    """Signers at 5 of 6 with shares of degree 2, or a move on fewer than T approvals."""
    g = G(net, N=6, T=5, D=3, bad=(1, 2) if how == "approvals" else ())
    if how == "from":
        return bool(g.move(g.cands(), T=3, D=2)) and g.lost()
    ps = g.cands(6, bad=(1, 2))
    g.approve(g.desc(1, ps, 5, 3), [1, 2, 3] if how == "approvals" else None)
    g.deals(view=list(g.board))
    return bool(g.out()) if how == "approvals" else g.falls()


# Chains. Place 4 of the second committee sleeps from its enrolment on.

def first_term(net, old=(), new=(), held=(), **more):
    g = G(net, bad=old, chain=True)
    ps = g.cands(bad=new, orders=(1, 2, 3, 4))
    g.approve(g.desc(1, ps))
    g.deals(**more)
    g.turn(ps, asleep=(4,), held=held)
    return g, ps


def second_term(g, x, o=3, silent=(), new=(1, 2), by=None):
    qs = g.cands(3, bad=new, orders=(1, 2, 3, 4)) + [x]
    g.approve(g.desc(o, qs, silent=list(silent)))
    g.deals([j for j in by or g.old if j in g.old])
    return qs


def one_root(net):
    g = G(net, bad=(3, 4), chain=True)
    ps = g.cands(6, bad=(1, 2, 5, 6))
    g.drop(ps[:4], 1, [1])
    g.drop([ps[4], ps[2], ps[5], ps[3]], 2, [1])
    return g.falls()


def heir(net):
    """The heir of honest place 1 is corrupt."""
    return first_term(net, (3, 4), (1, 2))[0].falls()


def heir_pad(net):
    """The heir of honest place 1 is honest, and two corrupt places know the chain keys that it is handed."""
    return first_term(net, (3, 4), (2, 3))[0].falls()


def one_cover(net):
    """The same two places hold their slots in the second term, and the sleeper is named beside two corrupt places."""
    g, ps = first_term(net, (), (2, 3))
    second_term(g, ps[3])
    return g.falls()


def living(net, how):
    """The heir of honest place 1 stood in a dropped naming. After its claim the holder is read, or the candidate."""
    g = G(net, bad=(3, 4), chain=True)
    ps = g.cands(6, bad=(1, 2), orders=(1, 2, 3, 4))
    g.drop(ps[:4], 1, [1])
    g.move([ps[2], ps[4], ps[5], ps[3]], 2)
    (g.old[1] if how == "holder" else ps[2]).read()
    return g.falls()


def held_before(net):
    """A corrupt place leaves slot 1 to an honest heir, and keeps the chain key of this slot toward the sleeper."""
    g, ps = first_term(net, (1,), (2, 3))
    second_term(g, ps[3])
    return g.falls()


def early_hand(net):
    """A corrupt place stands at slot 1 in a naming that is dropped."""
    g = G(net, bad=(3, 4), chain=True)
    ps = g.cands(6, bad=(1, 2, 3), orders=(1, 2, 3, 4))
    g.drop([ps[0], ps[4], ps[5], ps[3]], 1, [1])
    g.post(g.old[1].erase(view=g.board, soon=True))
    g.drop([ps[4], ps[1], ps[2], ps[3]], 2, [1])
    return g.falls()


def opened(net, how):
    """In the second term honest place 1 is led to open its subshare for the sleeper."""
    g, ps = first_term(net, (), (2, 3), held=(1,) if how in ("held", "forged") else ())
    x, o = ps[3], 1 if how == "passed" else 3
    if how == "forged":
        it = g.hands[1]
        g.post(dict(it, keys={e: (at, bytes(32)) for e, (at, _) in it["keys"].items()}))
        g.post(it)
    second_term(g, x, o)
    return g.falls()


def third_term(net, how):
    """Slot 1 is silent in the second term, or its holder never deals there. The third naming lists no slot."""
    g, ps = first_term(net, held=(1,) if how == "silent" else ())
    qs = second_term(g, ps[3], 2, (1,) if how == "silent" else (), (2, 3) if how == "silent" else (), None if how == "silent" else [2, 3, 4])
    if how == "unread":
        g.old[4] = g.wake(ps[3], src=g.past)
        g.deals([4])
    g.turn(qs, asleep=(4,))
    second_term(g, ps[3], 3, new=(1, 2) if how == "silent" else ())
    return g.falls() if how == "silent" else not read(net, g.src, g.board)["live"]


def above(net):
    """Slot 5 lies above the count of the sleeper's post. The second naming lists it, and the third does not."""
    g = G(net, chain=True)
    ps = g.cands(5, orders=(1, 2, 3))
    g.move(ps, asleep=(4,))
    qs = g.cands(5, bad=(2, 3), orders=(2, 3))
    g.move(qs[:3] + [ps[3], qs[4]], 2, asleep=(4,), silent=[5])
    g.approve(g.desc(3, g.cands(3, bad=(1, 2), orders=(3,)) + [ps[3]]))
    g.deals([5])
    return g.falls()


def own_slot(net):
    """The sleeper wakes in the third term, where no hand-over serves its slot."""
    g, ps = first_term(net)
    first = g.past
    g.turn(second_term(g, ps[3], 2, new=(2, 3)), asleep=(4,))
    second_term(g, ps[3], by=[1])
    g.wake(ps[3], src=first).erase(view=g.board)
    g.old[4] = g.wake(ps[3], src=g.past)
    g.deals([4])
    return g.falls()


def blind(net, how):
    """Approvals of a second naming come after the output. Candidates are shown false older posts, or another committee before K."""
    g, ps = first_term(net)
    qs, rs = g.cands(3, orders=(3,)) + [ps[3]], g.cands(orders=(4,))
    g.approve(g.desc(3, qs))
    early = list(g.board)
    g.deals()
    [g.post(g.old[j].approve(desc=g.desc(4, rs, silent=[1, 2, 3, 4]), view=early)) for j in (1, 2, 3)]
    b = g.src["before"]
    false = dict(older=dict(older={}), extra=dict(older=g.src["older"] | {Hh("post", qs[0].post): qs[0].post}), before=dict(before=dict(b, keys=[(p.ek, p.vk) for p in rs])),
                 bytes=dict(before=dict(b, keys=[(ek[:31], ek[31:] + vk) for ek, vk in b["keys"]])))[how]
    [g.wake(q, src=g.src | false) for q in qs[:3]]
    return len(g.turn(qs)) < 3


def unposted(net):
    """Slot 4 has no post and a corrupt leaver, whose hand-over comes after the approval of a cheater. Candidates are shown a post as older under the word for no post."""
    g = G(net, bad=(4,), chain=True)
    sk, ps = g.old[4].disk["sk"], g.cands(3, bad=(3,), orders=(1, 2, 3, 4)) + [None]
    g.move(ps)
    qs, rs = g.cands(orders=(3,)), g.cands(orders=(4,))
    g.approve(g.desc(3, qs, silent=[4]))
    d = g.approve(g.desc(4, rs), [3])
    g.post(signed(net, sk, dict(kind="hand", j=4, name=g.src["name"], keys={})))
    g.approve(d, [1, 2])
    [g.wake(q, src=g.src | dict(older=g.src["older"] | {NOPOST: rs[0].post})) for q in qs]
    g.deals()
    return bool(g.out()) and len(g.turn(qs)) < 3


def told_older(net, chain):
    """In the first term a cheater approves a second naming before one of its posts is final. Candidates of the first naming are shown this post as older."""
    g = G(net, bad=(4,), chain=chain)
    xs = g.cands(orders=(1,))
    g.approve(g.desc(1, xs))
    y = g.enrol(g.make("y", False), (2,), final=False)
    d = g.approve(g.desc(2, g.cands(3, orders=(2,)) + [y]), [4])
    g.post(y.post)
    g.approve(d, [1, 2])
    [g.wake(x, src=g.src | dict(older={Hh("post", y.post): y.post})) for x in xs]
    g.deals([1, 2, 3])
    return bool(g.out()) and len(g.turn(xs)) < 3


def spent(net):
    """A second naming under the number of K lists all slots, and corrupt slot 3 deals on the root that the sleeper spends at its first claim."""
    g = G(net, bad=(3,), chain=True)
    dk, ps = g.old[3].disk["dk"], g.cands(bad=(3,), orders=(1, 2, 3, 4))
    g.move(ps, asleep=(4,))
    first, x, post = g.past, ps[3], ps[3].post
    qs = g.cands(3, bad=(3,), orders=(1, 2, 3, 4)) + [x]
    g.approve(g.desc(1, qs, silent=[1, 2, 3, 4]))
    start = net.F(net.decaps(dk, post["cts"][2]), "start", post["cts"][2], pair(net, post, 3))
    g.old[3].lie = dict(tree={4: tree(net, code(g.spec), secret(net, post, 3, 1, 1, start), tree_label(net, post, 3, 1))})
    g.deals()
    return bool(g.turn(qs, asleep=(4,))) and bool(g.wake(x, src=first)) and not g.wake(x, src=g.past) and len(g.points()) < 3


def all_listed(net):
    """A naming of four older posts lists honest slot 1. Place 4 is silent, and the others run on under the next naming."""
    g = G(net, chain=True)
    ps = g.cands(orders=(1, 2, 3))
    g.move(ps)
    g.approve(g.desc(2, ps, silent=[1]))
    g.deals([1])
    g.approve(g.desc(3, g.cands(orders=(3,))))
    for _ in range(3):
        g.deals([1, 2, 3])
    return not g.out()


def two_lists(net):
    """3 of 5 with two sleepers and one corrupt machine at slot 3. Two descriptions each list one more honest slot."""
    g = G(net, N=5, bad=(3,), chain=True)
    ps = g.cands(5, bad=(3,), orders=(1, 2, 3))
    g.move(ps, asleep=(4, 5))
    qs = g.cands(3, bad=(3,), orders=(2, 3)) + ps[3:]
    for o in (2, 3):
        g.approve(g.desc(o, qs, silent=[o - 1]))
        g.deals([o - 1])
    return g.falls()


def pending(net):
    """The same, where the corrupt machine holds back its approval of the first description until honest places have approved the second."""
    g = G(net, N=5, bad=(3,), chain=True)
    ps = g.cands(5, bad=(3,), orders=(1, 2, 3))
    g.move(ps, asleep=(4, 5))
    qs = g.cands(3, bad=(3,), orders=(2, 3)) + ps[3:]
    ds = [g.approve(g.desc(o, qs, silent=[o - 1]), [1, 2]) for o in (2, 3)]
    for j, d in enumerate(ds, 1):
        g.approve(d, [3])
        g.deals([j])
    return g.falls()


def holder_enrols(net):
    """A holder that a claim made enrols on its keys, is named, claims, and is read after all erasures."""
    g, ps = first_term(net, (), (2, 3))
    x = g.enrol(g.old[1], (2,))
    if not x.post:
        return False
    qs = [x] + g.cands(bad=(2,), orders=(2,))[1:]
    g.approve(g.desc(2, qs))
    g.deals()
    new = g.wake(x)
    g.wake(ps[0])
    g.turn(qs, asleep=(1,))
    new.read()
    return g.falls()


def two_terms(net):
    """The same sizes. One term lists two slots beside one sleeper, and the next lists one slot beside two."""
    g = G(net, N=5, bad=(3,), chain=True)
    ps = g.cands(5, bad=(3,), orders=(1, 2, 3))
    g.move(ps, asleep=(5,))
    qs = g.cands(4, bad=(3,), orders=(2, 3)) + ps[4:]
    g.move(qs, 2, by=[1, 2, 3], asleep=(4, 5), silent=[1, 2])
    g.approve(g.desc(3, g.cands(3, bad=(3,), orders=(3,)) + qs[3:], silent=[1]))
    g.deals([1])
    return g.falls()


def far_key(net):
    """A corrupt leaver hands over keys from past the next number."""
    g = G(net, bad=(1,), chain=True)
    ps = g.cands(orders=(1, 2, 3, 4))
    g.old[1].lie = dict(far=2)
    g.move(ps, asleep=(4,))
    second_term(g, ps[3], 2, new=())
    return bool(read(net, g.src, g.board)["live"]) and not g.out()


def unnamed(net):
    """An heir deals on a naming of fresh posts, which is dropped, and the next one names the sleeper."""
    g, ps = first_term(net, (), (2, 3))
    qs = g.cands(bad=(1, 2), orders=(2, 3))
    g.drop(qs, 2, [1])
    g.drop(qs[:3] + [ps[3]], 3, [1])
    return g.falls()


def after_term(net, how):
    """One late read after the second term: of a leaver whose slot was listed, or of a candidate that the output does not name."""
    g, ps = first_term(net, (), (2, 3), held=(1,) if how == "leaver" else ())
    src = g.src
    g.turn(second_term(g, ps[3], 2, (1,) if how == "leaver" else (), ()), asleep=(4,))
    g.wake(ps[0], src=src)
    (g.gone[1] if how == "leaver" else ps[0]).read()
    return g.falls()


def unsorted(net):
    """Honest candidates are told the numbers 5, 1, 6, and the heir of honest place 1 is corrupt."""
    g = G(net, bad=(3, 4), chain=True)
    ps = g.cands(bad=(1, 2), orders=(5, 1, 6))
    return all(p.post for p in ps) and bool(g.move(ps, asleep=(4,))) and g.falls()


def older(net):
    """A post for the first committee that its output did not name is named in the second term."""
    g = G(net, chain=True)
    x = g.enrol(g.make("older", False), (1, 2, 3, 4))
    g.move(g.cands(bad=(2, 3), orders=(1, 2, 3, 4)), asleep=(4,))
    second_term(g, x)
    return g.falls()


def lost_repeat(net):
    """A deal in the second term is lost once, and its dealer repeats it."""
    g, ps = first_term(net)
    qs = g.cands(3, orders=(3, 4)) + [ps[3]]
    g.approve(g.desc(3, qs))
    g.deals([1], final=False)
    g.deals()
    return not g.out()


def leaver(net):
    """A read of a leaver after its erasure, beside corrupt places in the next two committees."""
    g, ps = first_term(net, (), (2, 3))
    g.gone[1].read()
    second_term(g, ps[3])
    return g.falls()


def woken(net, times=4, count=False):
    """The sleeper claims, deals on a naming that is dropped, claims again and deals again."""
    g, ps = first_term(net, (), (2, 3))
    qs = g.cands(orders=range(3, 3 + times))
    for o in range(3, 3 + times):
        g.old[4] = g.wake(ps[3], src=g.past) or g.old[4]
        g.drop(qs, o, [4])
    return gain(g, count)
