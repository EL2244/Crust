"""Plays for mobile_rule_inputs.py on Table A: words, births, approvals, runs, sessions and the store of a machine."""
from _mobile_rule_flows import *

M = ("0", b"a message of an application")


def born(w, design="F", T=2, N=3, **more): return first(w, hosts(w, N), T, design, **more)
def target(w, A, order=1, N=None, T=None, tag="n", corrupt=(), design=None, **more): return Com(w, hosts(w, N or len(A.ms), tag, corrupt), T or A.T, order, design or A.design, **more)
def theirs(w, A, order=9, **more): return target(w, A, order, tag="x", corrupt=range(99), **more)
def reads(K, n=None): [m.read() for m in K.ms[:K.T if n is None else n]]
def power_cut(*ms): [m.start() for m in ms if not m.corrupt]      # no fault: it ends open runs, with the points that they hold
def dealt_to(A, B): return give(A, B) and all([A.do(j, "deal", name=A.name, S=A.all[:A.T]) for j in A.all[:A.T]])      # the new places need not be told


def moved(w, design="F", same=False):
    A = born(w, design)
    B = Com(w, A.ms, A.T, 1, design) if same else target(w, A)
    move(A, B)
    return A, B


def late(w, key, K):
    """The machines of K were handed a higher trigger, or its deadline has passed, or its window has closed. T of them are read."""
    w.end(K), reads(K)
    return w.shown()


def sender(w):
    A = born(w)
    X = theirs(w, A)
    for j in (1, 2):
        A.m(j).to_give(by=(bytes(32), A.m(j).life, 999, H(A.desc["lines"][j - 1])), at=A.at[j - 1], name=A.name, desc=X.desc)
    [A.do(j, "deal", name=A.name, S=[1, 2]) for j in (1, 2)]
    return w.shown()


def twice(w, how):
    """One approval of a message at each signer, and two sessions."""
    A = born(w)
    words = [A.m(j).op.word("to sign", A.at[j - 1], name=A.name, text=M) for j in (1, 2)]
    [x() for x in words]
    one = A.sign(A.name, [1, 2])
    how == "start" and [m.start() for m in A.ms]
    how != "spent" and [x() for x in words]
    return bool(one and A.sign(A.name, [1, 2]))


def wrong_place(w, how):
    """A place is given up, and a new one is born in its slot. A word or a timer for the first one comes late."""
    A = born(w)
    B = target(w, A)
    word = B.m(1).op.word("give up", B.at[0])
    old = dict(B.m(1).timers)
    [B.do(j, "timer") if how == "word" else B.say(j, "give up") for j in B.all]      # so the held word, or the timer, has not yet served
    C = Com(w, B.ms, 2, 2, "F")
    if how == "word":
        word()
    else:
        C.m(1).timers[C.at[0], "give up"] = old[C.at[0], "give up"]      # the timer that fires is the old one
        C.do(1, "timer")
    return not move(A, C)


def slot(w):
    A = born(w)
    [A.say(j, "birth", deadline=None) for j in (1, 2)]
    return w.lost(A.key)


def after(w, how):
    """A move ends and the old places erase. Their machines are read later."""
    if how == "link":
        key = w.key("F")
        D, A = Dealer(w, key), target(w, born(w), 0)
        A.told("dealt", key, dealer=D.vk)
        r = Run(A)
        r.dealt(D.deal(desc=A.desc, ops=A.ops(), words=A.confirms(key, D))), r.hear(), r.store()
        A.key, A.name = key, r.name
    else:
        A = born(w)
    B = target(w, A, tag="b")
    how == "batch" and [A.do(j, "prepare", name=A.name, S=[1, 2]) for j in (1, 2)]
    move(A, B)
    if how == "counter":      # a backup from before the store is restored, one more write follows, and the places are given up
        for j in (1, 2):
            A.m(j).start(back=1), A.told("made", None, who=[j]), A.say(j, "give up")
    if how == "start":
        for m in A.ms:
            m.cut = True
    hand(A.key, B.trigger, *A.ms)
    how == "start" and [m.start() for m in A.ms]
    return late(w, A.key, A)


def abandoned(w):
    """The new places hold their points in memory and are given up."""
    A = born(w)
    B = target(w, A)
    begun(A, B)
    return all([B.say(j, "give up") for j in B.all]) and late(w, A.key, B)


def deadline(w, how):
    A = born(w)
    B = target(w, A, deadline=200)
    dealt_to(A, B) if how == "untold" else move(A, B)
    w.now = 300
    [m.start() if how == "start" else m.tick(time=150) for m in B.ms]
    return late(w, A.key, B)


def onto(w, A):
    """A list at 3 of 5, on the machines of A and two more. Two lines show the keys of places of A, and count as exposed and as faulty. The others are new places."""
    B = Com(w, A.ms + hosts(w, 2, "e"), 3, 2, "E", lines=dict(enumerate(A.desc["lines"][:2], 1)))
    B.at[:2] = A.at[:2]
    return B


def same_keys(w):
    """The next list shows keys of the last one, whose places are told it once they have dealt. Two shares of the last one give the key."""
    O = born(w, "E", 2, 3)
    A = target(w, O)
    hand(O.key, move(O, A), *O.ms)
    B = onto(w, A)
    give(A, B)
    out = [A.do(j, "deal", name=A.name, S=[1, 2]) for j in (1, 2)]
    if not (all(out) and B.told("move", A.key, A)):
        return False
    r = Run(B)
    r.view, r.out = dict(handles=[x["handle"] for x in out]), {i: ([x["points"][i] for x in out], None) for i in B.all}
    r.hear(), r.store()
    hand(A.key, r.trigger(A.key), *A.ms)
    w.end(A), reads(B, 2)
    return w.shown()


def listed_again(w):
    """The places of A are bound to it and have stored. Its trigger is withheld from O, which then moves to a list that shows keys of A. Two shares of A give the key."""
    O = born(w, "E", 2, 3)
    A = target(w, O)
    if not move(O, A):
        return False
    B = onto(w, A)
    if not move(O, B):
        return False
    hand(O.key, B.trigger, *O.ms, *A.ms)
    w.end(A), reads(B, 2)
    return w.shown()


def held_bind(w):
    """A list of order 1 shows the births of K, and its binds are held on the channel. Operators then confirm and approve K, of order 2, and the move ends. The binds come late."""
    A = born(w)
    K, held = target(w, A, 2), []
    D = Com(w, K.ms, 2, 1, "F", reuse=K)
    for m in K.ms:
        m.op.say = lambda kind, at, /, op=m.op, **x: held.append(op.word(kind, at, **x))
    duties(A, D)
    for m, l in zip(K.ms, K.desc["lines"]):
        del m.op.say
        m.op.naming(line=l, values=terms(K.desc))
    if not (duties(A, K) and handed(K, move(A, K), A) and all(hand(A.key, K.trigger, *K.ms))):
        return False
    [x() for x in held]
    return w.lost(A.key)


def bounds(w, side):
    if side == "take":
        K = target(w, born(w), 0, tag="k", f=2)
        K.told("made", None)
        Run(K).make()
    else:
        A = born(w)
        K = target(w, A, f=2)
        dealt_to(A, K)
    reads(K, 2)
    return w.shown()


def rebound(w, how):
    """The places of K are told a move of A, which stalls. Then they take another key."""
    A = born(w)
    K = target(w, A, 7)
    begun(A, K)
    if how == "stranger":
        other = w.key("F", own=True)
        D = Dealer(w, other, True)
        K.told("dealt", other, dealer=D.vk)
        r = Run(K)
        r.dealt(D.deal(desc=K.desc, ops=K.ops(), words=[])), r.hear(), r.store()
    else:
        B = first(w, hosts(w, 3, "b"), 2, "F")
        hand(B.key, move(B, K), *B.ms)
    hand(A.key, move(A, target(w, A, 9, tag="c")), *A.ms, *K.ms)
    return late(w, A.key, K) if how == "stranger" else w.lost(B.key)


def designs(w):
    """A key moves from a design with no domain for reports to one with key files."""
    A = born(w, "S")
    B = target(w, A, design="E")
    text, alias = report(b"any", TOP, b"x", A.key), ("E", A.key[1])
    w.val[alias] = w.val[A.key]
    [A.say(j, "to sign", name=A.name, text=text) for j in (1, 2)]
    sig = A.sign(A.name, [1, 2])
    B.told("move", alias, A), give(A, B)
    r = Run(B)
    if r.deal(A, A.name) and r.hear() and r.store():
        hand(A.key, B.acks(r.name, A, r.sigs), *A.ms)
    hand(alias, dict(form="file", hash=b"any", order=TOP, name=b"x", sig=sig), *B.ms)
    return w.lost(A.key) and w.lost(alias)


def downward(w):
    A = born(w, order=5)
    t = move(A, target(w, A, 3))
    return bool(t) and all(hand(A.key, t, *A.ms)) and late(w, A.key, A)


def older_source(w):
    """K lies between O and A. It is told O as its source and gets points from A."""
    O = born(w)
    A = target(w, O, 5, tag="a")
    hand(O.key, move(O, A), *O.ms)
    K = target(w, A, 3, tag="k")
    K.told("move", A.key, O), give(A, K)
    r = Run(K)
    if not (r.deal(A, A.name) and r.hear() and r.store()):
        return False
    t = r.trigger(A.key)
    return bool(t) and all(hand(A.key, t, *A.ms)) and late(w, A.key, A)


def cold(w, how):
    A = born(w, deadline=200)
    C = target(w, A, COLD, tag="c")
    if not move(A, C):
        return how == "stall"
    if how == "file":
        hand(A.key, C.trigger, *A.ms)
        return not A.alive()
    B = target(w, A, 5, 3, 3, deadline=200)
    move(A, B)
    if how == "place":
        hand(A.key, B.trigger, *A.ms, *C.ms)
        w.now = 300
        [m.tick() for m in A.ms + B.ms + C.ms]
        return w.lost(A.key)
    return how == "held" and lower(w, A, B, lambda: hand(A.key, C.trigger, *B.ms))


def lower(w, A, B, between, stage="approval", on=None):
    """The machines of B hold its trigger. A list of lower order on the machines on gets the key from places of A that are cut off."""
    on = on or B.ms
    K = Com(w, on, 2, B.desc["order"] - 1, A.design)
    hand(A.key, B.trigger, *on), between()
    begun(A, K)
    return late(w, A.key, K)


def low(w, how):
    A = born(w, order=1)
    if how == "keep":      # two of four machines of A take the trigger and have no place left
        A = first(w, hosts(w, 4, "a"), 2, "F", 1)
        B = target(w, A, 5, 3)
        move(A, B)
        return lower(w, A, B, lambda: None, on=A.ms[2:] + hosts(w, 1, "e"))
    B = target(w, A, 5, 3, 3)
    move(A, B)
    return lower(w, A, B, lambda: how == "higher" and hand(A.key, A.trigger, *B.ms))


def stalled(w):
    """Two of four places of a key generation store after the key has moved to a list on their machines."""
    ms = hosts(w, 4)
    A = Com(w, ms, 2, 0, "F")
    A.told("made", None)
    r = Run(A)
    A.key = r.make()
    r.hear(), r.store([1, 2])
    A.name = r.name
    B = Com(w, ms[2:] + hosts(w, 1, "n"), 3, 1, "F")
    hand(A.key, move(A, B), *ms)
    r.store([3, 4])
    w.end(A), reads(B, 2)
    return w.shown()


def borrowed(w, how):
    """A dealing toward cheaters: on the approval of another place, with none, or with a description from the message."""
    A = born(w)
    X = theirs(w, A)
    if how == "place":
        give(foreign(w, A.ms[:2]), X, [1, 2])
    if how == "fields":
        give(A, target(w, A))
    [A.do(j, "deal", name=A.name, S=[1, 2], desc=X.desc) for j in (1, 2)]
    return w.shown()


def pooled(w, how):
    """One approval in each of two committees on the same machines, or one in all."""
    A, B = moved(w, same=True)
    A.say(1, "to sign", name=A.name, text=M)
    how == "none" or B.say(2, "to sign", name=B.name, text=M)
    x = {j: A.do(j, "prepare", name=A.name, S=[1, 2]) for j in (1, 2)}
    return bool(w.combine([A.do(1, "respond", batch=x[1], name=A.name, report=False), A.do(2, "respond", batch=x[2], name=A.name, report=False, text=M)]))


def twin(w, how):
    """Lines 1 and 2 of one list are places of one machine. Only line 1 is approved, twice. It answers on the batches of both, or each place answers on its own batch."""
    ms = hosts(w, 2)
    A = first(w, [ms[0], ms[0], ms[1]], 2, "F")
    A.say(1, "to sign", name=A.name, text=M), A.say(1, "to sign", name=A.name, text=M)
    x = {j: A.do(j, "prepare", name=A.name, S=[1, 2]) for j in (1, 2)}
    return bool(w.combine([A.do(1 if how == "batch" else j, "respond", batch=x[j], name=A.name, report=False) for j in (1, 2)]))


def other_name(w):
    """A report on a whole name is signed in a session on a second name of the same places."""
    A = born(w)
    B = target(w, A)
    one, two = begun(A, B), begun(A, B)
    one.store(), two.store(), B.mark(one.name)
    sig = w.combine([B.do(j, "respond", batch=B.do(j, "prepare", name=two.name, S=[1, 2]), name=one.name, report=True) for j in (1, 2)])
    hand(A.key, sig and dict(form="file", hash=B.hash, order=1, name=one.name, sig=sig), *A.ms)
    return w.lost(A.key)


def false_name(w):
    """A cheating dealer shifts the first run, and all store and mark its false shares. Only place 1 and a cheater store the true shares of a retry. They sign the report on the first name, in a session on either name."""
    A = first(w, hosts(w, 3, corrupt={1}), 2, "F")
    B = target(w, A, corrupt={3})
    A.m(1).shift = 1
    one = begun(A, B)
    A.m(1).shift = 0
    two = begun(A, B)
    if not (one.seen.keys() >= {1, 2} and one.store() and two.store([1, 3]) and B.mark(one.name)):
        return False
    for name in (one.name, two.name):
        sig = w.combine([B.do(j, "respond", batch=B.do(j, "prepare", name=name, S=[1, 3]), name=one.name, report=True) for j in (1, 3)])
        hand(A.key, sig and dict(form="file", hash=B.hash, order=1, name=one.name, sig=sig), *A.ms)
    power_cut(*B.ms)
    return w.lost(A.key)


def application(w, design):
    A = born(w, design)
    text = report(b"any", TOP, b"x", A.key)
    [A.say(j, "to sign", name=A.name, text=text) for j in (1, 2)]
    sig = A.sign(A.name, [1, 2])
    hand(A.key, sig and dict(form="file", hash=b"any", order=TOP, name=b"x", sig=sig), *A.ms)
    return w.lost(A.key)


def imported(w, how):
    """An honest dealer deals and erases. Place 3 gets false points from a stranger, or nothing. Machine 1 then loses its disk."""
    key = w.key("E")
    D, K = Dealer(w, key), target(w, born(w), 0, design="E")
    K.told("dealt", key, dealer=D.vk)
    r, got = Run(K), D.deal(desc=K.desc, ops=K.ops(), words=K.confirms(key, D))
    if how == "stranger":
        got["out"][3] = ([w.seal(w.poly(Lin(5), 2, True)[0], dict(lines=[(K.desc["lines"][2][3],)]))[1]], bytes(32))
    else:
        del got["out"][3]
    r.dealt(got), r.hear(), r.store()
    echoes = {j: K.echoes(r.name, j, r.seen) for j in (1, 2)}
    [K.do(j, "mark", name=r.name, echoes=echoes[j], word=got["word"]) for j in (1, 2)]
    if not K.file(r.name, key):
        return False
    K.m(1).lose()
    return w.lost(key)


def false_points(w):
    A = first(w, hosts(w, 4, corrupt={1}), 2, "S")
    A.m(1).shift = 1
    hand(A.key, move(A, target(w, A)), *A.ms)
    return w.lost(A.key)


def two_keys(w):
    """Two open key generations at the same places. The first key moves on."""
    K = target(w, born(w), 0, tag="k")
    K.told("made", None), K.told("made", None)
    one, two = Run(K), Run(K)
    K.key, other = one.make(), two.make()
    one.hear(), two.hear(), one.store(), two.store()
    K.name = one.name
    if not two.trigger(other):
        return False
    hand(K.key, move(K, target(w, K)), *K.ms)
    return w.lost(other)


def two_sharings(w, how):
    """The second form. Two key generations at one list of 4 end at lines 1 and 2 and at lines 3 and 4. K gets points of the second key, and is told the first key or the second."""
    D = Com(w, hosts(w, 4), 2, 0, "S")
    D.told("made", None), D.told("made", None)
    one, two = Run(D), Run(D)
    key, other = one.make(), two.make()
    one.hear(), two.hear(), one.store([1, 2]), two.store([3, 4])
    K = target(w, D)
    K.told("move", key if how == "first" else other, D, name=two.name), give(D, K, [3, 4], two.name)
    r = Run(K)
    if not (r.deal(D, two.name, [3, 4]) and r.hear() and r.store() and give(D, K, [1, 2], one.name)) or w.lost(key, False):
        return False
    hand(key, K.acks(r.name, D, [(j, D.do(j, "deal", name=one.name, S=[1, 2])["sig"]) for j in (1, 2)]), *D.ms)
    return w.lost(key)


def restart(w, how):
    A = born(w, "S")
    if how == "old":
        [m.start() for m in A.ms]
        return w.lost(A.key)
    B = target(w, A)
    r = begun(A, B)
    r.store()
    w.beyond = True
    for j in (2, 3):
        B.m(j).damage(B.at[j - 1]), B.m(j).start()
    hand(A.key, B.acks(r.name, A, r.sigs), *A.ms)
    return w.lost(A.key)
