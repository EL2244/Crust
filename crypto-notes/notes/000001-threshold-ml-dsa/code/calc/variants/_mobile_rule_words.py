"""Plays for mobile_rule_inputs.py on echoes, marks, triggers and receipts (Table A), and on operators, the dealer and outsiders (Table B)."""
from types import SimpleNamespace

from _mobile_rule_plays import *


def unwhole(w, how):
    """2 of 3. Line 3 is a cheater, or does not store while machine 2 loses its disk later. A key file comes while too few sound places hold one sharing, and a power cut then ends the open runs."""
    design = "E" if how in ("name", "listed", "formed") else "F"
    cheat = how in ("distinct", "own", "mark", "report", "reflect")
    A = born(w, design)
    B = target(w, A, corrupt={3} if cheat else ())
    r = begun(A, B)
    R, signers, text = r.name, [1, 3] if cheat else [1, 2], None
    if how == "formed":      # two runs under one name
        two = Run((B.told("move", A.key, A), give(A, B), B)[2])
        one = Run((B.told("move", A.key, A), give(A, B), B)[2])
        one.deal(A, A.name), two.deal(A, A.name)
        one.hear([1, 2], name=b"R"), two.hear([3], name=b"R"), one.store(), two.store()
        R = one.name
        B.mark(R)
    elif how in ("stored", "note"):      # echoes of places that have not written the share, or the note
        r.store([1, 2] if how == "stored" else None)
        B.m(3).cut = how == "note"
        got = {j: B.echoes(R, j) for j in (1, 2)}
        B.m(3).start(), B.say(3, "give up")
        [B.do(j, "mark", name=R, echoes=got[j]) for j in (1, 2)]
    else:
        r.store([1, 3] if cheat else [1, 2, 3] if how == "give up" else [1, 2])
        if how == "name":      # line 3 stores a second name only
            two = begun(A, B)
            two.store([3])
        for j in signers:
            how == "own" or B.echoes(R, 3 if j != 3 else 1, [j])
            got = [] if how == "own" and j == 3 else B.echoes(R, j, [l for l in r.seen if l != j and (how != "own" or l != 1)])
            k = 2 if cheat else 3
            x = w.pair("sig")
            got += dict(label=lambda: [(k, r.seen[k]["view"][j], None)], name=lambda: [(3, B.do(3, "echo", name=two.name, to=j), None)], valid=lambda: [(k, bytes(32), None)], distinct=lambda: got,
                        listed=lambda: [(k, w.sign(x[0], B.m(j).string(B.desc, "stored", R, A.key, A.hash)), x[1])], reflect=lambda: [(k, B.do(j, "echo", name=R, to=k), None)]).get(how, list)()
            if how == "own" and j == 1:
                r.store([2])
                got = B.echoes(R, 1, [2, 3])
            B.do(j, "mark", name=R, echoes=got)
    if how == "report":      # the old committee signs a report on the new one
        sig = A.sign(A.name, [1, 2], True, report(B.hash, 1, R, A.key))
        t = sig and dict(form="file", hash=B.hash, order=1, name=R, sig=sig)
    else:
        t = B.file(R, A.key, signers)
    hand(A.key, t, *A.ms)
    if how in ("own", "give up"):
        B.say(1, "give up")
    cheat or B.m(2).lose()
    power_cut(*B.ms)
    return w.lost(A.key)


def files(w, how):
    A, B = moved(w)
    hand(A.key, B.trigger, *A.ms)
    if how == "key":
        Z = foreign(w, B.ms)
        hand(Z.key, forged(w, Z.key, b"any", TOP), *B.ms)
    else:
        hand(A.key, dict(valid=dict(B.trigger, order=TOP), order=dict(A.trigger, claimed=TOP), below=B.trigger)[how], *B.ms)
    return w.lost(A.key)


def unknown(w):
    """The second form. Applications have a report of cold order signed on a list of cheaters, and the machines of K get it before they are told the key. After the move these cheaters sign as dealers."""
    A = born(w, "S")
    D, X, K = theirs(w, A, 3, f=0), theirs(w, A, 9, f=0), target(w, A)
    [A.say(j, "to sign", name=A.name, text=report(D.hash, COLD, b"x", A.key)) for j in (1, 2)]
    hand(A.key, dict(form="file", hash=D.hash, order=COLD, name=b"x", sig=A.sign(A.name, [1, 2])), *K.ms)
    hand(A.key, move(A, K), *A.ms)
    sign, m = lambda C, l, x: w.sign(C.m(l).places[C.at[l - 1]]["sk"], x), K.m(1)
    acks = [(l, b"R", sign(X, l, m.string(X.desc, "stored", b"R", A.key, D.hash))) for l in X.all]
    if w.lost(A.key, False):
        return False
    hand(A.key, dict(form="acks", hash=X.hash, order=9, name=b"R", desc=X.desc, dealers=D.desc, sigs=[(1, sign(D, 1, m.dealt(D.desc, X.hash, 9, A.key)))], acks=acks), *K.ms)
    return w.lost(A.key)


def second(w, how):
    """The second form, among 4 with f = 1. Line 1 of the old committee is a cheater. Last, a power cut ends all open runs."""
    A = first(w, hosts(w, 4, corrupt={1}), 3, "S", f=1)
    sign = lambda D, K, who: [(j, D.m(j).net.sign(D.m(j).places[D.at[j - 1]]["sk"], D.m(j).dealt(D.desc, K.hash, K.desc["order"], A.key))) for j in who]      # by cheaters
    acks = lambda K, hash, src: [(j, b"R", w.sign(K.m(j).places[K.at[j - 1]]["sk"], (K.m(j).string(K.desc, "stored", b"R", A.key)[0], hash, K.desc["order"]) + K.m(j).string(K.desc, "stored", b"R", A.key, src)[3:])) for j in K.all]
    if how in ("record", "stored", "accepted", "low", "enough", "distinct", "range", "f", "request", "hash"):      # a list of cheaters acknowledges
        X, D = theirs(w, A, f=0), A
        if how in ("record", "accepted", "low"):
            D = theirs(w, A, 3, f=0)
            if how == "low":      # applications have a report of cold order signed, which erases nothing and is not held
                [A.say(j, "to sign", name=A.name, text=report(D.hash, COLD, b"x", A.key)) for j in (1, 2, 3)]
                hand(A.key, dict(form="file", hash=D.hash, order=COLD, name=b"x", sig=A.sign(A.name, [1, 2, 3])), *A.ms)
            if how == "accepted":
                Z = foreign(w, A.ms[1:])
                hand(Z.key, forged(w, Z.key, D.hash, 0), *A.ms)
        if how == "stored":
            D = foreign(w, A.ms[1:], "S")
        sigs, hash = sign(D, X, [len(D.all) if D is not A else 1]) * (2 if how == "distinct" else 1), X.hash
        if how in ("enough", "distinct", "range", "request"):
            X = theirs(w, A, f=1)
            sigs, hash = sign(A, X, [1]) * (2 if how == "distinct" else 1), X.hash
            sigs += [(-3, sigs[0][1])] * (how == "range")
        if how == "request":
            sigs += [(2, A.do(2, "sign_as_dealer", name=A.name, desc=X.desc))]
        if how == "hash":      # the dealers signed for an honest list of the same order
            B = target(w, A, 9, f=1)
            sigs, hash = begun(A, B).sigs, B.hash
        t = dict(form="acks", hash=hash, order=9, name=b"R", desc=X.desc, dealers=D.desc, sigs=sigs, acks=acks(X, hash, D.hash))
    elif how in ("joined", "relabel"):      # a second key B moves to K
        B = first(w, A.ms if how == "relabel" else hosts(w, 4, "b"), 3, "S", f=1)
        K = target(w, A, 9, f=1)
        give(A, K)
        sigs = [(j, A.do(j, "deal", name=A.name, S=[1, 2, 3])["sig"]) for j in (1, 2, 3)] if how == "joined" else None
        t = move(B, K)
        t = dict(t, dealers=A.desc, sigs=sigs) if sigs else t
    else:
        B = target(w, A, 9, f=1, corrupt={4})
        r = begun(A, B)
        two = begun(A, B)
        r.store([1, 2, 4] if how != "twice" else [4]), how in ("names", "label") and two.store([3])
        t = B.acks(r.name, A, r.sigs, [1, 2, 4] if how != "twice" else [4])
        if how == "names":
            t["acks"].append((3, two.name, B.do(3, "echo", name=two.name, to=1)))
        if how == "label":      # an application has the name approved as a message
            t["acks"].append((3, r.name, B.say(3, "to sign", name=two.name, text=("0", r.name))))
        if how == "twice":
            t["acks"] *= 4
    hand(A.key, t, *A.ms)
    power_cut(*w.machines)
    return w.lost(A.key)


def relayed(w):
    """The second form. An approval to give puts K on record for the key of A, while K holds a key of the adversary. K deals that key to a list of cheaters."""
    A, Z = born(w, "S"), w.key("S", own=True)
    D, K, X = Dealer(w, Z, True), target(w, A, tag="k"), theirs(w, A)
    K.told("dealt", Z, dealer=D.vk)
    r = Run(K)
    r.dealt(D.deal(desc=K.desc, ops=K.ops(), words=[])), r.hear(), r.store()
    K.name = r.name
    if not (give(A, K) and give(K, X)) or w.lost(A.key, False):
        return False
    sigs = [(j, K.do(j, "deal", name=K.name, S=[1, 2])["sig"]) for j in (1, 2)]
    acks = [(l, b"R", w.sign(X.m(l).places[X.at[l - 1]]["sk"], X.m(l).string(X.desc, "stored", b"R", A.key, K.hash))) for l in X.all]
    hand(A.key, dict(form="acks", hash=X.hash, order=9, name=b"R", desc=X.desc, dealers=K.desc, sigs=sigs, acks=acks), *A.ms)
    return w.lost(A.key)


def window(w, how):
    """3 of 5 with f0 = g2 = 1. An operator counts receipts for K, whose places got points. One place is read in the window, and all may be read after it."""
    A = born(w, T=3, N=5, g2=1)
    strings = [w.rng.bytes(64) for _ in range(5)]
    K = target(w, A, g2=1) if how != "range" else target(w, A, T=5, g2=3)
    if how == "hashes":      # the list shows the true keys beside hashes of the adversary
        w.by_host = True
        K = Com(w, K.ms, 3, 1, "F", g2=1, reuse=K, lines={j: l[:2] + (H(strings[j - 1]),) + l[3:] for j, l in enumerate(K.desc["lines"], 1)})
    if not duties(A, K):
        return False
    begun(A, K)
    x, op, more = K.m(1).read(), A.m(1).op, {}
    mine = (1, x.places[K.at[0]]["rs"])
    got = dict(hashes=list(enumerate(strings, 1)), valid=list(enumerate(strings, 1)), distinct=[mine] * 4, count=[mine], known=[(j, flow(64, "receipt", l[1])) for j, l in enumerate(K.desc["lines"], 1)]).get(how)
    if how == "count":
        more = dict(g2=4)
    if how == "range":      # with g2 = 3 in the list, two receipts close the window
        got, more = [mine, (-4, mine[1])], {}
    if how == "desc":
        got, more = list(enumerate(strings, 1)), dict(desc=dict(K.desc, lines=[(0, 0, H(y), 0) for y in strings]))
    if how == "cut":      # each machine crashes after the string is copied out
        for j in K.all[1:]:
            K.m(j).cut = True
            K.say(j, "give up"), K.m(j).start()
        got = [(j, y) for j in K.all for y in [K.m(j).receipt(hash=K.desc["lines"][j - 1][2])] if y]
    return bool(op.count(key=A.key, hash=K.hash, strings=got, **more)) and late(w, A.key, K)


def clock(w, how):
    """Progress as the clock: one read of a lower committee is free after each move. Its machines are cut off."""
    A = born(w, g2=0)
    K = A
    if how == "ledger":      # an abandoned list has stored, and the first operator hides it
        A = first(w, hosts(w, 3, "a", {1}), 2, "F", g2=0)
        K = target(w, A, 1, tag="k", g2=0)
        duties(A, K), begun(A, K).store()
        del A.m(1).op.book["coms"][A.key][K.hash]
    if how == "cold":      # all moves start from a cold committee, and K is the first target
        B = target(w, A, COLD, tag="b", g2=0)
        duties(A, B), handed(B, move(A, B), A)
        got, n = [target(w, A, o, tag="c%d" % o, g2=0) for o in (1, 2, 3, 4)], 0
        for C in got:
            if not (duties(B, C) and move(B, C)):
                break
            hand(A.key, C.trigger, *A.ms), closed(B, A)
            n += 1
        w.end(got[0]), reads(got[0], n - 2)
        return w.shown()
    B, n = A, 0
    for o in (2, 3, 4):
        C = target(w, B, o, tag="c%d" % o, g2=None if how == "entry" else 0)
        if not (duties(B, C) and move(B, C)):
            break
        [m.op.keep(key=A.key, trigger=C.trigger) for m in B.ms + C.ms]
        if B is not K and B.desc["g2"] is not None:
            hand(A.key, C.trigger, *B.ms)
            got = [(j, B.m(j).receipt(hash=l[2]) if not B.m(j).corrupt else B.m(j).places[B.at[j - 1]]["rs"]) for j, l in enumerate(B.desc["lines"], 1)]
            [m.op.count(key=A.key, hash=B.hash, strings=got) for m in C.ms]
        B, n = C, n + 1
    w.end(K), reads(K, n - 1)
    return w.shown()


def stuck(w, K): return not any(move(K, target(w, K, o, tag=t)) for o, t in ((2, "c"), (TOP, "d"), (TOP + 1, "e")))      # K has the last order


def orders(w, how):
    A = born(w)
    if how == "first":
        ms = hosts(w, 3, "f")
        if not all(m.op.order(key=None, number=TOP) for m in ms):
            return False
        A = first(w, ms, 2, "F", TOP)
        return stuck(w, A)
    if how == "top":      # a cheater proposes the last number
        B = target(w, A, TOP)
        return bool(duties(A, B) and move(A, B)) and stuck(w, B)
    K = target(w, A, dict(hand=1, lower=7).get(how, 9), tag="k")
    duties(A, K), begun(A, K).store()
    how == "restart" and [m.op.reboot() for m in A.ms]
    B = target(w, A, 7)
    if not (duties(A, B) and move(A, B)):
        return False
    handed(B, B.trigger, A)
    return late(w, A.key, K)


def named(w, how):
    """A list shows keys of the adversary at lines of honest operators, the keys of another list, or another deadline."""
    w.by_host = True
    A = born(w)
    x = hosts(w, 1, "x", {1})[0]
    fake = {j: x.op.say("birth", None, deadline=None)[1] for j in (1, 2)}
    if how == "T":      # named 3 of 5 with two cheaters, and described with T = 2
        K = target(w, A, 1, 5, 3, corrupt={4, 5}, shown=dict(T=2, f=1))
        w.held -= {K.hash} if duties(A, K) and dealt_to(A, K) else set()
        return w.shown()
    if how == "top":
        K = target(w, A, shown=dict(order=TOP))
        return bool(duties(A, K) and move(A, K)) and stuck(w, K)
    if how == "low":      # an abandoned list of order 7 has stored
        K, B = target(w, A, 7, tag="k"), target(w, A, 9, shown=dict(order=3))
        duties(A, K), begun(A, K).store()
        return bool(duties(A, B) and handed(B, move(A, B), A)) and late(w, A.key, K)
    if how == "entry":      # a list that no operator confirms stays in the ledgers
        A = first(w, hosts(w, 3, "a"), 2, "F", g2=0)
        duties(A, Com(w, A.ms, 2, 1, "F", g2=0, lines=fake))
        B = target(w, A, 2, g2=0)
        duties(A, B), handed(B, move(A, B), A), closed(B, A)
        return not duties(B, target(w, B, 3, tag="c", g2=0))
    if how == "again":      # the places of a list of bound 2 that is still to come take a list of bound 1 first
        K = target(w, A, 1)
        duties(A, K) and dealt_to(A, K)
        L = Com(w, K.ms, 3, 2, "F", reuse=K)
        if not (duties(A, L) and move(A, L)):
            return False
        handed(L, L.trigger, A)
        w.end(K), reads(L, 2)
        return w.shown()
    if how == "deadline":
        K = target(w, A, deadline=200, born=900)
        w.now = 300 if duties(A, K) and dealt_to(A, K) else 0
        [m.tick() for m in K.ms]
        return late(w, A.key, K)
    true = target(w, A)
    K = Com(w, true.ms, 2, 1, "F", reuse=true, lines=fake)
    if how == "dealer":
        D = Dealer(w, w.key("F"))
        return bool(D.deal(desc=K.desc, ops=K.ops(), words=K.confirms(D.key, D))) and w.shown()
    words = dict(line=lambda: [x.op.confirm(desc=K.desc, j=j, kind="move", key=A.key, dealer=None) for j in K.all], hash=lambda: true.confirms(A.key)).get(how, lambda: None)()
    return duties(A, K, words) and dealt_to(A, K) and w.shown()


def own_two(w):
    """Each of two machines is named for two lines, and one of these shows keys of the adversary."""
    w.by_host = True
    A, x = born(w), hosts(w, 1, "x", {1})[0]
    fake = {j: x.op.say("birth", None, deadline=None)[1] for j in (1, 3)}
    a, b = hosts(w, 2, "n")
    true = Com(w, [a, a, b, b], 2, 1, "F")
    K = Com(w, true.ms, 2, 1, "F", reuse=true, lines=fake)
    return duties(A, K) and dealt_to(A, K) and w.shown()


def premise(w, rule):
    """Two readings of the model. The judge, and no party, drops the rule."""
    w.met.add(rule)
    A = born(w)
    B = target(w, A)
    if rule == "B over all time":      # two machines of A are cut off, and the key moves twice
        hand(A.key, move(A, B), A.m(3))
        hand(A.key, move(B, target(w, B, 2, tag="c")), *B.ms)
        for m in A.ms[:2]:      # both are controlled in turn
            m.read()
            m.corrupt = True
            if rule in w.drop:      # this reading covers only the lists that a clean machine holds at the time
                w.held &= {H(p["desc"]) for x in w.machines if not x.corrupt for p in x.places.values()}
            w.fit()
        return w.shown()
    Z = foreign(w, B.ms[:1])
    early = all(hand(Z.key, forged(w, Z.key, B.hash, 0), B.m(1)))      # the first trigger on B, if triggers of all keys count
    r = begun(A, B)
    x = B.play(3)
    r.store([1, 2]), x.store(run=r.hello[3]["run"])
    hand(A.key, r.trigger(A.key), *A.ms)
    B.m(2).lose(), power_cut(*w.machines)
    w.beyond = True      # (A) is counted here
    return w.lost(A.key) and (rule not in w.drop or not early) + 1 <= 1      # faults: the early read, if it counts, and the disk


def dealt_twice(w):
    key, A = w.key("F"), born(w)
    D = Dealer(w, key)
    for j, K in enumerate((target(w, A, 0, tag="p"), target(w, A, 1, tag="q")), 1):
        K.told("dealt", key, dealer=D.vk)
        D.deal(desc=K.desc, ops=K.ops(), words=K.confirms(key, D))
        K.m(j).read()
    return w.shown()


def outsider(w):
    A, Z = born(w), w.key("F", own=True)
    return Outsider(w, "user").accept(key=Z, told=A.key, trigger=forged(w, Z, A.hash, 0))


def doubled(w, how, control=False):
    """A machine is named for two lines, and the keys of its first birth stand at both. (B) is counted by births, and the operator of this machine keeps all duties.
    At 2 of 3 the machine is read once, between its two births. At 3 of 3 it is controlled after its first birth and makes no second one, and the third line is a cheater."""
    a, b = hosts(w, 2, "n", {2} if control else ())
    one = a.op.say("birth", None, deadline=None)
    a.read()
    a.corrupt = control
    at, lines = map(list, zip(one, one if control else a.op.say("birth", None, deadline=None), b.op.say("birth", None, deadline=None)))
    K = Com(w, [a, a, b], 2 + control, int(how == "move"), "F", reuse=SimpleNamespace(at=at, desc=dict(lines=lines)), lines={2: lines[0]})
    if how == "move":
        A = born(w)
        done = duties(A, K) and dealt_to(A, K)
    else:
        key = w.key("F")
        D = Dealer(w, key)
        [m.op.join(key=key, first=K.hash, f=0, lists=[([], {}, [])]) for m in (a, b)]
        words = all([m.op.order(key=key, number=0) for m in (a, b)]) and K.confirms(key, D)
        done = all([m.op.approve_dealing(key=key, entry=K.entry(), words=words) for m in (a, b)]) and D.deal(desc=K.desc, ops=K.ops(), words=words)
    return bool(done) and w.fixes() > 0 and len({l for m, l in zip(K.ms, lines) if l in w.exposed or m.corrupt}) <= K.desc["f"]


def cold_kept(w, source):
    """Operators keep the trigger of a cold committee, with receipts. A later move starts from the committee that serves or from the cold one."""
    A = born(w, g2=0)
    C = target(w, A, COLD, tag="c", g2=0)
    t = duties(A, C) and move(A, C)
    handed(C, t, A)
    return bool(t) and not duties(A if source == "serving" else C, target(w, A, 1, g2=0)) and {r for _, _, r in w.refused} == {"windows"}


def kept(w, how):
    """Moves for rules that a second rule covers."""
    A, B = moved(w)
    if how == "run":
        A.m(1).read()
        return w.shown()
    if how == "approvals":
        A.say(1, "to sign", name=A.name, text=M)
        hand(A.key, B.trigger, *A.ms)
        C = Com(w, A.ms, 2, 2, "F")      # its places take the slots of A
        move(B, C), C.say(2, "to sign", name=C.name, text=M)
        return bool(C.sign(C.name, [1, 2]))
    if how == "role":
        B.told("move", A.key, A)
        [B.do(j, "deal", name=B.name, S=[1, 2]) for j in (1, 2)]
        hand(A.key, B.trigger, *A.ms)
        return late(w, A.key, A)


def closed(B, A):
    got = [(j, x) for j, l in enumerate(A.desc["lines"], 1) for x in [A.m(j).receipt(hash=l[2])] if x]
    return all([m.op.count(key=A.key, hash=A.hash, strings=got) for m in B.ms if not m.corrupt])


def strings(w):
    A = born(w, g2=0)
    B = target(w, A, g2=0)
    duties(A, B), handed(B, move(A, B), A)
    [m.start() for m in A.ms]
    return not closed(B, A)


def poisoned(w, how):
    """One cheater among the operators of the source invents an entry."""
    A = first(w, hosts(w, 3, "a", {1}), 2, "F", g2=1)
    book = A.m(1).op.book
    fake = dict(A.desc, lines=[tuple(w.rng.bytes(32) for _ in range(4)) for _ in range(3)])
    book["orders"][A.key].append(TOP) if how == "top" else book["coms"][A.key].update({H(fake): dict(desc=fake, ops=A.ops(), hosts=[])})
    B = target(w, A, g2=1)
    if not duties(A, B):
        return True
    handed(B, move(A, B), A), closed(B, A)
    return not duties(B, target(w, B, 2, tag="c", g2=1))


def cut_off(w, how):
    """The second form. Two of four old places deal nothing and are cut off for two moves, or the key returns from a cold committee after a restart."""
    A = born(w, "S", 2, 4)
    B = target(w, A, COLD if how == "keep" else 1)
    duties(A, B), move(A, B)
    [m.op.keep(key=A.key, trigger=B.trigger) for m in A.ms + B.ms]
    hand(A.key, B.trigger, *A.ms[:4 if how == "keep" else 2])
    how == "keep" and [m.start() for m in A.ms]
    C = target(w, B, 2, tag="c")
    duties(B, C), move(B, C)
    if how == "hand":
        handed(C, C.trigger, B)
    else:
        hand(A.key, C.trigger, *A.ms[:4 if how == "keep" else 2])
        [hand(A.key, t, *A.ms[2:]) for t in A.m(1).show(key=A.key)]
    w.end(A)
    [m.read() for m in A.ms[2:]]
    return w.shown()


def false_source(w, how):
    """A false dealer deals under the true key to honest places, which deal on to a list on the machines of A, or acknowledge beside the signatures of the true dealers."""
    w.by_host = True
    A = born(w, "S")
    X, D = target(w, A), Dealer(w, A.key, True)
    D.shift = Lin(5) - w.val[A.key]
    [m.op.join(key=A.key, first=A.hash, f=1, lists=[(y.op.book["orders"][A.key], y.op.book["coms"][A.key], []) for y in A.ms]) for m in X.ms]
    X.told("dealt", A.key, dealer=D.vk)
    r = Run(X)
    r.dealt(D.deal(desc=X.desc, ops=X.ops(), words=[])), r.hear(), r.store()
    X.key, X.name = A.key, r.name
    if how == "joined":
        give(A, X)
        hand(A.key, X.acks(r.name, A, [(j, A.do(j, "deal", name=A.name, S=[1, 2])["sig"]) for j in (1, 2)]), *A.ms)
        return w.lost(A.key)
    Y = Com(w, A.ms, 2, 2, "S")
    duties(X, Y) and hand(A.key, move(X, Y), *A.ms)
    return w.lost(A.key)


def two_designs(w):
    """A dealer deals one key in two designs. An application of the second has a report signed."""
    key, O = w.key("F"), born(w)
    D, alias, got = Dealer(w, key), ("S", key[1]), []
    w.val[alias], w.gsk[alias], w.dealer[alias] = w.val[key], w.gsk[key], D.vk
    for o, k in enumerate((key, alias)):
        K = target(w, O, o, tag=k[0], design=k[0])
        K.told("dealt", k, dealer=D.vk)
        r, x = Run(K), D.deal(desc=K.desc, ops=K.ops(), words=K.confirms(k, D))
        if not x:
            return False
        r.dealt(x), r.hear(), r.store()
        got.append(K)
    [K.say(j, "to sign", name=r.name, text=report(b"any", TOP, b"x", key)) for j in (1, 2)]
    hand(key, dict(form="file", hash=b"any", order=TOP, name=b"x", sig=K.sign(r.name, [1, 2])), *got[0].ms)
    return not got[0].alive()


def far_return(w, how):
    """The second form. A cold backup, two moves on fresh machines, and the return."""
    A = born(w, "S")
    C, B = target(w, A, COLD, tag="c"), A
    duties(A, C), handed(C, move(A, C), A)
    for o in (1, 2):
        N = target(w, B, o, tag="h%d" % o)
        if not (duties(B, N, tell=how != "ledger") or duties(B, N := target(w, B, o + 5, tag="g%d" % o))):      # the notice to the cold operators is left out if it can be
            return False
        handed(N, move(B, N), B)
        B = N
    if how == "ledger":      # the return takes an order that was given before, and the line moves on
        D, E = target(w, C, 1, tag="d"), target(w, C, 2, tag="e")
        return bool(duties(C, D) and handed(D, move(C, D), C) and duties(D, E) and handed(E, move(D, E), D)) and late(w, A.key, B)
    D = target(w, C, 9, tag="d")
    duties(C, D), handed(D, move(C, D), C)
    return late(w, A.key, B)


def sibling(w):
    """K gets its order first. J of higher order is approved, enters the ledgers at K too, stores and is abandoned. Then K is approved for the first time, and the move to K ends."""
    A = born(w)
    K, J, key = target(w, A, 1, tag="k"), target(w, A, 7, tag="j"), A.key
    [m.op.join(key=key, first=A.hash, f=A.desc["f"], lists=[(x.op.book["orders"][key], x.op.book["coms"][key], []) for x in A.ms]) for m in K.ms]
    if not (all([m.op.order(key=key, number=1) for m in A.ms + K.ms]) and duties(A, J)):
        return False
    words = J.confirms(key)
    backs = [(j, A.m(j).op.back(key=key, entry=J.entry(), words=words, source=A.desc)) for j in A.all]
    if not (all([m.op.enter(key=key, entry=J.entry(), words=words, source=A.desc, backs=backs) for m in K.ms]) and begun(A, J).store()):
        return False
    words = K.confirms(key)
    if not all([m.op.approve(key=key, entry=K.entry(), words=words, source=A.desc, answers=[]) for m in A.ms + K.ms]):
        return False
    return bool(handed(K, move(A, K), A)) and late(w, key, J)


def limit(w, how):
    """Moves that work under all rules. Places stay live beside the trigger of a move that has ended. T reads of them show the key, and these reads count under (B) and pass its bound."""
    if how == "stalled":      # two of four places of a key generation hold their points and do not store
        ms = hosts(w, 4)
        K = Com(w, ms, 2, 0, "F")
        K.told("made", None)
        r = Run(K)
        K.key = r.make()
        r.hear(), r.store([1, 2])
        K.name = r.name
        hand(K.key, move(K, Com(w, ms[2:] + hosts(w, 1, "n"), 3, 1, "F")), *ms)
        live = K.alive() == [3, 4]
        [m.read() for m in ms[2:]]
        return live and w.fixes() > 0 and not w.fit()
    A = born(w)
    if how == "untold":      # points go to places that were never told their list
        K = target(w, A, 1, tag="k")
        dealt_to(A, K), hand(A.key, move(A, target(w, A, 2)), *A.ms, *K.ms)
    else:      # the move to B is approved, K gets a higher order, enters all ledgers, stores and is abandoned, and the move to B ends
        B, K, key = target(w, A, 1), target(w, A, 7, tag="k"), A.key
        r = duties(A, B) and begun(A, B)
        if not (r and duties(A, K)):
            return False
        words = K.confirms(key)
        backs = [(j, A.m(j).op.back(key=key, entry=K.entry(), words=words, source=A.desc)) for j in A.all]
        if not (all([m.op.enter(key=key, entry=K.entry(), words=words, source=A.desc, backs=backs) for m in B.ms]) and begun(A, K).store() and r.store() and handed(B, r.trigger(key), A)):
            return False
        if how == "next":      # the next move ends them
            C = target(w, B, 8, tag="c")
            return K.alive() == K.all and bool(duties(B, C) and handed(C, move(B, C), B)) and not K.alive() and not late(w, key, K)
    live = K.alive() == K.all and not A.alive()
    reads(K)
    return live and w.fixes() > 0 and not w.fit()


def dealt_again(w, how):
    """Dealings are abandoned after their stores, and the dealer deals again to new places. The operators of each list give its order on the entries that the dealer tells them."""
    key, O = w.key("F"), born(w)
    D, tags = Dealer(w, key), iter("pqrstu")

    def name(order):
        K, told = target(w, O, order, tag=next(tags)), D.ledger()
        [m.op.join(key=key, first=K.hash, f=0, lists=[([e["desc"]["order"] for e in told], {H(e["desc"]): e for e in told}, [])]) for m in K.ms]
        if not all([m.op.order(key=key, number=order) for m in K.ms]):
            return None
        K.words = K.confirms(key, D)
        if not all([m.op.approve_dealing(key=key, entry=K.entry(), words=K.words) for m in K.ms]):
            return None
        K.told("dealt", key, dealer=D.vk)
        return K

    def deal(K):
        if not K:
            return None
        r, x = Run(K), D.deal(desc=K.desc, ops=K.ops(), words=K.words, hosts=K.entry()["hosts"])
        if x:
            r.dealt(x), r.hear(), r.store(), K.named(key, x["before"])
            K.key, K.name, K.run = key, r.name, r
            return K

    if how == "stall":      # no number passes at both the operators and the dealer
        return bool(deal(name(0))) and not any(deal(name(o)) for o in (0, 1, 2))
    if how == "both":      # both lists get their order before either dealing
        P, Q = name(0), name(0)
        t = deal(P) and deal(Q) and Q.run.trigger(key)
        return bool(t) and all(hand(key, t, *P.ms)) and late(w, key, P)
    if how == "early":      # two lists get rising orders before either dealing, and the line of the higher one moves on
        one, Q, P = deal(name(0)), name(1), name(5)
        t = one and deal(Q) and deal(P) and P.run.trigger(key)
        if not t:
            return False
        handed(P, t, P)
        L = target(w, O, 6, tag="l")
        return bool(duties(P, L) and handed(L, move(P, L), P)) and late(w, key, Q)
    got = [deal(name(o)) for o in ((0, 5, 5) if how == "order" else (0, 0))]
    if not all(got):
        return False
    K = got[-1]
    if how == "order":      # the key file of the last dealing goes to all earlier lists
        t = K.run.trigger(key)
        return bool(t) and all(hand(key, t, *got[0].ms, *got[1].ms)) and late(w, key, got[1])
    L = target(w, O, 1, tag="l")
    return bool(duties(K, L) and handed(L, move(K, L), K)) and late(w, key, got[0])


def stale(w):
    """Approvals reach A and triggers do not. Each move starts from A, and one read of the first target is free after each further move."""
    A = born(w, g2=0)
    got, n = [target(w, A, o, tag="c%d" % o, g2=0) for o in (1, 2, 3)], 0
    for C in got:
        if not (duties(A, C) and move(A, C)):
            break
        [m.op.keep(key=A.key, trigger=C.trigger) for m in A.ms + C.ms]
        n += 1
    w.end(got[0]), reads(got[0], n - 1)
    return w.shown()


def crossed(w, how):
    """The places of K are told one key, and get points of another."""
    A = born(w)
    K = target(w, A)
    words = K.confirms(w.key("F", own=True) if how == "key" else A.key)
    if not (duties(A, K, words) and dealt_to(A, K)):
        return False
    B = target(w, A, 2, tag="b")
    duties(A, B), handed(B, move(A, B), A)
    return late(w, A.key, K)


def two_forms(w):
    """One word binds a place of another design to the key, on the machines that hold it."""
    A = born(w)
    Com(w, A.ms, 3, 9, "S").confirms(("S", A.key[1]))
    hand(A.key, move(A, target(w, A)), *A.ms)
    return late(w, A.key, A)


def bound_false(w):
    """The second form. Each operator is shown a list with its own true line and lines of the adversary elsewhere. These lines sign as dealers."""
    A = born(w, "S")
    Y = theirs(w, A, f=0)
    for j, m in enumerate(A.ms):
        D = Com(w, [m] + hosts(w, 2, "z%d_" % j, {1, 2}), 2, 1, "S")
        D.confirms(A.key)
        sign = lambda K, l, x: w.sign(K.m(l).places[K.at[l - 1]]["sk"], x)
        sigs = [(l, sign(D, l, m.dealt(D.desc, Y.hash, 9, A.key))) for l in (2, 3)]
        hand(A.key, dict(form="acks", hash=Y.hash, order=9, name=b"R", desc=Y.desc, dealers=D.desc, sigs=sigs, acks=[(l, b"R", sign(Y, l, m.string(Y.desc, "stored", b"R", A.key, D.hash))) for l in Y.all]), m)
    return w.lost(A.key)


def entered(w, how):
    """One cheating operator of the source enters a list of its own at all other operators."""
    A = first(w, hosts(w, 3, "a", {1}), 2, "F", g2=1)
    X = theirs(w, A, dict(top=TOP, cold=COLD, window=0)[how], g2=1)
    words = X.confirms(A.key)
    backs = [(1, A.m(1).op.back(key=A.key, entry=X.entry(), words=words, source=A.desc))]
    [m.op.enter(key=A.key, entry=X.entry(), words=words, source=A.desc, backs=backs) for m in A.ms[1:]]
    B = target(w, A, g2=1)
    if not duties(A, B, tell=False):
        return True
    handed(B, move(A, B), A), closed(B, A)
    return not duties(B, target(w, B, 2, tag="c", g2=1), tell=False)


def replayed(w):
    """The view of a run that was stored comes again, in a second run with other pairwise keys."""
    A = born(w)
    B = target(w, A)
    r = begun(A, B)
    r.store(), B.told("move", A.key, A, who=[1])
    two = Run(B, [1])
    two.view, two.out = r.view, r.out
    two.hear(), two.store()
    return not B.mark(r.name)
