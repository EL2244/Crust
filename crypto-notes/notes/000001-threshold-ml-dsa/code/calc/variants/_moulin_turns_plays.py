"""Plays for moulin_turns_inputs.py. Each gives True if the move worked."""
from _moulin_turns_lead import *

K1, K2, K3 = "abcd", "abef", "abeg"
FAR = 10 ** 6
def line(w, k, x): return [l[0] for l in w.lists[k]].index(x) + 1
def everyone(w, k, side): return [(side, j + 1) for j in range(len(w.lists[k]))]
def mute(*acts): return lambda a, b, act, m: b.corrupt and act in acts
def attempts(w, p): return sum(len(r.get("left", ())) for r in w.live(p))


def batch(w, k, x, size=4, name=None, ready=False, **more):
    """The fallen place x of k invites to a batch. It gives the task and the channels if all honest places admit."""
    L = w.driver(k, x)
    inv = dict(kind="batch", old=w.desc(k), new=None, name=name or w.name, size=size, salt=L.fresh())
    chans = L.invite(inv, everyone(w, k, "old"), w.desc(k), **more)
    if all(("old", p.i) in chans for p in w.honest(k)):
        return (L.run(inv, chans, [j for _, j in chans])[0] if ready else inv), chans


def move(w, old, new, x, ticket, name=None, to=None, hold=False, stop=False, **more):
    """The fallen place x of new drives a resharing, and hands the confirmations to the lines in to, or holds them back."""
    L = w.driver(new, x)
    inv = dict(kind="move", old=w.desc(old), new=w.desc(new), name=name or w.name, ticket=ticket, salt=L.fresh())
    chans = L.invite(inv, everyone(w, new, "new") + everyone(w, old, "old"), w.desc(new), **more)
    S, S2 = [j for d, j in chans if d == "old"], [j for d, j in chans if d == "new"]
    if stop or len(S) < sizes(inv["old"])[1] or len(S2) < sizes(inv["new"])[1]:
        return None
    task, silent = L.run(inv, chans, S, S2, w.pk)
    confs = {} if silent else L.confirm(task, chans)
    if len(confs) >= sizes(inv["old"])[1]:
        go = lambda: L.hand(task, chans, confs, to)
        return go if hold else go() or True


def keygen(w, x):
    L = w.driver(K1, x)
    inv = dict(kind="keygen", old=w.desc(K1), new=None, name=None, salt=L.fresh())
    chans = L.invite(inv, everyone(w, K1, "old"), w.desc(K1))
    return len(chans) == 4 and H(L.run(inv, chans, [1, 2, 3, 4])[0])


def burst(net, how):
    """A second batch inside the bar of the first. The fallen rank 0 names a later time, asks for no attempts, waits one period after eight attempts, names another sharing, or brings a signature that moves the base."""
    w = World(net, [K1], [(K1, "a")], leads=False, step=how == "height", pi=8)
    other = w.plant(K1)
    w.to(5 if how != "height" else 1)
    first = batch(w, K1, "a", dict(size=8, zero=0).get(how, 4), ready=True, time=w.time)
    more = dict(time=w.time + 100) if how == "time" else dict(name=other) if how == "name" else dict(size=0) if how == "zero" else {}
    if how == "size":
        w.time += 8
    if how == "height":
        task, chans = first
        L, d = w.driver(K1, "a"), H(w.blocks[1])
        sig = w.I.sign(task, w.pk, framed(w.st, 1, d), 0, L.phase(task, chans, w.pk, 1, 0))
        more = dict(newest=dict(height=1, digest=d, sig=sig, pk=w.pk))
    return first and batch(w, K1, "a", **more)


def far(net, how):
    """A signature on a far height closes all ranks. It is junk, or made under a key of the fallen place, or a true one that comes with the string on which it verifies."""
    w = World(net, [K1], [(K1, "d")]).to(9)
    old, (sk, pk), d = w.p[K1, "d"].held, net.pair("sig"), H("no block")
    m = dict(height=FAR, digest=d, sig=H("junk"), pk=w.pk) if how == "junk" else dict(height=FAR, digest=d, sig=net.sign(sk, framed(w.st, FAR, d)), pk=pk) if how == "key" else \
        dict(old, height=FAR, M=framed(w.st, old["height"], old["digest"]))
    [p.signature(**m) for p in w.honest(K1)]
    return w.to(47).signed[-1][0] == 7


def older(net):
    """An older signature opens the rank of a place whose turn is over."""
    w = World(net, [K1], [(K1, "b")]).to(9)
    old = w.p[K1, "b"].held
    w.to(19)
    return w.signed[-1][0] == 15 and batch(w, K1, "b", newest=old)


def unheard(net):
    """Nobody cheats. The network drops signatures to two places and their requests, so they first see a signature beside the next invitation."""
    w = World(net, [K1])
    w.cut = lambda a, b, act, m: act == "signature" and b.name in "cd" or act == "answer" and a.name in "cd" and w.height > 6
    return w.to(16).failed() > 0


def withheld(net, how):
    """A fallen rank signs, and the next honest rank does not see the signature. In the second play the network also drops the requests of this rank."""
    w = World(net, [K1], [(K1, "b")])
    w.cut = lambda a, b, act, m: act == "invite" and a.name == "a" and w.height < 12 or how != "late" and act == "answer" and a.name == "c" and w.height > 6
    task, chans = batch(w.to(9), K1, "b", ready=True)
    d = H(w.blocks[7])
    sig = w.I.sign(task, w.pk, framed(w.st, 7, d), 0, w.driver(K1, "b").phase(task, chans, w.pk, 7, 0))
    [p.signature(height=7, digest=d, sig=sig, pk=w.pk) for p in w.of(K1, "ad")]
    return not w.to(13).p[K1, "c"].held if how == "late" else not [h for h, _ in w.to(47).signed if h > 7]


def outside(net, how):
    """The fallen place has rank 3 of four, which is out of range. It names rank 0 in its invitation, or invites at the height at which a rank 3 would open."""
    w = World(net, [K1], [(K1, "d")], leads=False)
    return batch(w.to(9), K1, "d", rank=0) if how == "copy" else batch(w.to(13), K1, "d")


def stray(net, how):
    """Rank 0 is honest and all are timely, unless the network drops the requests at block 2. The fallen rank 1 tries in each step to have a further sharing stored, in one play with a higher top in its invitation."""
    w = World(net, [K1, K2], [(K2, "b")], epochs=1)
    w.cut = lambda a, b, act, m: how == "dropped" and act == "answer" and w.height == 2
    w.hook = lambda: move(w, K1, K2, "b", ("b", 0), **({"top": 2} if how == "top" and w.height < 2 else {}))
    return w.to(6).rows(K2) > 1


def late_rank(net, how):
    """Fallen places hold ranks 0 to 2 of ten and stay silent, and rank 3 opens only after the next last block. The target stays, or each last block names new voters and a new target."""
    plan = ["abcdefghij%d" % e for e in range(2 if how == "named" else 7)]
    bad = [(k, "abcdefghij"[max(e - 2, 0) + a]) for e, k in enumerate(plan) if e for a in (0, 1, 2)]
    w = World(net, plan, bad, D=3, epochs=5, held_back=how == "named").to(39)
    return not any(w.moved(k) for k in plan[1:])


def large(net, how):
    """More attempts in memory than the batch size plus four for each further rank, while the ranks are those of one epoch. The network drops all approvals."""
    w, most = World(net, [K1], [(K1, "b" if how == "rank" else "a")], leads=how == "rank", pi=1 if how == "many" else 2), [0]
    w.cut = lambda a, b, act, m: act == "approve"

    def hook():
        batch(w, K1, "b" if how == "rank" else "a", dict(size=32, rank=8, many=4)[how], ready=True)
        most.append(attempts(w, w.p[K1, "c"]))
    w.hook = hook
    w.to(12)
    return max(most) > 12


def crowd(net):
    """The fallen rank 0 of the key job invites as often as it may."""
    w = World(net, [K1, K2], [(K2, "a")])
    w.hook = lambda: move(w, K1, K2, "a", ("a", w.p[K2, "a"].lasts(w.height)[-1]), stop=True)
    return not w.to(47).moved(K2)


def sides(net, how):
    """At a launch each place stands on both sides. Inside one bar each place echoes a task on another invitation, or a second task on the new side, before it has stored or after both sides have ended.
    In the plays "half" and "alone" the place at line 2 does so after it has stored, while its old side has not confirmed or was never invited."""
    w = World(net, [K1], [(K1, "a")], leads=False, begun=False, pi=4).to(1)
    name = keygen(w, "a")
    w.time += 4
    L, K, four, pk = w.driver(K1, "a"), w.desc(K1), (1, 2, 3, 4), w.I.key(name)
    inv = [dict(kind="move", old=K, new=K, name=name, ticket=("a", 0), salt=L.fresh()) for _ in range(2)]

    def echoed(x, side, lines=four):
        chans = L.invite(x, [(side, j) for j in lines], K)
        return len(L.each(x, chans, list(chans), "task", task=dict(inv=x, S=four, S2=four, pk=pk, salt=L.fresh()))) == len(lines)
    if how in ("half", "alone"):
        S = four if how == "half" else (1, 3, 4)
        chans = L.invite(inv[0], everyone(w, K1, "new") + [("old", j) for j in S], K)
        task, _ = L.run(inv[0], chans, S, four, pk)
        L.hand(task, chans, L.each(inv[0], chans, [("old", j) for j in (1, 3, 4)], "confirm"), [2])
        return bool(w.p[K1, "b"].disk) and echoed(inv[0], "new", [2])
    if how == "stored":
        chans = L.invite(inv[0], everyone(w, K1, "new") + everyone(w, K1, "old"), K)
        task, _ = L.run(inv[0], chans, four, four, pk)
        L.hand(task, chans, L.confirm(task, chans))
    first = all(p.disk for p in w.honest(K1)) if how == "stored" else echoed(inv[0], "new")
    return first and (echoed(inv[1], "old") if how == "other" else echoed(inv[0], "new"))


def launch(net, pi=2):
    """Nobody cheats, and a launch gives no signature in six epochs. At pi = 8 the bar of a key generation lasts an epoch."""
    return not World(net, [K1], begun=False, pi=pi, size=4).to(47).signed


def replay(net):
    """The network hands a recorded invitation to a place that has restarted."""
    w, kept = World(net, [K1]), []
    w.cut = lambda a, b, act, m: act == "invite" and b.name == "c" and kept.append(m)
    w.to(6).p[K1, "c"].start()
    return w.p[K1, "c"].invite(**kept[0])


def overdue(net):
    """The network holds an invitation back for four blocks."""
    w, kept = World(net, [K1]), []
    w.cut = lambda a, b, act, m: b.name == "c" and (act == "signature" or act == "invite" and not kept.append(m)) or a.name == "c" and act == "answer" and w.height > 6
    return w.to(10).p[K1, "c"].invite(**kept[0])


def silent_launch(net):
    """A fallen place is silent after the task of each resharing."""
    w = World(net, [K1], [(K1, "a")], begun=False, size=4, E=16, epochs=5)
    w.cut = lambda a, b, act, m: b.corrupt and act == "task" and m["task"]["inv"]["kind"] == "move"
    return not w.to(79).signed


def outage(net):
    """Nobody cheats, and two old places are out of reach for three epochs, in which two honest ranks invite on more than four tickets."""
    w = World(net, [K1, K1, K2], epochs=10)
    w.cut = lambda a, b, act, m: 7 <= w.height < 31 and b in w.of(K1, "cd") and act != "answer"
    return not w.to(79).moved(K2)


def crash(net):
    """The honest rank 1 has answered round 9. The network drops the confirmations to the new places, and the host of this rank restarts. The fallen rank 0 starts nothing."""
    w, at = World(net, [K1, K2], [(K2, "a")], E=24, epochs=2, held_back=True), []
    w.cut = lambda a, b, act, m: act == "store" and (at.append(w.height) or at[0] == w.height)
    w.asleep(19).hook = lambda: at and w.height == at[0] + 1 and (w.p[K2, "b"].start(), w.leads[K2, "b"].start())
    return not w.to(46).moved(K2)


def jump(net):
    """Nobody cheats. The first invitation leaves as the base jumps to the next epoch, and two views lag by one block."""
    w = World(net, [K1])
    w.lag = lambda p: p.name in "cd"
    return w.asleep(14).to(20).failed() > 0


def heap(net):
    """At a launch the fallen rank 0 runs a key generation in each period."""
    w = World(net, [K1], [(K1, "a")], leads=False, begun=False, pi=1)
    w.hook = lambda: keygen(w, "a")
    return sum("name" in r for r in w.live(w.to(6).p[K1, "b"])) > 1


def burn(net):
    """The fallen rank 0 spends the tickets of the honest rank 1."""
    w = World(net, [K1, K2], [(K2, "a")])
    w.hook = lambda: w.height in (0, *range(7, 48, 8)) and move(w, K1, K2, "a", ("b", w.height), hold=True)
    return not w.to(47).moved(K2)


def pile(net, how):
    """No honest rank gets through, and the fallen rank 0 hands each sharing to one honest place. It invites once in each period, so that the bars of both sides have passed. In one play the old places restart in each step. The play "count" works if there are more rows than the three tickets."""
    w = World(net, [K1, K2], [(K2, "a")], leads=False)
    w.hook = lambda: [p.start() for p in w.honest(K1) if how == "restarts"] + [w.time % 2 and move(w, K1, K2, "a", ("a", w.p[K2, "a"].lasts(w.height)[-1]), to=[2])]
    return w.to(22).rows(K2) > (3 if how == "count" else CAP)


def use_up(net):
    """The fallen rank 0 binds four tickets on heights of its choice before the honest rank 1 starts."""
    w = World(net, [K1, K2], [(K2, "a")], E=12, D=4, pi=1, epochs=4)
    w.hook = lambda: move(w, K1, K2, "a", ("a", w.height), hold=True)
    return not w.to(47).moved(K2)


def buried(net):
    """The network holds the honest rank back for eight last blocks. The fallen rank buries one place in rows, and claims a true sharing only until the old committee has erased. This place still counts three claims with its own row, so it can sign in its turns."""
    w = World(net, [K1] + [K2] * 9 + [K3], [(K2, "a")], E=6, epochs=14)
    w.cut = lambda a, b, act, m: act in ("hello", "invite") and not a.corrupt and a.desc == w.desc(K2) and w.height < 49
    w.hook = lambda: w.height in (0, *range(5, 48, 6)) and move(w, K1, K2, "a", ("a", w.height), to=[3])
    w.to(52).p[K2, "a"].disk.clear()
    return not w.to(83).moved(K3)


def two_olds(net):
    """Two committees hold the key. Two tickets give more than two sharings."""
    w = World(net, [K1, K2, K3], [(K3, "a")], leads=False, pi=1)
    name = {K1: w.name, K2: w.plant(K2)}
    w.cut = lambda a, b, act, m: act == "answer" and a.desc == w.desc(K1)
    todo = [(k, h) for h in (7, 0) for k in (K1, K2)]
    w.to(7).hook = lambda: todo and move(w, todo[0][0], K3, "a", ("a", todo[0][1]), name[todo.pop(0)[0]], to=[2])
    return w.to(14).rows(K3) > 2


def leftover(net):
    """The target changes in each epoch, and a fallen rank 0 starts a run that never ends."""
    plan = ["abcd%d" % e for e in range(7)]
    who = lambda e: "abcd"[max(e - 2, 0) % 4]
    w = World(net, plan, [(k, who(e)) for e, k in enumerate(plan) if e], leads=False)
    w.hook = lambda: w.height % 8 == 1 and move(w, plan[0], plan[e := w.height // 8 + 1], who(e), (who(e), max(w.height - 2, 0)), stop=True)
    return len(w.live(w.to(47).p[plan[0], "a"])) > 2


def other_old(net):
    """Inside one bar the fallen rank 0 of the key job runs a second resharing, from another old committee and on its other ticket."""
    w = World(net, [K1, K2, K3], [(K3, "a")], leads=False, pi=8)
    other = w.plant(K2)
    w.cut = lambda a, b, act, m: act == "answer" and a.desc == w.desc(K1)
    return move(w.to(7), K1, K3, "a", ("a", 7), hold=True) and move(w, K2, K3, "a", ("a", 0), other, hold=True)


def buried_two(net):
    """As buried, among seven. Two fallen ranks bury two places, so that no place hears five claims once they stop. True if no signature follows and the key does not reach the third list."""
    A, B, C = ("abcdefg%d" % e for e in range(3))
    w = World(net, [A] + [B] * 5 + [C], [(B, "a"), (B, "b")], epochs=12)
    w.cut = lambda a, b, act, m: act in ("hello", "invite") and not a.corrupt and a.desc == w.desc(B) and w.height < 33
    w.hook = lambda: w.height in (0, 2, 7, 15, 23, 31) and [move(w, A, B, x, (x, w.p[B, x].lasts(w.height)[-1]), to=[4, 5]) for x in "ab"]
    [p.disk.clear() for p in w.to(36).of(B, "ab")]
    return not w.to(95).moved(C) and w.signed[-1][0] == 31


def used_up(net, how):
    """Four tickets are bound, and all messages flow from then on. A fallen rank binds them while the network holds the honest rank back, or nobody cheats and the network drops the replies after the echo.
    True if the key stays on the first list until a third is named, and then reaches the third."""
    w = World(net, [K1] + [K2] * 6 + [K3], [(K2, "a")] * (how == "fallen"), epochs=8)
    if how == "fallen":
        w.cut = lambda a, b, act, m: act in ("hello", "invite") and not a.corrupt and a.desc == w.desc(K2) and w.height < 24
        w.hook = lambda: w.height in (0, 7, 15, 23) and move(w, K1, K2, "a", ("a", w.height), hold=True)
    else:
        w.cut = lambda a, b, act, m: act == "commit" and a.desc == w.desc(K2) and b.desc == w.desc(K1) and w.height < 16
    return not w.to(46).moved(K2) and w.to(63).moved(K3)


def used_up_launch(net):
    """At a launch the fallen rank 0 binds four tickets while the network holds the honest rank back. All messages flow from block 26 on. True if no signature comes in twelve epochs."""
    w, made = World(net, [K1], [(K1, "a")], begun=False, size=4, epochs=12), []
    w.cut = lambda a, b, act, m: act in ("hello", "invite") and not a.corrupt and w.height < 26

    def hook():
        L, K, four = w.driver(K1, "a"), w.desc(K1), (1, 2, 3, 4)
        if w.height in (0, 7, 15, 23):
            made.append(keygen(w, "a"))
        if w.height in (2, 9, 17, 25):
            inv = dict(kind="move", old=K, new=K, name=made[-1], ticket=("a", L.p.lasts(w.height)[-1]), salt=L.fresh())
            L.run(inv, L.invite(inv, everyone(w, K1, "new") + everyone(w, K1, "old"), K), four, four, w.I.key(made[-1]))
    w.hook = hook
    return not w.to(95).signed


def flood(net, how):
    """A fallen place asks one holder three times in each of eight blocks. The rates allow four answers, two cells and two sheets."""
    w, got = World(net, [K1], [(K1, "a")], leads=False, E=12, D=4).to(1), []
    a, b = w.p[K1, "a"], w.p[K1, "b"]
    for h in range(2, 10):
        w.to(h)
        got += filter(None, [b.answer(**a.request(w.desc(K1), 2, (w.name,))) for _ in range(3)])
    return len(got) > 4 if how == "answers" else sum(len(x["body"][how]) for x in got) > 2


def held_back(net):
    """The network holds six rounds of requests back, and then delivers an old request just ahead of each new one."""
    w, old = World(net, [K1], leads=False), defaultdict(list)
    d = w.p[K1, "d"]
    d.disk.clear()

    def asks():
        for K, j, m in d.ask():
            for x in [old[j].pop(0), m] if w.height >= 12 else old[j].append(m) or ():
                (a := w.by[K, j].answer(**x)) and d.take(**a)
    w.asks = asks
    return not w.to(17).p[K1, "d"].disk


def turned(net):
    """A fallen place of another list signs each request under its own line, and its answer is handed on first."""
    w = World(net, [K1, K2], [(K1, "a")], leads=False)
    name, u, c = w.plant(K2, "abe"), w.p[K2, "f"], w.p[K1, "a"]

    def asks():
        for K, j, m in u.ask():
            for x in (dict(m, asker=(c.desc, c.i), proof=net.sign(c.sk, "ask", c.desc, c.i, m["req"])), m):
                (a := w.by[K, j].answer(**x)) and u.take(**a)
    w.asks = asks
    return name not in w.to(30).p[K2, "f"].disk


def recount(net):
    """Nobody cheats. A place restarts after many requests, and lacks a row."""
    w = World(net, [K1], leads=False).to(38)
    name = w.plant(K1, "abc")
    w.p[K1, "d"].start()
    return name not in w.to(46).p[K1, "d"].disk


def reopen(net, how):
    """Nobody cheats. Between each opening and its invitation the network hands two places the same opening again, or, from block 24 on, one of the openings that it held back until then."""
    w, kept = World(net, [K1], begun=False, size=4), defaultdict(list)

    def cut(a, b, act, m):
        if act == "hello" and b.name in "cd" and (how == "again" or w.height < 24):
            kept[a, b, m["key"], m["side"]].append(m)
            return how == "held"
        if act == "invite" and (how == "again" or w.height >= 24) and kept[k := (a, b, m["inv"]["kind"] != "batch", m["side"])]:
            b.hello(**kept[k].pop())
    w.cut = cut
    return not w.to(47).signed


def lagging(net, how):
    """Two views lag by one block. A batch fails where nobody cheats, or a key run of rank 1 fails where the fallen rank 0 of the new list starts none."""
    w = World(net, [K1, K2], [(K2, "a")]) if how == "move" else World(net, [K1])
    w.lag = lambda p: p.name in ("cd" if how == "move" else "bc")
    lost = sum(L.lost for L in w.to(30).leads.values())
    return w.failed() > lost if how == "move" else lost > 0


def cycle(net, how, steps=1):
    """A fallen signer answers each invitation and is silent at the task. In the second play the network delays by one step each invitation that also goes to this signer."""
    w, met = World(net, [K1], [(K1, "a")], size=4), set()
    w.cut = lambda a, b, act, m: b.corrupt and (act == "task" or act == "hello" and met.add((a, w.time)))
    w.delay = lambda a: steps * (how == "delay" and (a, w.time) in met)
    return not w.to(42 if how == "delay" else 47).signed


def switch(net):
    """Two fallen ranks of seven each drive a resharing, and hand the second over late. A coordinator that takes the newest sharing starts a new queue, and the two fall silent in turn again."""
    A, B = "abcdefg0", "abcdefg1"
    w = World(net, [A, B], [(B, "a"), (B, "b")], E=24, step=2, size=4, pi=1, epochs=2)
    least = lambda t: min(j for j in t["S"] if j < 3)
    w.cut = lambda a, b, act, m: act == "invite" and not a.corrupt and m["inv"]["kind"] == "move" or act == "task" and b.corrupt and not a.corrupt and b.i == least(m["task"])
    w.to(20)
    first, second = (move(w, A, B, x, (x, 0), hold=True) for x in "ab")
    first(), w.to(36), second(), w.to(46)
    return max(L.lost for (k, _), L in w.leads.items() if k == B) > 3


def heights(net):
    """A fallen signer is silent at each task, and every second height is due."""
    w = World(net, [K1], [(K1, "a")], E=60, step=2, size=4, pi=1, epochs=1)
    w.cut = mute("task")
    return max(L.lost for L in w.to(58).leads.values()) > 2


def stale(net):
    """Two committees hold the key, and the claims of the lower one stay at the coordinator after it has erased. With the rule dropped the coordinator takes the lowest committee."""
    w = World(net, [K1, K2, K3], [(K3, "a")])
    w.plant(K2)
    w.cut = lambda a, b, act, m: act == "answer" and a.desc == w.desc(K1) and w.height < 8
    return not w.to(47).moved(K3)


def repick(net):
    """The network spoils a run from the lower committee after the echoes have bound its ticket, and only then lets the coordinator learn that a higher committee holds the key."""
    w = World(net, [K1, K2, K3], [(K3, "b")], E=16, epochs=3)
    w.plant(K2)
    w.cut = lambda a, b, act, m: act == "answer" and a.desc == w.desc(K3) and b.desc == w.desc(K2) and w.height < 20 or act == "answer" and a.desc == w.desc(K1) and w.height < 18 or act == "commit" and b.desc == w.desc(K1) and a.desc == w.desc(K3)
    return not w.to(30).moved(K3)


def spoiled(net, end):
    """An honest old place misses one invitation, and a fallen one sends false confirmations in form, which are no finding. The first run leaves at block 24, with two tickets in reach."""
    w = World(net, [K1, K2], [(K1, "a"), (K2, "a")], E=24, epochs=4)
    w.cut = lambda a, b, act, m: act == "invite" and m["inv"]["kind"] == "move" and b is w.p[K1, "d"] and w.height < 27
    w.twist = lambda act, out: {j: H("false", j) for j in out} if act == "confirm" and out else out
    return not w.asleep(19).to(end).moved(K2)


def restless(net):
    """The fallen rank 0 starts nothing. The honest rank 1 has two tickets in reach, and its bar passes before its place hears the claims on the first sharing."""
    w = World(net, [K1, K2], [(K2, "a")], E=24, D=4, pi=1, epochs=2)
    return w.asleep(21).to(46).rows(K2) > 1


def twice(net, acts=("answer",)):
    """Nobody cheats, and the network drops all requests after block 6."""
    w = World(net, [K1])
    w.cut = lambda a, b, act, m: act in acts and w.height > 6
    hs = [h for h, _ in w.to(30).signed]
    return len(hs) > len(set(hs))


def aged(net):
    """Nobody cheats. A batch of eight attempts outlasts an epoch of ten blocks."""
    return World(net, [K1], E=10, D=4, step=2).to(47).failed() > 0


def restart(net):
    """Nobody cheats. The host of rank 0 restarts just after its invitation."""
    w = World(net, [K1]).to(6)
    w.p[K1, "a"].start(), w.leads[K1, "a"].start()
    return w.to(14).failed() > 0


def shown(net, show=True):
    """The fallen rank 0 keeps a batch ready. At each due height it signs just before the honest rank 1 invites, shows the signature to one other place only, and is silent toward rank 1. True if more than 2j + 1 batches of this rank fail."""
    w, st = World(net, [K1], [(K1, "a")], E=60, step=4, size=8, pi=1, epochs=1), dict(k=8)
    w.cut = lambda a, b, act, m: b.corrupt and not a.corrupt and act in ("invite", "answer")

    def hook():
        if w.height % 4 == 2 and st["k"] == 8 and (x := batch(w, K1, "a", 8, ready=True)):
            st.update(task=x[0], chans=x[1], k=0)
        if w.height % 4 == 3 and st["k"] < 8:
            h = w.height - 3
            d = H(w.blocks[h])
            sig = w.I.sign(st["task"], w.pk, framed(w.st, h, d), st["k"], w.driver(K1, "a").phase(st["task"], st["chans"], w.pk, h, st["k"]))
            st["k"] += 1
            show and w.p[K1, "c"].signature(height=h, digest=d, sig=sig, pk=w.pk)
    w.hook = hook
    return w.to(58).leads[K1, "b"].lost > 3


def freed(net, again=True):
    """A second batch of the fallen rank 0 inside the bar of the first, after the honest places have restarted."""
    w = World(net, [K1], [(K1, "a")], leads=False, pi=8).to(5)
    first = batch(w, K1, "a")
    [p.start() for p in w.honest(K1) if again]
    return bool(first and batch(w, K1, "a"))
