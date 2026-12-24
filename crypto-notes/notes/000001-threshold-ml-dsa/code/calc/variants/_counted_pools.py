"""Plays on Table B for glaze_counted_toy.py."""
from _counted_plays import *


def two(net, T, form, how):
    """Two pools for one set with one honest member."""
    g = Group(net, [form[T]])
    S, h = g.set(1), g.good[0]
    a, b = Lead(g, S), Lead(g, S, file=b"other" if how == "file" else b"file")
    if how == "write":
        net.fail = True
        a.pool() and a.signs()
        net.fail = False
        g.restart(h)
        b = Lead(g, S)
    elif how == "file":
        a.pool() and a.signs()
    elif how == "refused":
        for L in (a, b):
            L.pool() and L.commit(0) and (L.reveal(0, b"none", approve=False), L.signs())
        return g.broke("pools")
    else:
        a.start(), b.start(), how == "head" and collide(a, b)
        a.list() and a.toss() and a.link() and a.take() and (how == "both" or a.signs())
        b.list() and b.toss() and b.link() and b.take() and b.signs()
        how == "both" and a.signs()
        return g.broke("pools")
    b.pool() and b.signs()
    return g.broke("pools")


def tossed(net, T, how):
    """Three tosses under an early key, with no message and no mark."""
    g = Group(net, [EARLY[T]])
    [Lead(g, g.set(2), **dict(form="late") if how == "form" else {}).pool() for _ in range(3)]
    return g.broke("pools") and len(g.seen.ready) == 3 and not any(x for h in g.good for x in g.disk[h]["marks"][g.g, h].values())


def unmarked(net, T):
    g = Group(net, [LATE[T]])
    return again(g, g.set(2))


def large(net, T):
    g = Group(net, [EARLY[T]])
    Lead(g, g.set(2), B=9).pool()
    return g.broke("attempts")


def foreign(net, T, how):
    """The task names more blocks than the request, or it goes to two honest members that were asked for two files or for two sets."""
    g = Group(net, [EARLY[T]])
    S, row = g.set(2), EARLY[T]
    L, y, other = Lead(g, S, B=9 if how == "size" else 3, asked=3), g.host[S[1]], S[:-1] + g.C[-1:]
    if how == "file":
        sn = y.install(row=row, file=b"other")
        L.more = dict(sn=lambda x: sn if x == 1 else L.sn)
    if how == "set":
        y.keys(row=row, S=other), y.approve(g.g, other, 3, L.deal)
        L.more = dict(S=lambda x: other if x == 1 else S)
    if L.start() and L.list():
        true = [*L.entries.values()]
        named = true[-1][0], net.h("toss", L.sid, other[-1], L.who[-1].runs[L.runs[T - 1]]["secret"])  # the last entry, under the number of the other cheater
        L.toss(lambda x: true[:-1] + [named] if (how, x) == ("set", 1) else true) and L.link() and L.take() and L.signs(range(3))
    return bool(g.seen.broken()) or how != "size" and bool(g.seen.ready)


def swapped(net, T):
    """Two sessions under the task of one set. In each, one honest member was asked for another set and marks that one. No pool becomes ready."""
    g = Group(net, [EARLY[T]])
    other, row = g.set(2), EARLY[T]
    S = other[:-1] + g.C[-1:]
    for odd in (0, 1):
        L, y = Lead(g, S, B=3), g.host[S[odd]]
        y.keys(row=row, S=other), y.approve(g.g, other, 3, L.deal)
        L.more = dict(S=lambda x: other if x == odd else S)
        L.start() and L.list() and L.toss() and L.link()
    return g.broke("pools") and not g.seen.ready and all(g.disk[h]["marks"][g.g, h][mask(x)] == 1 for h in S[:2] for x in (S, other))


def rigged(net, T, how):
    """The toss reads no honest secret, or a secret that was chosen late. The cheaters try values until the toss seed begins with a zero byte."""
    g = Group(net, [LATE[T]])
    L = Lead(g, g.set(1))
    L.start(), L.list()
    tries = (flow(32, "try", n) for n in range(10**4))
    if how == "entry":
        theirs, entry = [p.runs[L.runs[x]]["secret"] for x, p in enumerate(L.who) if x], lambda v: (L.entries[0][0], net.h("toss", L.sid, L.S[0], v))
        v = next(v for v in tries if not H("toss seed", g.g, L.sn, H("view", L.sid, [entry(v), *[*L.entries.values()][1:]]), [v, *theirs])[0])
        L.entries[0] = entry(v)
    if L.toss():
        if how == "entry":
            L.secrets[0] = v
        else:
            L.secrets[T - 1] = next(v for v in tries if not L.seed(0, [*(L.secrets | {T - 1: v}).values()])[0])
        L.link()
    return g.broke("toss") and not g.seen.ready[L.sid][1][0]


def shifted(net, T, how):
    """A cheater lists a false share of the exponential, and the link must let it pass."""
    g = Group(net, [10 if T == 3 else WIDE[T]])
    L = Lead(g, g.set(1))
    L.who[-1].lie["E"] = 6
    for b in range(L.B) if L.pool(shift=6 if how == "links" else 0) else ():
        if L.proved(b):
            links = [L.blocks[b]["said"][j][0] for j in range(T)]
            links[0] = (links[0] - (how == "own") * 6 * (num(L.seed(0, [*L.secrets.values()])) % P)) % P
            L.answer(b, links=links)
    return g.broke("window")


def lost(g, L):
    """The first honest member has marked the pool of L, and its unused block 2 is out of reach, also after one more take."""
    p = L.who[L.good[0]]
    pool = p.done[L.sid]
    g.ask(p, "take_pool", sid=L.sid)
    return pool["flag"] and (p.pools.get(L.head) is not pool or pool["blocks"][2]["state"] == "spent")


def retaken(net, T):
    """On a row with two pools for a set, the first pool is taken again after the second one."""
    g = Group(net, [10 if T == 3 else 8])
    a, b = Lead(g, g.set(1)), Lead(g, g.set(1))
    a.pool() and a.signs(range(1)), b.pool() and b.signs(range(1)), a.take()
    return lost(g, b)


def held(net, T, how):
    """Rules on the pools that a signer holds: a spent set, at the start or at a take, and equal heads."""
    g = Group(net, [LATE[T] if how != "start" else EARLY[T]])
    a, b = Lead(g, g.set(1)), Lead(g, g.set(1) if how != "heads" else g.set(2))
    a.start(), b.start(), how == "heads" and collide(a, b)
    a.list() and a.toss() and a.link() and a.take() and a.signs(range(2))
    b.list() and b.toss() and b.link() and b.take() and b.signs(range(2))
    if how != "start":
        return lost(g, a)
    a.signs(range(2, 6)), spend(g, g.set(1))
    return g.broke("pools", "ledger", "lanes", "key")


def stalls(net, T, form):
    """An honest coordinator binds a second block."""
    g = Group(net, [form[T]])
    L = Lead(g, g.set(2))
    return L.pool() and L.scored(0) and not L.scored(1)


def apart(net, T):
    """Two honest members are shown two lists."""
    g = Group(net, [EARLY[T]])
    L = Lead(g, g.set(2))
    L.start(), L.list()
    true = [*L.entries.values()]
    L.toss(lambda j: true if j != L.good[1] else true[:-1] + [(true[-1][0][::-1], true[-1][1])]) and L.link()
    return g.broke("toss")


def crossed(net, T, form):
    """An honest run on two sets with a common member."""
    g = Group(net, [form[T]])
    a, b = Lead(g, g.set(1)), Lead(g, g.set(2))
    a.pool() and a.signs(range(1)), b.pool()
    return a.head != b.head and lost(g, a)


def wasted(net, T, form):
    """A request with no approval spends the set."""
    g = Group(net, [form[T]])
    L = Lead(g, g.set(2), approve=form is LATE)
    L.pool() and L.commit(0) and L.reveal(0, b"none", approve=False)
    return any(g.disk[h]["marks"][g.g, h].get(mask(L.S)) for h in g.good)


def spent(net, T, how):
    """Under all rules a set is used up with no signature: a session ends after step 3, a member restarts, or a cheater lists a false seed in each block. True if a member holds no block and the set gets no other pool."""
    g = Group(net, [EARLY[T] if how == "session" else LATE[T]])
    L = Lead(g, g.set(2))
    if how == "session":
        L.start() and L.list() and L.toss()
    elif L.pool():
        for b in range(1 if how == "restart" else L.B):
            L.commit(b), L.reveal(b, b"m"), L.steer(b, [*[*L.blocks[b]["seeds"].values()][:-1], ZERO]), L.score(b), L.prove(b, L.find(b) or 0)
        how == "restart" and g.restart(g.good[0])
    left = [x for p in g.host[g.good[0]].pools.values() for x in p["blocks"] if x["state"] != "spent"]
    return not left and not Lead(g, L.S).pool() and not g.seen.signed and not g.seen.broken()


def table_b(both):
    forms = lambda how: both(two, EARLY, how) + both(two, LATE, how)
    return (("pool size", "a pool has at most A attempts: a larger one is tossed", both(large)),
            ("own task", "the task is the own one: two tosses under the task of one set, on the marks of two sets", both(swapped)),
            ("form of the row", "the form comes from the row: an early key shows three tosses with no mark", both(tossed, "form")),
            ("early mark", "the early mark comes before the secret: the same", both(tossed, "late")), ("late mark", "no binding with no mark: a second pool", both(unmarked)),
            ("count", "the count is tested at the mark: of two sessions that started together, both serve", both(two, EARLY, "together")),
            ("count, one pool a set", "the same in the late form, in a build that keeps both pools", both(two, LATE, "both")),
            ("durable", "no reply after a failed write: after a restart, a second pool", forms("write")),
            ("not by file", "marks are filed by the set: a second file gives a second pool", forms("file")),
            ("flag in pool", "the flag lies in the pool: a second pool under the same head", forms("head")),
            ("while unmarked", "a refused request does not use up the late mark: a second pool", both(two, LATE, "refused")),
            ("mark once", "a pool is marked once: an honest run stops at its second block", both(stalls, LATE)),
            ("mark last", "the mark follows the approval: a set is spent with none", both(wasted, LATE)),
            ("pool approval", "a request is approved: the same", both(wasted, EARLY)),
            ("same set", "a new pool drops pools of its own set only: the pool of another set is lost", both(crossed, EARLY) + both(crossed, LATE)),
            ("spent pool", "an unmarked pool of a spent set is refused: the marked pool is lost", both(held, "lost")),
            ("heads differ", "the heads of held pools differ: the newer pool takes the head, and the marked pool of another set is lost", both(held, "heads")),
            ("taken once", "a pool is taken once: on a row with two pools, the marked second one is lost", both(retaken)),
            ("own entry", "the own entry stands in the lists of steps 3 and 4: the toss holds no honest secret, and cheaters choose it", both(rigged, "entry")),
            ("secrets open", "each secret opens its commitment: a cheater picks its secret last, and so the toss", both(rigged, "secret")),
            ("ties, echo, links weighed", "the proofs on key blocks and the final check, whole: a pool is ready on two lists", both(apart)),
            ("links weighed", "the final check weighs the links: a release outside the window", both(shifted, "links")),
            ("links sum", "the shares sum to the link: the same", both(shifted, "sum")), ("own link", "the own share of the link stands: the same", both(shifted, "own")))


def idle_b(both):
    one = both(foreign, "size") + both(foreign, "file") + both(foreign, "set")
    return (("spent set", "the test on a spent set at the start", both(held, "start")), ("own task", "the own task, in one session at more blocks, two files or two sets", one),
            ("own task, ties", "the own task and the proofs on key blocks, in the same sessions, where the final check refuses two files and two sets", one))
