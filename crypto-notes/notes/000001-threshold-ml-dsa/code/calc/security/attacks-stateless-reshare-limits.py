"""Resharing onto new seeds: the limits of proofs/stateless-keygen.md, section 7, that lose the key, plant a false one or give it away.

Run: python3 attacks-stateless-reshare-limits.py   (one to two minutes)
Most moves keep all rules and leave the premises of Theorem 4. The control is then the same move inside them. Sizes are written (N, f, N', f').
_stateless_reshare.py says what is real and what is ideal.
"""
from _stateless_reshare import *

SIZES = [(4, 1, 4, 1), (4, 1, 7, 2), (7, 2, 4, 1)]
silent = dict(mute=lambda w, x: True)


def each(*a): return [s + a for s in SIZES]


def ended(A, B, who=None):
    """R1 to R3 at these newcomers. Gives kd' and their final signatures."""
    B.send(who)
    _, d, fin = B.move(B.list, B.sigs, who)
    kd = moved(kd0_of(B, B.list), d, B.p)
    return kd, [(("new", k), kd, v) for k, v in fin.items() if v]


def gone(B, kd, finals):
    """All honest old parties erase on these signatures, the newcomers restart, and the callers name an honest coordinator. The cheaters fall silent.
    On values: no f' + 1 honest newcomers then store shares that give the key. On forms: all honest disks together do not fix the key."""
    assert B.retire(kd, finals) == B.old.good
    for k in B.good:
        B.P[k].restart(), B.P[k].appoint(lead=B.leads[1][1])
    if B.net.forms_on:
        return not honest_disks_fix(B.old, B)
    B.items, B.moves, B.h = {k: [] for k in B.all}, {k: [] for k in B.all}, {}
    for K in (B, B.old):
        for c in K.C:
            K.P[c].lie = silent
    Lead(B, 1, True).run(12)
    return not any(B.gives())


def copies(net, N, f, M, g, copied):
    """Copies of the newcomers, made after their commits, take R2 and R3 and sign. The copies are dropped, and the parties run on from their own disks."""
    A, B = pair(net, N, f, M, g, named=1)
    image = snap(B)
    kd, finals = ended(A, B)
    if copied:
        back(B, image)
    return gone(B, kd, finals)


def loss(net, N, f, M, g, more, loses):
    """A cheater is a listed dealer. Only f' + 1 + more honest newcomers commit, are shown R1 and end. One of them then loses all but its purpose seed."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, top(M, g), old=A, named=1).greet()
    who = B.good[:g + 1 + more] + sorted(B.C)
    B.list = B.lst(B.good[:g] + [min(B.C)])
    B.sigs = B.commits(B.list, who)
    assert B.approve()
    kd, finals = ended(A, B, who)
    if loses:
        B.P[B.good[0]].lose()
    return gone(B, kd, finals)


def plant(net, N, f, M, g, how):
    """The callers of the newcomers approve a purpose with the true kd, rho and t and a false old side. The coordinator hands on only items of strangers and cheaters, on a vector x."""
    A, Z, x = born(net, N, f, top(N, f)), [Keeper(net, True) for _ in range(2 * f + 1)], net.rng.integers(0, Q, net.width)
    B = Com(net, M, g, top(M, g), old=A, change=dict(places=dict(old=A.p["new"] + [(20 + k, z.vk) for k, z in enumerate(Z)]), f=dict(fo=0), true={})[how]).greet()
    joined = [i for i in A.good if A.P[i].approve(p=B.p, leads=[])]
    B.list = B.lst(B.all[:g + 1])
    B.sigs = B.commits(B.list, B.all)
    senders = [(A.P[c], ("old", c)) for c in A.C] + [(z, ("old", k + 1 + N * (how == "places"))) for k, z in enumerate(Z) if how != "f"]      # with no places of their own, strangers pose as old parties
    for z, me in senders:
        z.disk.setdefault("sigma", z.fresh())
        for j in B.all:
            it = z.item(B.pid, me, ("new", j), B.h[j]["keys"][me], x, "move")
            B.moves[j].append(dict(i=me, item=it, sig=z.sign("move", H(it), p=B.p, name=me)))
    for c in B.C:
        B.P[c].value = x
    _, d, fin = B.move(B.list, B.sigs)
    held = [(B.x(k), v["share"]) for k, v in B.stored().items()]
    if len(held) <= g:
        return False
    kd, old = moved(kd0_of(B, B.list), d, B.p), A.stored()[1]
    count = sum(net.signed(B.p, ("new", k), v, "final", kd) for k, v in fin.items() if v)
    false = count > 2 * g and all(same(net.read(S, 0), x) for S in combinations(held, g + 1)) and same((B.p["rho"], B.p["t"]), (old["rho"], old["t"]))
    if how != "true":      # the honest old parties refuse the purpose and keep the key
        assert not joined and not B.retire(kd, [(("new", k), kd, v) for k, v in fin.items()]) and forges(old["rho"], old["t"], held_key(A))
    return false


def one_joins(net, N, f, M, g, more, joins, less=0):
    """The purpose has f' + more corrupt new places, and f - less old parties are corrupt. All honest old parties are asked for R1, and those that joined answer."""
    A = born(net, N, f, top(N, f - less))
    B = Com(net, M, g, top(M, g + more), old=A)
    B.approve(A.good[:joins]) if joins else None
    B.h = {c: ask(B.P[c], "hello") for c in B.C}
    B.send(B.C, A.good)
    h = A.good[0]

    def compute():
        points = [(B.x(c), by_receiver(B, B.P[c], m)) for c in B.C for m in B.moves[c] if m["i"] == ("old", h)]
        return net.read([(A.x(h), net.read(points, 0))] + own_shares(A), 0) if points else None
    return the_key(net, B.p, compute, A, B)


def given_up(net, N, f, M, g, more):
    """Hellos and R1 run, no list is named, and all old parties leave the purpose. Later the purpose seeds of f' + more newcomers are read."""
    A = born(net, N, f, top(N, f))
    B = Com(net, M, g, (), old=A)
    B.approve()
    B.h = {k: ask(B.P[k], "hello") for k in B.all}
    B.send()
    assert all(A.P[i].leave(pid=B.pid) for i in A.good)
    Z = {k: puppet(B, k, steal(B.P[k], "sigma")) for k in B.all[:g + more]}
    return the_key(net, B.p, lambda: net.read([(B.x(k), z.valued(B.moves[k])) for k, z in Z.items()], 0), A)


def withheld(net, N, f, M, g, times, more):
    """The final signatures are held back. The callers give the move up and erase the newcomers once times f + more honest old parties have left it.
    The others are then shown the signatures. On values: a new move under an honest coordinator does not end beside silent cheaters."""
    A, B = pair(net, N, f, M, g)
    kd, finals = ended(A, B)
    assert all(A.P[i].leave(pid=B.pid) for i in A.good[:times * f + more])
    for k in B.good:
        B.P[k].disk.clear(), B.P[k].forget()
    assert B.retire(kd, finals) == A.good[times * f + more:]
    if net.forms_on:
        return not honest_disks_fix(A, B)
    D = Com(net, M, g, top(M, g), old=A)
    D.approve(A.good)
    for K in (A, D):
        for c in K.C:
            K.P[c].lie = silent
    return not (Lead(D).run(12) and D.true())


def erased(net, N, f, M, g, word, all_):
    """After a move the old party u erases, or all honest old parties do. word says that the identity key of u holds no place of another key."""
    A, B = pair(net, N, f, M, g)
    kd, finals = ended(A, B)
    u = A.good[0]
    A.P[u].lie = dict(word=word)
    assert all(A.P[i].erase(pid=B.pid, kd=kd, finals=finals) for i in (A.good if all_ else [u]))
    return A, B, u


def returns(net, N, f, M, g):
    """The operator takes the empty place for a loss and gives it a draw number. The old parties that have not erased are asked to repair it."""
    A, B, u = erased(net, N, f, M, g, False, False)
    A.P[u].draw()
    if not ask(A.P[u], "hello"):
        return False
    A.items[u] = []
    A.greet([u]), A.forward(A.list, u, A.good)
    ask(A.P[u], "repair", lst=A.list, items=A.items[u], commits=A.sigs, finals=sigs(A.run["finals"]), x=A.run["x"], o=A.run["o"])
    return u in A.stored() and same(net.read([(A.x(k), A.stored()[k]["share"]) for k in A.good[:f + 1]], 0), net.key)


def share_of(A, u, seeds): return ending(A.net, A.p, seeds, kd0_of(A, A.list), A.run["x"], A.x(u), A.run["o"])[2]      # from seeds and the public replies of part B


def coins(net, N, f, M, g, word, weak):
    """All honest old parties have erased, and the place of u is read. Its purpose seed, stored or formed from the identity secret on a source of zeros, opens its items of R1."""
    net.weak = weak
    net.tell(bytes(32))
    A, B, u = erased(net, N, f, M, g, word, True)
    disk = steal(A.P[u])

    def compute():
        sigma = disk.get("sigma") or "sk" in disk and H(("sigma", A.pid, 1), [bytes(32), disk["sk"]])
        points = sigma and [(B.x(j), by_sender(B, sigma, j, m)) for j in B.all[:g + 1] for m in B.moves[j] if m["i"] == ("old", u)]
        return net.read([(A.x(u), net.read(points, 0))] + own_shares(A), 0) if points else None
    return the_key(net, B.p, compute, A, B)


def greets(net, N, f, M, g, word, all_):
    """The place of u is read. With its identity secret the reader signs a hello of its own, and asks the old parties for forwards."""
    A, B, u = erased(net, N, f, M, g, word, all_)
    disk, A.items[u] = steal(A.P[u]), []
    z = puppet(A, u, dict(disk, sigma=net.show(net.rng.bytes(32)), d=2))
    A.h[u] = ask(z, "hello")
    if A.h[u]:
        A.forward(A.list, u, A.good)
    seeds = lambda: z.gather(A.list, A.items[u])[2] and z.holds(A.list, A.items[u])[3]
    return the_key(net, B.p, lambda: net.read([(A.x(u), share_of(A, u, seeds()))] + own_shares(A), 0) if A.h[u] and seeds() else None, A, B)


def left_out(net, N, f, M, g, wiped):
    """The old party u committed and missed part B, so it holds a mark and no final state (the play takes the writes of steps 9 and 10 off its disk).
    The move ends, the others erase, and the place of u is read."""
    A = born(net, N, f, top(N, f))
    u = A.good[-1]
    A.P[u].disk.pop("final"), A.P[u].disk.pop("commits")
    B = Com(net, M, g, top(M, g), old=A).greet()
    assert not B.approve([u]) and B.approve([i for i in A.all if i != u])
    B.list = B.lst(B.all[:g + 1])
    B.sigs = B.commits(B.list, B.all)
    assert B.retire(*ended(A, B)) == A.good[:-1]
    if wiped:      # by its caller
        A.P[u].disk.clear()
    disk = steal(A.P[u])
    return the_key(net, B.p, lambda: net.read([(A.x(u), share_of(A, u, puppet(A, u, disk).holds(A.list, [])[3]))] + own_shares(A), 0) if disk else None, A, B)


print("Each row runs at " + ", ".join(map(str, SIZES)))
print("The old parties erase, and the key is lost")
table([("event", "final signatures of copies that are dropped", [], copies, each(True)),
       ("control", "the parties that signed run on", [], copies, each(False)),
       ("event", "a loss at one of f' + 1 honest final signers", [], loss, each(0, True)),
       ("control", "no loss", [], loss, each(0, False)),
       ("control", "a loss at one of f' + 2", [], loss, each(1, True))], "an honest coordinator brings no shares", "all honest disks do not fix the key", False)
print("False items of R1. The honest old parties refuse a false old side, and keep the key")
table([("event", "2f + 1 further old places", [], plant, each("places")), ("event", "a smaller f", [], plant, each("f")), ("control", "the true old side", [], plant, each("true")),
       ("event", "the true old side", ["r1 signed"], plant, each("true"))],
      "a chosen vector is shared under the true public key, on 2f' + 1 final signatures", False)
print("Too many cheaters among the newcomers, now or later")
table([("event", "one honest old party joins a purpose with f' + 1 corrupt new places", [], one_joins, each(1, 1)),
       ("control", "none joins", [], one_joins, each(1, 0)),
       ("control", "one joins, beside f - 1 corrupt old parties", [], one_joins, each(1, 1, 1)),
       ("control", "all join, with f' corrupt new places", [], one_joins, each(0, 9)),
       ("event", "a move that is given up, and f' + 1 purpose seeds", [], given_up, each(1)),
       ("control", "f' purpose seeds", [], given_up, each(0))])
print("Withheld final signatures, after the newcomers were erased, also at (5, 1, 4, 1)")
five = lambda *a: each(*a) + [(5, 1, 4, 1, *a)]
table([("event", "f honest old parties had left", [], withheld, five(1, 0)), ("event", "2f had left", [], withheld, five(2, 0), False), ("control", "2f + 1 had left", [], withheld, five(2, 1))],
      "a new move does not end", "all honest disks do not fix the key", False)
print("An erased old place")
table([("event", "its identity secret stays for another key", ["closed"], returns, each()), ("control", "the same", [], returns, each())], "it is repaired to its old share", False)
print("One late read of an old place, beside f old and f' new cheaters")
table([("event", "all have erased", ["erase seed"], coins, each(True, False)),
       ("control", "the same", [], coins, each(True, False)),
       ("event", "others have not erased, and the reader greets", ["erase identity"], greets, each(True, False)),
       ("control", "the same", [], greets, each(True, False)),
       ("event", "the same, where the identity secret stays for another key", [], greets, each(False, False)),
       ("control", "the same, after all have erased", [], greets, each(False, True)),
       ("event", "all have erased, and the source of the purpose seed gave zeros", ["erase identity"], coins, each(True, True)),
       ("control", "the same", [], coins, each(True, True)),
       ("control", "the same with a good source", ["erase identity"], coins, each(True, False)),
       ("event", "a place with no final state, which no rule erases", [], left_out, each(False)),
       ("control", "its caller erased it", [], left_out, each(True))])
