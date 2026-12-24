"""The relay of nunatak_copies_inputs.py, and plays on rounds 0 to 2 and on the store."""
from _nunatak_copies import *


class Run:
    """A relay. It keeps all inputs and a copy of each party after each round. change(run, round, inputs) may alter inputs or parties, and skip holds rounds that are left out."""

    def __init__(r, net, bad=(), roles=(0, 1, 2), who=None, draws=None, clock=1, ids=None, change=None, skip=(), lie=None, stop=9, make=Node):
        r.net, r.roles, r.who = net, roles, who or [net.identity() for _ in range(3)]
        r.ids, r.draws = ids or [w["vk"] for w in r.who], draws or [net.rng.bytes(32) for _ in range(3)]
        r.p = [make(net, i, r.who[i], r.ids, roles, r.draws[i], clock, i in bad) for i in range(3)]
        for i, x in (lie or {}).items():
            r.p[i].lie = x
        r.inp, r.out, r.snap, r.change, r.skip = {}, {}, {}, change, skip
        r.go(0, stop)

    def go(r, a, b):
        for k in range(a, b + 1):
            o = r.out.get(k - 1)
            inp = [{} if k == 0 else {("hello", "bound")[k - 1]: {j: o[j] for j in range(3) if j != i}} if k < 3 else dict(m={j: o[j][i] for j in range(3) if j != i and o[j] and i in o[j]}) for i in range(3)]
            if r.change:
                r.change(r, k, inp)
            r.inp[k] = inp
            r.out[k] = [{} if (k, i) in r.skip else getattr(r.p[i], "r%d" % k)(**inp[i]) for i in range(3)]
            r.snap[k] = [twin(x) for x in r.p]
            if k < 2 and None in r.out[k]:
                return

    def key(r):
        K = {}
        [K.update(x.K) for x in r.p]
        return key_of(K, r.p[0].sid, r.p[0].n)


def whole(*xs):
    """The key that these parties store, if all store and their pieces agree."""
    s = {}
    for x in xs:
        if not x.stored or any((s.setdefault(J, v) != v).any() for J, v in x.stored["s"].items()):
            return None
    return arr(sum(s.values())) if len(s) == 3 else None


def shifted(r, *good): return all(r.p[i].stored for i in good) and whole(*(r.p[i] for i in good)) is not None and bool((whole(*(r.p[i] for i in good)) != r.key()).any())


def puppet(r, me, seen, ss):
    """A party that the adversary plays toward the view of seen, on shared secrets that it knows."""
    x = Node(r.net, me, dict(sk=b"", vk=b"", id=b""), r.ids, r.roles, b"", 0, True)
    x.B0, x.B1, x.ss = dict(seen.B0), dict(seen.B1), ss
    x.keys()
    return x


def known(net):
    """Nobody is corrupt, and the adversary has chosen the draws."""
    r, K = Run(net), {}
    for i in (0, 1):
        x = Node(net, i, dict(sk=b"", vk=r.ids[i], id=b"guess"), r.ids, r.roles, r.draws[i], 1, True)
        [getattr(x, "r%d" % k)(**r.inp[k][i]) for k in range(3)]
        K.update(x.K)
    return bool((key_of(K, r.p[0].sid) == r.key()).all())


def strangers(net, how):
    """Party 1 starts on its old draw and an old disk under a list of strangers, or a copy is given this list in round 1. The strangers sign the old messages.
    True if the twin stores under their list all that party 1 stored under the true one: name, pair keys, pieces, public key and piece hash."""
    r, X = Run(net, bad={2}), [net.identity() for _ in range(3)]
    ids = [X[0]["vk"], r.ids[1], X[2]["vk"]]
    x = Node(net, 1, dict(r.who[1], disk=set()), ids, r.roles, r.draws[1], 1) if how == "start" else r.snap[0][1]
    if how == "start":
        x.r0()
    rd = x.r1(**r.inp[1][1], ids=ids)["rd"]
    x.r2(bound={j: dict(b, rd=rd, sig=net.sign(X[j]["sk"], *x.bound(j, rd, b["cts"]))) for j, b in r.inp[2][1]["bound"].items()})
    [getattr(x, "r%d" % k)(**r.inp[k][1]) for k in range(3, 10)]
    return bool(x.stored) and x.stored["ids"] == ids and H(dict(x.stored, ids=r.ids)) == H(r.p[1].stored)


def two_places(net, how):
    """One honest identity is started at the number of the cheater too, on a copy of its host or on the one disk, or the cheater holds two numbers.
    True if both shares are stored, or with place if the share of the cheater's number is."""
    a, b, c = (net.identity() for _ in range(3))
    if how == "twice":
        r = Run(net, bad={1, 2}, who=[a, c, c])
        return whole(*r.p) is not None and bool((whole(r.p[1], r.p[2]) == r.key()).all())

    def change(r, k, inp):
        for i in (1, 2) if k == 2 else ():
            m = inp[i]["bound"][0]
            inp[i]["bound"][0] = dict(m, sig=net.sign(c["sk"], *r.p[0].bound(0, m["rd"], m["cts"])))
    r = Run(net, who=[dict(a, disk=set()) if how == "copies" else a, a, b], ids=[c["vk"], a["vk"], b["vk"]], change=change)
    if how == "place":
        return whole(r.p[0], r.p[2]) is not None and r.p[0].stored["ids"] == r.ids
    return whole(r.p[0], r.p[1]) is not None and bool(r.p[2].stored)


def passed_off(net, how):
    """The cheater holds number 2. An honest party runs at this number on a list of strangers, and the cheater and the strangers sign the messages of round 1 anew.
    The party is an outsider, a copy of the host of number 1, or this host on its one disk, which gets the last delivery of the true list before the other one or after it."""
    who, X = [net.identity() for _ in range(3)], [net.identity() for _ in range(3)]
    host = X[2] if how == "outsider" else dict(who[1], disk=set()) if how == "copy" else who[1]
    ids = [X[0]["vk"], X[1]["vk"], host["vk"]]

    def change(r, k, inp):
        again = lambda w, j, rd: dict(r.out[1][j], rd=rd, sig=net.sign(w["sk"], *r.p[2].bound(j, rd, r.out[1][j]["cts"])))
        if k == 0:
            r.p[2] = Node(net, 2, host, ids, r.roles, net.rng.bytes(32), 1)
        if k == 2:
            inp[0]["bound"][2] = inp[1]["bound"][2] = again(who[2], 2, r.out[1][0]["rd"])
            inp[2]["bound"] = {j: again(X[j], j, r.out[1][2]["rd"]) for j in (0, 1)}
    r = Run(net, who=who, change=change, skip={(9, 1)} if how == "after" else ())
    if how == "after":
        r.p[1].r9(**r.inp[9][1])
        return whole(r.p[0], r.p[2]) is not None and net.refused == [(1, "r9", "one share")]
    return whole(*r.p) is not None and r.p[2].stored["ids"] == ids


def same_coins(net):
    """A copy of party 2 encapsulates to a key of the adversary in place of the key of party 1."""
    r, (dk, ek) = Run(net, bad={0}), net.pair("kem")
    hello = wire(r.inp[1][2]["hello"])
    hello[1]["ek"][2] = ek
    ss = net.encaps(r.out[0][1]["ek"][2], net.coins[ek, r.snap[0][2].r1(hello=hello)["cts"][1]])[1]
    return bool((key_of({**r.p[0].K, 0: H("pair", ss, r.p[0].sid)}, r.p[0].sid) == r.key()).all())


def played(net, how):
    """Party 0 is corrupt. The adversary plays one honest party toward the other."""
    dk, ek = net.pair("kem")
    victim, gone = (1, 2) if how == "ciphertext" else (2, 1)

    def change(r, k, inp):
        if how == "unsigned" and k == 0:
            r.p[1] = Node(net, 1, dict(sk=b"none", vk=r.ids[1], id=b""), r.ids, r.roles, b"", 1, True)
        if how == "key" and k == 1:
            for i in (0, 2):
                inp[i]["hello"][1] = dict(inp[i]["hello"][1], ek={2: ek})
        if how != "unsigned" and k == 2:
            if how == "ciphertext":
                ct, r.ss = net.encaps(r.out[0][1]["ek"][2], b"known")
                for i in (0, 1):
                    inp[i]["bound"][2] = dict(inp[i]["bound"][2], cts={**inp[i]["bound"][2]["cts"], 1: ct})
            else:
                r.ss = net.decaps(dk, r.out[1][2]["cts"][1])
        if how != "unsigned" and k == 3:
            r.p[gone] = x = puppet(r, gone, r.p[0], {0: r.p[0].ss[gone], victim: r.ss})
            r.out[2][gone] = x.deal()
            for i in range(3):
                inp[i]["m"].update({gone: r.out[2][gone][i]} if i in r.out[2][gone] else {})
    r = Run(net, bad={0}, change=change)
    return bool(r.p[victim].stored) and bool((whole(r.p[victim], r.p[0]) == key_of({**r.p[0].K, **r.p[gone].K}, r.p[0].sid)).all())


def reflected(net, k):
    """A message goes back to its sender."""
    def change(r, n, inp):
        if n == k == 2:
            inp[1]["bound"][2] = r.out[1][1]
        if n == k == 5:
            inp[0]["m"][1], inp[1]["m"][0] = r.out[4][0][1], r.out[4][1][0]
    r = Run(net, bad={2}, change=change)
    return bool(r.p[0].stored or r.p[1].stored)


def dealers(net):
    """The second signer is corrupt. Copies of the dealer get other ciphertexts on its link."""
    r = Run(net, bad={2})
    e, alive = r.p[2], np.ones((2 * C, 3), bool)
    for n in range(8):
        ct, ss = net.encaps(r.out[0][0]["ek"][2], b"other %d" % n)
        b, x = wire(r.inp[2][0]["bound"]), twin(r.snap[1][0])
        b[2]["cts"][0] = ct
        b[2]["sig"] = net.sign(r.who[2]["sk"], *e.bound(2, b[2]["rd"], b[2]["cts"]))
        y = twin(r.snap[1][2])
        y.B1[2], y.ss[0] = b[2]["cts"], ss
        y.r2(**r.inp[2][2])
        o = raw(y.unpad({0: x.r2(bound=b)[2]}, 0, 2, 12 * C + 6 * SLOTS[0])[:12 * C])
        for g in range(3):
            alive[:, g] &= (arr(hot((g + e.x[1]) % 3) - hot((g + y.x[1]) % 3)) == arr(e.o2 - o)).reshape(-1, 2).all(1)
    return bool((alive.sum(1) == 1).all() and (lift((alive.argmax(1) + e.x[0] + e.x[1]) % 3) == r.key()).all())


def reused(net):
    """All draws repeat at a later clock."""
    a = Run(net, bad={2})
    b = Run(net, bad={2}, who=a.who, draws=a.draws, clock=2)
    return bool(b.p[0].stored) and a.p[0].stored["K"][2] == b.p[0].stored["K"][2] and a.p[0].rho != b.p[0].rho
