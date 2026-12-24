"""Plays on labels and on what a place keeps over epochs (attack 2 of proofs/adaptive-robust.md), for adaptive_robust_inputs.py."""
from _adaptive_robust_dealt_blame import *


def spy(L, B, procs):
    """The key, if known leaves, public items and the response give it. procs holds the process of each dealer, whose channels name the leaves."""
    net, l0 = L.net, 0
    for i in B["dealers"]:
        c, pts = procs[i].blocks[B["name"]]["core"], {}
        for l in set(B["served"]) - {i}:
            lf = c.lf(i, l, "work")
            if lf in net.close():
                pts[l] = point(procs[i], c.B, i, l, lf, B["items"][i, l])[0]
        if len(pts) <= L.f:
            return None
        l0 += at(dict(sorted(pts.items())[:L.f + 1]), 0)[ROW.index("l")]
    return (B["sig"] - B["o"][1][0] - l0) * inv(coin("c", B["V"], b"m")) % P


def signed(L, b=0, **more):
    B = L.open(b, **more)
    if not (B and L.run(B)):
        return None
    [x.approved.add(b"m") for x in L.p.values()]
    B["sig"] = L.use(B, b"m")
    return B


def mixed(f):
    """One honest process runs labels of its own, and the others those of the base."""
    def play(net):
        v = f + 2
        L = pipe(net, f, form=lambda j: "named" if j == v else "plain")
        B = signed(L, dealers=[j for j in sorted(L.p) if j != v][-2 * f - 1:] if f > 1 else [1, 2, 4])
        return bool(B) and spy(L, B, L.p) == net.key
    return play


def copied(net):
    """The cheater signs the ciphertext and root of an honest channel as its own, and lists an honest key in its life."""
    L = pipe(net)
    ch = L.p[1].send_channel(life=L.p[3].life, co="hub", range=0)["body"]
    c = L.p[4]
    mine = dict(ch, **{"from": lid(c.life), "key": H(L.p[3].life["keys"][4])})
    net.show(L.p[3].take_channel(life=c.life, ch=dict(mine, sig=c.base(*chan(mine)))))
    keys = c.life["keys"] | {1: L.p[3].life["keys"][1]}
    net.show(L.p[1].send_channel(life=dict(party=4, keys=keys, sig=c.base("life", keys)), co="hub", range=0))
    B = signed(L, dealers=[1, 2, 4])
    return bool(B) and spy(L, B, L.p) == net.key


class Machine(Reader):
    """It holds places, each with an identity key and one process."""

    def __init__(s, net, name):
        Party.__init__(s, net, name)
        s.places, s.pair = {}, None

    @step("order")
    def birth(s, order):
        if s.pair is None or forms(s, "fresh identity keys"):
            s.pair = s.net.pair("sig")
        s.places[order] = dict(pair=s.pair)
        return s.pair[1]

    @step("order", "keys", "source")
    def approve(s, order, keys, source):
        """A word of the caller."""
        s.form(s.places[order]["pair"][1] in keys.values())
        s.need(no_key_of_the_source=not set(keys.values()) & set(source.values()))
        return True

    @step("order")
    def erase(s, order):
        """The trigger is tested as in the base."""
        x = s.places.pop(order)
        if not forms(s, "a process ends with its place"):
            s.places["left", order] = dict(process=x["process"])
        return True

    def read(s):
        for x in s.places.values():
            s.net.tell(*x.get("pair", ())[:1], *x["process"].dk.values(), *(k for _, k in x["process"].sent.values()), *(k for _, k in x["process"].got.values()))


def epoch(net, M, order, f, bad, source=None, key=None):
    """A committee on the machines M, by an ideal move. Gives None if a machine refuses."""
    keys = {j: m.birth(order=order) for j, m in M.items()}
    if source and not all(m.approve(order=order, keys=keys, source=source) for m in M.values()):
        return None
    L = pipe(net, f, sig={j: m.places[order]["pair"] for j, m in M.items()}, key=key, bad=bad)
    for j, m in M.items():
        m.places[order]["process"] = L.p[j]
    return L


def epochs(net, f, read):
    """The machines in read are read in the first epoch, and the last f are controlled in the second."""
    N = 3 * f + 1
    M = {j: Machine(net, j) for j in range(1, N + 1)}
    one = epoch(net, M, 1, f, [])
    B = signed(one)
    [M[j].read() for j in read]
    two = epoch(net, M, 2, f, range(N - f + 1, N + 1), one.rec["vk"], net.key)
    if two:
        [m.erase(order=1) for m in M.values()]
    return M, one, B, two


def kept_lives(f):
    def play(net):
        M, one, B, two = epochs(net, f, range(1, f + 1))
        [M[j].read() for j in net.bad]
        return spy(one, B, one.p) == net.key
    return play


def kept_names(f):
    """Old identity keys sign lives and tags in the new committee. One honest party approves."""
    def play(net):
        read = list(range(2, f + 2))
        M, one, _, L = epochs(net, f, read)
        if not L:
            return False
        for j in read:
            L.p[j] = Process(net, dict(net.disk[j], sk=one.p[j].sk, share=0), True)
        who = [1] + read + sorted(net.bad)
        B = L.open(0, served=who)
        if not (B and L.run(B, who)):
            return False
        [L.p[j].approved.add(b"m") for j in who]
        L.use(B, b"m")
        l1 = at({j: [L.p[j].blocks[B["name"]]["core"].X()["l"]] for j in who[1:f + 2]}, 1)[0]
        s1 = (B["z"][1][0] - B["o"][1][0] - l1) * inv(coin("c", B["V"], b"m")) % P
        return at({1: [s1]} | {j: [L.p[j].share] for j in net.bad}, 0)[0] == net.key
    return play


def kept_frame(f):
    def play(net):
        M, one, _, L = epochs(net, f, range(2, f + 2))
        return bool(L) and named_by(L, 1, liars(L, 1) + [Process(net, dict(net.disk[j], sk=one.p[j].sk), True).verdict(1) for j in range(2, f + 2)])
    return play


def old_verdicts(net):
    """True verdicts on line 4 of the first committee meet the second, where a new machine holds this line."""
    M = {j: Machine(net, j) for j in range(1, 5)}
    one = epoch(net, M, 1, 1, [4])
    _, B = dead(net, None, L=one)
    v = [one.p[x].replay(**one.case(B, 4, [k for k, y in enumerate(B["got"][4]) if y["kind"] == "terms"][0])) for x in (1, 2)]
    M[4] = Machine(net, 5)
    L = epoch(net, M, 2, 1, [], one.rec["vk"], net.key)
    return bool(L) and named_by(L, 4, v)


def over(f):
    def play(net):
        M, one, B, two = epochs(net, f, [])
        C = two.open(0)
        [m.read() for m in list(M.values())[:f]]
        return B["sig"] is not None and two.run(C) and signs(two, C) and spy(one, B, one.p) is None
    return play


def other_level(L, B, case):
    """The last message names the next level, which leaves the view as it is."""
    n, m = case["taken"][-1]
    case["taken"][-1] = n, dict(m, level=m["level"] + 1)
