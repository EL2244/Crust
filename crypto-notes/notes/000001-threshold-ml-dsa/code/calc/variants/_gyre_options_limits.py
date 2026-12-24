"""Moves that work under all rules, for gyre_options_inputs.py: limits that section 10 of proofs/gyre.md and B.9 of specs/gyre.md state. how is "" for the move, and names its control otherwise."""
from _gyre_options_seeds import *


def same_fault(n, how=""):
    """Members 1 and 2 take the same wrong c, and corrupt member 4 tags it. The play wins if a share of step 2 leaves member 1."""
    g = Game(n, ("c",))
    g.make()
    for j in (1, 4) if how else (1, 2, 4): g.H[j].fault = "c"
    b = g.signing()
    b.sign(b"m")
    return any(stage == "second" and 1 in vec for stage, vec, _ in b.opens)


def one_batch(n):
    """At 5 of 7 with a dealt zero, one fault in one batch beside f = 2 corrupt members."""
    g = Game(n, ("zero",), (7, 5, 2), (6, 7))
    g.make()
    g.H[1].fault = "c"
    b = g.signing()
    b.sign(b"m")
    return same(joined({1: leak(b, 1), **{j: x.fresh_share for j, x in b.x.items() if x.corrupt}}), g.truth())


def changed_gifts(n, how=""):
    """Host 1 keeps its master seed, and is read after the key has moved. With the key of corrupt member 4 it signs recorded gifts, moved by a line that is 1 at 0 and 0 at the third giver. The holder's verdicts show the random bits."""
    g, h, t = setup(n)
    b = given(g, t)
    b.finish(h)
    how == "erased" or g.H[1].disk["left"].append(g.H[1].disk["at"][1]["master"])
    g.move(g.k, (8, 9, 10, 11))
    if any(g.H[j].disk["at"][1]["link"] for j in (1, 2, 3)): return False
    how == "stop" and h.stop(label=1)
    keys, r = {4: g.H[4].disk["at"][1]["master"], **{1: x for x in g.H[1].read()["left"] if how != "one key"}}, []
    for k in range(BITS):
        gifts = {j: b.gifts[j] for j in (1, 2, 4)}
        for j, master in keys.items():
            ct, enc = gifts[j][2]
            moved = (enc + (np.arange(BITS) == k) * int(lag((0, 2), (j,))[0][0])) % p
            gifts[j] = {0: H(ct, moved)}, n.sign(master[:32], "given", n.task(t), b.sid, b.V_gift, {0: H(ct, moved)}), (ct, moved)
        r.append(not h.mask(t=t, sid=b.sid, V=b.V_gift, gifts=gifts))
    return same(unmasked(b.d[0], np.array(r, np.int64)), g.s)


def stopped(n, how):
    """An import that the holder stops once d has left. If how is "erased", the members then erase the seeds of this label, as on a purpose that is given up."""
    g, h, t = setup(n, bad=())
    b = given(g, t)
    b.d = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)
    h.stop(label=1)
    how == "erased" and [x.erase(1) for x in g.hosts(t["rec"]).values()]
    return g, b


def open_links(n, how=""):
    g, b = stopped(n, how)
    links = {j: g.H[j].read()["at"][1]["link"] for j in ((1,) if how == "one seed" else (1, 2))}
    return all(links.values()) and same(unmasked(b.d[0], at0({j: b.shadow(j, x).bits for j, x in links.items()})), g.s)


def held_back(n, how=""):
    g, b = stopped(n, how)
    return bool(b.take(*b.d)) and any(x[0] == "mask" for x in g.signing(B=12).sign(b"m").values())


def withheld(n, how=""):
    """All four members store. The play wins if the holder still has its key after it has counted."""
    g, h, t = setup(n)
    b = given(g, t)
    b.finish(h)
    h.finish(t=t, certs=[x for x in certs(b) if how or x[0] != 4], **group_signs(g, h, t))
    return len(g.shares(g.k)) == 4 and bool(h.disk["stock"])


def two_keys(n, how=""): g, h, t = setup(n, bad=(), second=None if how else n.pair("sig")[1]); return not whole(g, h, t)


def silent_maker(n, kind, how=""):
    """Maker 1 hands no seed. The play wins if no honest party stores a share under its record."""
    g = Game(n, ("seeds",), bad=(1,))
    old, plain = kind == "move" and g.make(g.keys((8, 9, 10, 11), form=())), g.hand
    g.hand = lambda t, which: plain(t, which, lambda i, U, l, x: x if how or i != 1 else None)
    if kind == "make": g.make()
    if kind == "move": g.move(old, (1, 2, 3, 4))
    if kind == "import":
        h = Holder(n, "holder")
        given(g, g.importing(h)).finish(h)
    return not any(g.H[j].disk["at"][len(g.on)]["share"] for j in (2, 3, 4))


def barred_proof(n, how=""):
    """Newcomer 1 is told a false hash for the set that holds its point. The play wins if all newcomers hold the new name, and neither the lists as told, nor the true list, nor a second take gives a proof."""
    g = Game(n, ("seeds",), bad=())
    old = g.make(g.keys((8, 9, 10, 11), form=()))
    b = g.move(old, (1, 2, 3, 4), hashes=lambda r, l: {**g.hashes(r), (1,): H("false")} if l == 1 and not how else g.hashes(r))
    true = g.hashes(b.t["new"])
    again = g.H[1].take(t=b.t, sid=b.sid, V=b.V, gifts=b.to(1), hashes=true)
    [x.proof(t=b.t, sid=b.sid, V=b.V, gifts=b.to(1), acks={**b.acks, 1: again or b.acks[1]}, lists=dict.fromkeys(b.acks, H(true))) for x in g.hosts(old["rec"]).values()]
    return len(g.shares(b.k)) == 4 and len(g.shares(old)) == 4
