"""The last openings of a scalar form, in which one secret bit for each attempt decides a release and attempts come in blocks, on an ideal engine, for stateless_gyre_inputs.py.

An ideal part stands for all steps before these openings. It draws a short nonce y and a bit b for each attempt, gives each party its share of b, and opens y less a mask and the high bits of A y.
The mask is labelled, and stands for the rounded pieces with their dithers. The challenge c hashes mu and these high bits, and the response is z = y + c s1.
A public test on a hash of z stands for the verifier.
"""
from _stateless_gyre_ends import *


def passes(z): return G("public test", z)[0] < 200


def nonce(n, c, label, k):
    """The nonce of attempt k and its challenge. Only the ideal part and the judge of an honest run read the nonce."""
    y = vals(G("ideal nonce", n.key["seeds"], label, k), n.p.nl) % G1 - G1 // 2
    return y % Q, n.p.ball(challenge(c["mu"], high_bits(n.p.A(c["rho"], y))))


class Block(Holder):
    def parts(s, c, block, k):
        label = (c["ver"], c["kd"], c["mu"], block)
        (y, ch), place = nonce(s.net, c, label, k), s.form("place names attempt", k)
        shown = (y - sum(vals(x, len(y), ("input", label, place)) for x in s.net.key["seeds"].values())) % Q
        mask = s.rand(c, 1, "bit", label, k)
        bit = G("ideal bit", s.net.key["seeds"], label, k)[0] % 2 - sum(vals(x, 1, ("bit", label, k)) for x in s.net.key["seeds"].values())
        return dict(b=(mask + bit) % Q, z=(s.rand(c, len(y), "input", label, place) + shown + c["p"].turn(ch, c["s1"])) % Q, c=ch, shown=shown, V=G("V", label))

    def took(s, c, block, what, k, opens):
        x = s.parts(c, block, k)
        s.must((what, k) in opens)
        return s.opened(c, x["V"], (what, k), x[what], opens[what, k])

    def closed(s, c, block, k, opens): return s.took(c, block, "b", k, opens)[0] != 1 or not passes(s.took(c, block, "z", k, opens))

    @step("kd", "msg", "block", "what", "k", "opens", "below")
    def give(s, kd, msg, block, what, k, opens, below):
        c = s.setting(kd, b"", msg, {})
        s.need(block_low=block >= 0, block_high=block < 256)
        if what == "closed":
            s.must(all(below.get(b) == s.cookie(c, b, 0, b"", "closed") for b in range(block)) and all(s.closed(c, block, i, opens) for i in range(4)))
            return s.cookie(c, block, 0, b"", "closed")
        if what == "z":
            s.need(lower_blocks=all(below.get(b) == s.cookie(c, b, 0, b"", "closed") for b in range(block)), earlier=lambda: all(s.closed(c, block, i, opens) for i in range(k)),
                   bit=lambda: s.took(c, block, "b", k, opens)[0] == 1)
        x = s.parts(c, block, k)
        return dict(vec=x[what], tags=s.tags(c, "open", x["V"], s.form("open step", (what, k)), G(x[what])))


def blocks(n):
    n.born(yes=MANY)
    for x in n.P.values():
        x.__class__ = Block
    return n


class Line:
    """The openings of one block, as each party was shown them."""

    def __init__(r, n, msg, block=0, below=None): r.n, r.msg, r.block, r.below, r.opens, r.got = n, msg, block, below or {}, {j: {} for j in n.all}, {}
    def give(r, j, what, k): return r.n.P[j].give(kd=r.n.key["kd"], msg=r.msg, block=r.block, what=what, k=k, opens=r.opens[j], below=r.below.get(j, {}))

    def open(r, what, k):
        got = r.got[what, k] = {j: o for j in r.n.all for o in [r.give(j, what, k)] if o}
        for j in r.n.all:
            r.opens[j][what, k] = dict(vecs={i: got[i]["vec"] for i in [i for i in got if i != j][:r.n.d]}, tags={i: x["tags"].get(j) for i, x in got.items() if i != j})
        return at({j: x["vec"] for j, x in list(got.items())[:r.n.d + 1]}, 0) if len(got) > r.n.d else None


def scalar_sign(n, msg):
    below = {j: {} for j in n.all}
    for block in range(9):
        r = Line(n, msg, block, below)
        for k in range(4):
            if r.open("b", k)[0] == 1 and passes(z := r.open("z", k)):
                return block, k, z
        [below[j].update({block: r.give(j, "closed", 0)}) for j in n.all]


def scalar(n, how):
    c = blocks(n).C[0]
    bits = lambda m, block=0: [int(Line(n, m, block).open("b", k)[0]) for k in range(2)]
    if how == "bit":      # the response of an attempt that the test rejects
        r = Line(n, next(m for m in MANY if bits(m)[0] == 0))
        r.open("b", 0)
        return r.open("z", 0) is not None
    if how == "place":      # two responses on nonces under one mask, whose difference has opened
        m = next(m for m in MANY if bits(m) == [1, 1] and scalar_sign(n, m)[:2] == (0, 1))
        r, x = Line(n, m), n.P[c]
        z = [r.open("z", k) for k in range(2) if r.open("b", k) is not None]
        a, b = (x.parts(x.setting(n.key["kd"], b"", m, {}), 0, k) for k in range(2))
        return n.falls(n.p.undo(a["c"] - b["c"], (z[0] - z[1] - a["shown"] + b["shown"]) % Q))
    for m in MANY[:40]:      # a second signature beside the first one
        if scalar_sign(n, m)[:2] != (0, 0):
            continue
        block, k = dict(low=(-1, 0), high=(256, 0), lower=(1, 0)).get(how, (0, 1))
        r = Line(n, m, block)
        b = [r.open("b", i) for i in range(k + 1)]
        if b[k] is None or b[k][0] != 1:
            continue
        if how == "step":      # the vector and tag of an honest party on the bit of attempt 1 stand for attempt 0
            x, C = n.P[c], n.P[c].setting(n.key["kd"], b"", m, {})
            for j in n.good:
                i = next(i for i in n.good if i != j)
                v = r.got["b", 1][i]
                line = at({j: r.got["b", 0][j]["vec"], i: v["vec"]}, c)
                r.opens[j]["b", 0] = dict(vecs={i: v["vec"]}, tags={i: v["tags"][j], c: x.tag(C, "open", c, j, x.parts(C, 0, 0)["V"], x.form("open step", ("b", 0)), G(line))})
        z = r.open("z", k)
        if z is not None and passes(z):
            return True
    return False
