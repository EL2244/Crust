"""A toy of the engine for large groups (proofs/seed-engine-large.md) on real dealings from pair keys, with four lanes in GF(256).

Run:  python3 large_engine_toy.py          (about seven minutes; --small leaves out the run among 100)
Real, on points: dealings from pair keys, the mix, slices, kept places of both kinds, lifts, Join, both echoes, notes, levels, the test of form, Open, Blind and the last list.
Ideal: arrays hold the points of all parties in place of messages, and a move changes an array at a named step. A party that has stopped sends no further MAC and no
term of Blind, but its terms at kept places and levels and its points in lists still count, which only helps a move. The notes are a hash of the seed of the run. The parties that get
no slice are the first f. Where a move needs weights or an error of the check, which follow from public values, it takes them from a first run on the same seed.
Smaller: check rings with residue fields of 72, 72 and 69 bits, and one or two levels. There is no link: the tree is one layer over GF(2^16), with no wires.
A result is the number of parties that pass with the verdict of a judge on outputs, or 0 with the first test that nobody passes.
Where a play reads a hidden value, its reader gets the messages, the lists and what the parties of C hold, and a judge compares the result with the true value.
"""
import copy
import sys
from itertools import product

from _large_engine import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def run(M, f, k, seed, drop=(), move=None, rings="ERF", unpack=True):
    """One sealed batch. Gives the batch, the parties that pass, and whether two panels read the true outputs."""
    s = Batch(M, f, k, seed, drop, move)
    gE, V = s.G("E"), 4 * k
    E, rot = gE.R, np.roll(np.arange(V), 5)
    keep = lambda g, perm=None: [(mm(g.out if perm is None else g.out[:, perm], g.inn, g.R.mod), False)]
    va, vb, J = (E.rnd((1, V), seed, x) for x in "abJ")
    try:
        s.macs("join", lambda j, v: b"", lambda j, v: b"")
        a, b = s.own("E", 0, va, "a")[0], s.own("E", 1, vb, "b")[0]
        r1, r2 = s.source("E", "wire", 2, "r")
        gate, turn = s.draw("E", "gate", 2, "gate", keep(gE)), s.draw("E", "turn", 1, "turn", keep(gE, rot))
        cut = unpack and s.draw("E", "cut", 1, "cut", [(mm(gE.out[:, 4 * i:4 * i + 4], E.IN, 2), True) for i in range(k)])
        plain, one = s.draw("E", "wire", 1, "mask"), lambda x, i: (x[0][i], x[1][i])
        if "R" in rings:
            gR = s.G("R")
            rho, zd, zc = s.lifts(2, "rho")
            sq, ring, single = s.draw("R", "cover", 2, "square"), s.draw("R", "gate", 1, "x", keep(gR)), s.draw("R", "single", 1, "mask u")
            code = np.zeros((3, M), np.int64)
            code[:, :f + 3] = [np.roll([1] * (f + 1) + [0, 0], i) for i in range(3)]
            dither, parts = s.mixed("R", code, "dither", 16)
            key = int(gR.R.rnd((1,), seed, "key")[0])
            lasting = gR.poly(np.tile(gR.R.one * key, k)[None], gR.R.rnd((1, 8 * f), seed, "key points"))[0]
        if "F" in rings:
            gF = s.G("F")
            p1, times = s.source("F", "whole", 1, "p")[0], s.draw("F", "gate", 1, "times", keep(gF))
            sign = np.array([[(-1) ** (j * i) * (j <= f + i) for j in range(M)] for i in range(2)])
            line, numbers = s.mixed("F", sign, "line")
        s.supplies(rings, dict(E=[3, 3], R=[4, 4], F=[2, 2]))
        s.reply("round 1", b"")
        c = s.kept("E", [(1, a, b), (1, r1, None)], one(gate, 0), "c")
        s.echo("first echo", True)
        d = s.kept("E", [(1, c, r2)], one(gate, 1), "d")
        h = s.by_values("E", [(c, d, s.pick("E", None, J[0])), (a, None, s.pick("E", rot))], one(plain, 0), "h")
        t = s.kept("E", [(1, h, c), (1, b, None)], one(turn, 0), "t", rot)
        singles = s.kept("E", [(1, t, None)], one(cut, 0), "singles", unpack=True) if unpack else []
        if "R" in rings:
            l0 = s.lifted([(1, d, h), (1, a, None)], rho[0], (zd[0], zc[0]), (sq[0][0, 0], sq[1][0, 0]), 17, "l0")
            l1 = s.lifted([(1, t, None)], rho[1], (zd[1], zc[1]), (sq[0][1, 0], sq[1][1, 0]), 13, "l1")
            x = s.kept("R", [(1, l0[1], l0[2]), (16, l1[1], l1[2])], one(ring, 0), "x")
            U = np.tile(gR.R.OUT.T[:, None], (1, k, 1))
            u = s.by_values("R", [(x, lasting, U)], one(single, 0), "u", True)
        if "F" in rings:
            y = s.kept("F", [(1, p1, line[0]), (1, line[1], None)], one(times, 0), "y")
        s.check()
    except Stop as why:
        return s, 0, str(why)

    def read(g, w, single=False):
        deg, out = f if single else g.d, []
        for who in (tuple(range(deg + 1)), tuple(range(M - deg - 1, M))):
            full = mm(w[list(who)].reshape(1, -1), g.through(0, who), g.R.mod).reshape(M, -1)
            out.append(g.values(full)[:g.R.l if single else None])
        return out[0] if (out[0] == out[1]).all() else out[0] * 0 - 1
    vc = va[0] * vb[0] + read(gE, r1) & 1
    vd = vc * read(gE, r2)
    vh = J[0] * vc * vd + va[0][rot] & 1
    vt = (vh * vc + vb[0] & 1)[rot]
    true = [(read(gE, w) == v).all() for w, v in ((a, va[0]), (c, vc), (d, vd), (h, vh), (t, vt))] + [(read(gE, singles[i], True) == vt[4 * i:4 * i + 4]).all() for i in range(len(singles))]
    s.log["values"] = dict(a=va[0], b=vb[0], c=vc, r2=read(gE, r2))
    s.log["single outputs"] = [(gE, x, vt[4 * i:4 * i + 4]) for i, x in enumerate(singles)]
    if "R" in rings:
        vx = (vd * vh + va[0] & 1) + 16 * vt
        s.log["single outputs"].append((gR, u, vx.reshape(k, 4).sum(0) * key % gR.R.mod))
        true += [(read(gR, x) == vx).all(), (read(gR, u, True) == vx.reshape(k, 4).sum(0) * key % gR.R.mod).all(), all((read(gR, dither[i]) == code[i] @ parts).all() for i in range(3))]
    if "F" in rings:
        rows = sign @ numbers % Q
        true += [(read(gF, y) == (read(gF, p1) * rows[0] + rows[1]) % Q).all()]
    return s, int(s.alive.sum()), "true" if all(true) else "false"


M, F, K = 11, 3, 3
gE, gR, gF = (geo(r, M, F, K) for r in "ERF")
flip = lambda *at: lambda x, *_: x ^ np.isin(np.arange(x.size), at).reshape(x.shape)
add = lambda g, word, i=0: lambda x, *_: (x + (np.arange(len(x)) == i)[:, None, None] * word) % g.R.mod
poly = lambda g, slots, single=False: g.poly(np.array(slots)[None] % g.R.mod, np.zeros((1, F * g.R.w), np.int64), single)[0]
word = lambda g: mm(g.R.rnd((1, (M - K - F) * g.R.w), "word"), g.through(K, tuple(range(M - K)))[(K + F) * g.R.w:], g.R.mod).reshape(M, -1)      # zero on the slots and at the parties that get no slice, of degree M - 1
junk = echelon(np.c_[gE.out, np.eye(8 * K, dtype=np.int64)], 2, range(4 * K))[0][-1, 4 * K:]
high = poly(gR, np.r_[np.zeros(8, np.int64), gR.R.rnd((8 * (K - 1),), "high")])      # zero on slot 1 and at the parties that get no slice, of degree f'


def pair(name, drop, move, **k):
    """The move under all rules and with one rule dropped."""
    kept, lost = run(M, F, K, 1, (), move, **k)[1:], run(M, F, K, 1, drop, move, **k)[1:]
    check("%s: %s under all rules, %s without" % (name, kept, lost), kept[0] == 0 and lost == (M, "false"))


def span(rows, target):
    pack = lambda v: int.from_bytes(np.packbits(np.asarray(v, np.uint8)).tobytes(), "big")
    return solve2([pack(r) for r in rows], pack(target))


def hidden(g, G, C):
    """A basis of the codewords that vanish on C."""
    cols = [c for c in range(G.shape[1]) if c // g.R.w % g.M in C]
    S, piv = echelon(G, g.R.mod, cols)
    return S[len(piv):]


def claim(seed, drop):
    """An honest owner claims ab = c, and a is moved in one lane. Gives whether the last sum is not zero, and the bit of b in this lane."""
    shift = gE.poly(gE.inn[seed % 12][None], np.zeros((1, 8 * F), np.int64))      # zero at the owner and the other parties that get no slice
    s, (va, vb) = Batch(M, F, K, seed, drop, {"a": lambda x: x ^ shift}), (gE.R.rnd((1, 12), seed, x) for x in "ab")
    a, b, c = (s.own("E", 0, v, n)[0] for v, n in ((va, "a"), (vb, "b"), (va * vb, "c")))
    s.supplies("E", dict(E=[3, 3]))
    s.reply("round 1", b"")
    s.row("E", "own claim", [(a, b, s.pick("E")), (c, None, s.pick("E", None, -1))])
    try:
        s.echo("first echo", True)
        s.check()
    except Stop:
        pass
    return (int(s.log["error"]["E"].any()) if "error" in s.log else None), int(vb[0][seed % 12])


GATE = [(mm(gE.out, gE.inn, 2), False)]
through = lambda g, slots, x, C: g.poly(np.atleast_2d(slots) % g.R.mod, np.broadcast_to(x[list(C)].reshape(1, -1), (len(np.atleast_2d(slots)), len(C) * g.R.w)), False, C)      # wires with these slots that meet x on C
lanes_off = lambda C: through(gE, gE.inn, np.zeros((M, 8), np.int64), C)      # for each value over bits, the wire that holds it alone and is zero on C
bits = lambda c: np.array([c >> v & 1 for v in range(12)])


def fitting(rows, free, target):
    """Vectors of 12 bits whose sum of rows meets the target up to the span of 'free': their number, and one of them."""
    c, rank = span([*rows, *free], target)
    return (0, None) if c is None else (1 << 12 - rank + span(free, target)[1], bits(c))


def bare_gate(seed, drop):
    """One gate ab, where a cheater owns b. Gives the number of values of a that fit the messages, and whether the one that is read is true."""
    C, s, (va, vb) = (1, 9, 10), Batch(M, F, K, seed, drop), (gE.R.rnd((1, 12), seed, x) for x in "ab")
    a, b, (d, c) = s.own("E", 0, va, "a")[0], s.own("E", 1, vb, "b")[0], (x[0] for x in s.draw("E", "gate", 1, "gate", GATE))
    s.kept("E", [(1, a, b)], (d, c), "c")
    part, zero = int("cover" not in drop), np.zeros(8 * K, np.int64)
    known = np.isin(np.arange(M), C)[:, None] * (d ^ c)[1] if part else through(gE, zero, (d ^ c)[0], C)[0]      # a word that meets the cover, or the mask, on C
    target = s.log["message", "c"] ^ c[part] ^ known ^ gE.R.mul(through(gE, zero, a, C)[0], b)
    free = hidden(gE, gE.code("gate", GATE), C).reshape(-1, 2, M * 8)[:, part]
    n, got = fitting(gE.R.mul(lanes_off(C), b).reshape(12, -1), free, target.ravel())
    return n, n == 1 and bool((got == va[0]).all())


def square(seed, moved):
    """A drawn residue a in each slot, one false point, and a^2 opened on a zero cover after the first echo. Gives the number of vectors that fit the reply, and whether a and -a are among them."""
    C, off = (0, 1, 2), moved * (np.arange(M) == 5)[:, None]
    s = Batch(M, F, K, seed, (), {"x": lambda v: (v + off) % Q})
    x, (d, c) = s.source("F", "whole", 1, "x")[0], (v[0, 0] for v in s.draw("F", "cover whole", 1, "zero"))
    s.reply("round 1", b"")
    s.echo("first echo", True)
    assert s.alive.all()
    shown, t, root = gF.slots((x * x - d + c) % Q), np.arange(Q), np.full(Q, -1)
    root[t[:Q // 2 + 1] ** 2 % Q] = t[:Q // 2 + 1]
    roots = np.array([root[(shown[i] - gF.L[i, 5, 0] * ((2 * t + moved) * moved % Q)) % Q] for i in range(K)])      # for each true point t of party 5, the roots in each slot
    t, roots = t[(roots >= 0).all(0)], roots[:, (roots >= 0).all(0)]
    base, unit = through(gF, np.zeros(K, np.int64), x, C)[0, 5, 0], through(gF, np.eye(K, dtype=np.int64), 0 * x, C)[:, 5, 0]
    fit = {tuple(sg * roots[:, i] % Q) for sg in map(np.array, product((1, -1), repeat=K)) for i in np.flatnonzero((base + sum(sg[n] * unit[n] * roots[n] % Q for n in range(K))) % Q == t)}
    a = gF.slots((x - off) % Q)
    return len(fit), tuple(a) in fit, tuple(-a % Q) in fit


def doomed(seed, shift, owner=0):
    """Under all rules, in a program that is not sealed: an honest owner enters x = 0, the gate xy is kept in round 2, and a panel opens it after the first echo."""
    C, panel = (8, 9, 10), (0, 1, 2, 8, 9, 10)
    s = Batch(M, F, K, seed, (), {"x": lambda v: v ^ shift})
    x, y = s.own("E", owner, np.zeros((1, 12), np.int64), "x")[0], s.source("E", "wire", 1, "y")[0]
    d, c = s.draw("E", "gate", 1, "gate", GATE)
    s.reply("round 1", b"")
    z = s.kept("E", [(1, x, y)], (d[0], c[0]), "z")
    s.echo("first echo", True)
    assert s.alive[:3].all()      # the honest members of the panel have passed the echo
    shown = gE.values(mm(z[list(panel)].reshape(1, -1), gE.through(0, panel), 2).reshape(M, -1))
    base, rows = gE.values(gE.R.mul(shift, through(gE, np.zeros(8 * K, np.int64), y, C)[0])), gE.values(gE.R.mul(shift, lanes_off(C)))
    return shown, gE.values(y), fitting(rows, [], shown ^ base)[0], bool((gE.values(y) @ rows & 1 == shown ^ base).all()), int((~s.alive[:8]).sum())


def padded(seed, drop, n=3):
    """Places by values, numbered in each ring: a b_i over bits, where a cheater owns b_i, and a copy of a drawn wire over the ring. Tells whether a is read from the messages."""
    C, s, va, vb = (1, 9, 10), Batch(M, F, K, seed, drop), gE.R.rnd((1, 12), seed, "a"), gE.R.rnd((n, 12), seed, "b")
    a, b, y = s.own("E", 0, va, "a")[0], s.own("E", 1, vb, "b"), s.source("R", "wire", n, "y")
    (dE, cE), (dR, cR) = ((x[:, 0] for x in s.draw(r, "wire", n, "mask")) for r in "ER")
    s.reply("round 1", b"")
    term = lambda r, x: np.einsum("sji,vsi->jv", RINGS[r].mul(s.G(r).L, x[None] % RINGS[r].mod), s.pick(r)) % RINGS[r].mod
    ours = lambda r, i: np.array([sum((1 if j < l else -1) * RINGS[r].rnd((12,), s.key(j, l), "pad", "" if drop else r, i, s.g[j]) for l in C if l != j) for j in range(M)])      # pads under keys of C
    rows, target, H_ = [], [], [j for j in range(M) if j not in C]
    for i in range(n):
        mE, mR = (term("E", gE.R.mul(a, b[i]) - dE[i]) + s.pads("E", (12,), i)) % 2, (term("R", y[i] - dR[i]) + s.pads("R", (12,), i)) % gR.R.mod      # the messages
        eE, eR = (mE + term("E", cE[i])).sum(0) % 2, (mR + term("R", cR[i])).sum(0) % gR.R.mod
        pad = mR - term("R", through(gR, eR @ gR.inn, y[i] - dR[i] + cR[i], C)[0] - cR[i]) - ours("R", i)      # the copy less its mask is a known wire, so its pads show
        known = gE.R.mul(through(gE, np.zeros(8 * K, np.int64), a, C)[0], b[i]) ^ through(gE, eE @ gE.inn, dE[i] ^ cE[i], C)[0] ^ cE[i]
        target += list((mE[H_, 7] + ours("E", i)[H_, 7] + pad[H_, 0] + term("E", known)[H_, 7]) % 2)      # bit 7 of a stream is the parity of its first value over the ring
        rows.append([term("E", gE.R.mul(w, b[i]) ^ vb[i, v] * w)[H_, 7] for v, w in enumerate(lanes_off(C))])
    m, got = fitting(np.concatenate(rows, 1), [], target)
    return m == 1 and bool((got == va[0]).all())


class NoRow(Batch):
    """A batch whose ring of residues holds wires and no row. There it draws b_y alone, and its list joins the test of form."""

    def listed(s, r, x, deg, name):
        if (name, r) == ("form", "E"):
            g, xs, y = s.G("F"), np.concatenate([x for x, _ in s.tested["F"]]), s.by.copy()
            for J in s.classes():
                a = s.log["form weights", "F", J[0]] = g.R.rnd((len(xs), g.R.e, 1), "coin", "form", "F", s.g[J[0]])
                y[:, J] = (y[:, J] + g.R.sl(xs[:, J], a[:, None]).sum(0).transpose(1, 0, 2)) % Q
            s.more = y, super().listed("F", y, g.d, name)
        return super().listed(r, x, deg, name)

    def macs(s, name, sent, seen):
        if name != "macs of form":
            return super().macs(name, sent, seen)
        super().macs(name, lambda j, v: H(sent(j, v), s.more[0][:, j]), lambda j, v: H(seen(j, v), s.more[1][:, j]))


def one_gate(s):
    """A sealed program with one gate on drawn bits, up to its check."""
    g = s.G("E")
    (a, b), (d, c) = s.source("E", "wire", 2, "r"), s.draw("E", "gate", 1, "gate", [(mm(g.out, g.inn, 2), False)])
    s.supplies("E", dict(E=[2, 2]))
    s.reply("round 1", b"")
    s.kept("E", [(1, a, b)], (d[0], c[0]), "c")
    s.echo("first echo", True)
    return s


def ends(s):
    try:
        s.check()
    except Stop as why:
        return 0, str(why)
    return int(s.alive.sum()), "pass"


def no_row(seed, drop, move):
    """Three drawn wires of residues beside one gate on bits. Gives the end, and the values that three cheaters read from lists under two coins."""
    s = NoRow(M, F, K, seed, drop, move)
    x, s.by = s.source("F", "whole", 3, "x"), s.source("F", "whole", 3, "b_y", False)
    end = ends(one_gate(s))
    if ("form weights", "F", 7) not in s.log:
        return end, None
    y, w = s.log["form", "F"], (s.log["form weights", "F", 0] - s.log["form weights", "F", 7]) % Q
    other = (y[:, :F] - gF.R.sl(x[:, :F], w[:, None]).sum(0).transpose(1, 0, 2)) % Q      # the cheaters' points under the second coin
    slots = lambda pts, who: gF.slots(mm(pts.reshape(3, -1), gF.through(0, who), Q).reshape(3, M, 1))
    gap = (slots(y[:, :6], tuple(range(6))) - slots(np.concatenate([other, y[:, 7:10]], 1), (0, 1, 2, 7, 8, 9))) % Q
    return end, int((mm(gF.R.inverse(w[:, :, 0].T), gap, Q) == gF.slots(x)).sum())


def still_masked(n):
    """Among 7, with no second echo: moves of x0 that vanish at two cheaters, with moves of the masks so that the sums of the levels and Open stay. Gives the rank of their effect on the form that two coins give, and the rank of y0 in Open."""
    g, base = geo("E", 7, 2, 2), one_gate(Batch(7, 2, 2, 5, ("last echo",)))

    def again(moved, level=lambda x, r, lv: x):
        """The check with these moves of the slots of x0, y0 and the masks of two levels, and a split at the last level. Gives the sums of the levels, Open and the form."""
        s, sums = copy.deepcopy(base), []
        x = s.log["whole E"]
        x ^= g.poly(moved.reshape(162, -1), np.zeros((162, 16), np.int64))
        s.kit["E"].update(x0=x[:72].reshape(9, 8, 7, 8).transpose(2, 3, 0, 1), masks=x[144:].reshape(2, 1, 9, 7, 8).transpose(0, 1, 3, 2, 4))
        s.move = {"level": lambda x, r, lv: sums.append(x) or level(x, r, lv), "open": lambda x, *_: sums.append(x) or x,
                  "split level": lambda x, lv: [x[0] if j < 5 or lv == 0 else dict(E=flip(0)(x[0]["E"])) for j in range(7)]}
        ends(s)
        y, w = s.log["form", "E"], s.log["form weights", "E", 0] ^ s.log["form weights", "E", 5]
        other = y[:, :2] ^ g.R.sl(s.log["tested", "E"][:, :2], w[:, None]).sum(0).transpose(1, 0, 2) & 1
        slots = lambda pts, who: g.slots(mm(pts.reshape(9, -1), g.through(0, who), 2).reshape(9, 7, 8))
        return sums, slots(y[:, :4], (0, 1, 2, 3)) ^ slots(np.concatenate([other, y[:, 5:]], 1), (0, 1, 5, 6)), s.log["state", "E"]

    (sums, form, st), rows, opens = again(np.zeros((162, 2, 8), np.int64)), [], []
    unit = g.poly(np.eye(16, dtype=np.int64), np.zeros((16, 16), np.int64))
    for i in range(72):      # each coordinate of y0, under the factor that the coins give it at each party
        y0 = np.zeros((16, 72, 7, 8), np.int64)
        y0[:, i] = unit
        Y = g.R.lm(st["c"][None, :, st["n"] - 1, None], y0.reshape(16, 9, 8, 7, 8).transpose(0, 3, 4, 1, 2))
        opens += list(g.slots(Y.transpose(0, 3, 4, 1, 2)).reshape(16, -1))
    for i in range(n):
        moved = np.r_[g.R.rnd((72, 2, 8), "move", i), np.zeros((90, 2, 8), np.int64)]
        off = again(moved, lambda x, r, lv: sums[lv])[0]      # how far the sums move, under the same coins
        moved[144:] = np.concatenate([(off[lv] ^ sums[lv]).transpose(1, 0, 2) for lv in (0, 1)])
        now, other, _ = again(moved)
        assert all((a == b).all() for a, b in zip(now, sums))
        rows.append((form ^ other).ravel())
    return span(rows, rows[0])[1], span(opens, opens[0])[1]


class Shadow(Batch):
    """The reader's own run of a batch over residues. Each wire meets the points of the first f parties in the real run and has chosen slots."""

    def hand(s, r, draft, corr, add, name, single=False, tested=True):
        x = super().hand(r, draft, corr, add, name, single, tested)
        x[:] = s.seen["b"] if name == "b" else s.G(r).poly(s.slots[name] % Q, s.seen[name].reshape(len(x), -1), single)
        return x


def coins(seed, cls, drop):
    """Among 13 with four cheaters, of whom one owns b: one gate ab on residues, and a reply to the level that differs by class. Gives the slots of the drawn a that the view fixes, and how many are true."""
    m, f, k = 13, 4, 3
    g, vb = geo("F", m, f, k), RINGS["F"].rnd((1, k), seed, "b")

    def play(s, fixed=None, notes=None):
        view = []
        s.move = {"level": lambda x, *_: view.append(x) or (x if fixed is None else fixed), "split level": lambda x, lv: [dict(F=(x[0]["F"] + c) % Q) for c in cls],
                  "open": lambda x, *_: view.append(x) or x, "notes": lambda x: view.append(x) or notes or x}
        a, b, (d, c) = s.source("F", "whole", 1, "a")[0], s.own("F", 0, vb, "b")[0], s.draw("F", "gate", 1, "gate", [(mm(g.out, g.inn, Q), False)])
        s.supplies("F", dict(F=[4]))
        s.reply("round 1", b"")
        s.kept("F", [(1, a, b)], (d[0], c[0]), "c")
        s.words = []      # the one owner is a cheater
        s.echo("first echo", True)
        ends(s)
        return view + [s.log["form", "F"][:, f:]] if ("form", "F") in s.log else None      # notes, sums of the level, Open, and honest points of the list

    real = Batch(m, f, k, seed, drop)
    rid, view = list(real.g), play(real)
    if view is None:
        return None
    seen = {n: real.log[n][:, :f] for n in ("a", "c", "whole F", "blind F", "beta F", "mu F")} | {"b": real.log["b"]}

    def shadow(u):
        """u: 9 slots of y0, 9 of x0, 18 of masks, 9 of b_y, 3 values of beta, 3 of mu and 3 slots of a."""
        s = Shadow(m, f, k, "the reader's seed", ("last echo", "own note", "reach"))
        s.g, s.seen = list(rid), seen
        s.slots = {"a": u[None, 51:], "c": u[None, 51:] * vb, "whole F": np.r_[u[9:18], u[:9], u[18:36]].reshape(12, k), "blind F": u[36:45].reshape(3, k), "beta F": np.repeat(u[45:48, None], k, 1), "mu F": u[48:51, None]}
        return [x.ravel() for x in play(s, view[1], view[0])[1:]]

    def solve(u, unknown, parts):
        flat = lambda v: np.concatenate([v[i].ravel() for i in parts])
        base = flat(shadow(u))
        A = np.array([(flat(shadow(u + np.eye(54, dtype=np.int64)[i])) - base) % Q for i in unknown])
        S, piv = echelon(np.c_[A.T, (flat(view[1:]) - base) % Q], Q, range(len(A)))
        return {unknown[c]: S[r, -1] for r, c in enumerate(piv)}
    u = np.zeros(54, np.int64)
    u[:9] = list(solve(u, range(9), [1]).values())      # Open gives y0, since b is known
    got = solve(u, range(9, 54), [0, 2])
    fixed = [i for i in range(3) if 51 + i in got]
    return len(fixed), sum(int(got[51 + i] == g.slots(real.log["a"][0])[i]) for i in fixed)


def apart():
    """Moves on single places."""
    x = [[bare_gate(seed, drop) for seed in range(6)] for drop in (("cover",), ())]
    check("values of a hidden factor that fit the messages of one gate, of 4,096: %s with the mask in place of the cover, the true one in %d of 6 runs; %s under the cover"
          % (sorted({n for n, _ in x[0]}), sum(t for _, t in x[0]), sorted({n for n, _ in x[1]})), all(v == (1, True) for v in x[0]) and all(n == 4096 for n, _ in x[1]))
    x = [[square(seed, moved) for seed in range(4)] for moved in (1, 0)]
    check("an open square modulo q in three slots: after one false point %s vectors fit the reply, a among them in %d of 4 runs and -a in %d; on true points %s fit, with a and -a"
          % ([v[0] for v in x[0]], sum(v[1] for v in x[0]), sum(v[2] for v in x[0]), [v[0] for v in x[1]]), all(v[1:] == (True, False) for v in x[0]) and all(v == (8, True, True) for v in x[1]))
    ones, point = poly(gE, gE.inn.sum(0)), (np.arange(M) == 3)[:, None] * gE.R.one
    x = [[doomed(seed, shift) for seed in range(6)] for shift in (ones, point, 0 * point)]
    hit, far = [sum(int((a == b).sum()) for a, b, *_ in v) for v in x], [sorted({t[4] for t in v}) for v in x]
    check("under all rules a bare place on xy with x = 0 shows y in %d of 72 values after false points on x that fit and lie in the domain, at %s honest parties, which then stop at the first echo"
          " (the owner and the other honest senders get no slice)" % (hit[0], far[0]), hit[0] == 72 and far[0] == [5])
    shown = []
    for owner in range(3, 8):
        B = hidden(gE, gE.code("wire"), (0, 1, 2, owner))
        best = max(((np.array(c) @ B & 1).reshape(M, 8) for c in product((0, 1), repeat=len(B))), key=lambda w: gE.values(w).sum())
        got, y, *_ = doomed(0, best, owner)
        shown.append(int(gE.values(best).sum()) * bool((got == y * gE.values(best)).all()))
    check("the same with another owner, the parties 3 to 7 in turn: y shows in %s of 12 values" % shown, min(shown) > 0)
    check("values of y that fit this place, of 4,096: %s after one false point, which fits no polynomial, with the true one in %d of 6 runs, and %s on true points, where it shows %d ones"
          % (sorted({t[2] for t in x[1]}), sum(t[3] for t in x[1]), sorted({t[2] for t in x[2]}), sum(int(t[0].sum()) for t in x[2])),
          all(t[2] < 4096 and t[3] for t in x[1]) and far[1:] == [[1], [0]] and all(t[2] == 4096 and not t[0].any() for t in x[2]))
    exp, x = [], 1
    for _ in range(65535):
        exp.append(x)
        x = (x << 1) ^ (0x1100b if x >> 15 else 0)
    exp, log = np.array(exp), np.zeros(65536, np.int64)
    assert len(set(exp)) == 65535
    log[exp] = np.arange(65535)
    mul = lambda a, b: np.where((a != 0) & (b != 0), exp[(log[a] + log[b]) % 65535], 0)
    rng, other, every, late, early = np.random.default_rng(1), np.random.default_rng(2), np.arange(1, 65536), 0, []
    for _ in range(40):      # one layer of a tree over GF(2^16): the claims are ab = c and a + s(a + b) = the value at the coin s
        A, B, s, off = (np.int64(v) for v in rng.integers(2, 65536, 4))
        c, at = mul(A, B) ^ off, A ^ mul(s, A ^ B)
        late += bool((mul(every, mul(exp[-log[s] % 65535], at ^ mul(every, 1 ^ s))) == c).any())
        a = np.int64(other.integers(1, 65536))
        b = mul(c, exp[-log[a] % 65535])      # values that fit the false root, named before the coin
        early.append(int(((a ^ mul(every, a ^ b)) == (A ^ mul(every, A ^ B))).sum()))
    check("one layer of a tree over GF(2^16), on values: a false root meets both claims in %d of 40 lists if the values follow the coin, and under at most %d of 65,535 coins if they stand before it" % (late, max(early)), late > 10 and max(early) == 1)
    L, rnd = gF.L[:, :, 0].astype(object), lambda n, *l: gF.R.rnd((1, n), *l)
    mu, key = (gF.poly(rnd(K, n), rnd(F, n, "at"))[0][:, 0].astype(object) for n in ("mu", "key"))
    slot = lambda w, i: int((L[i] * w).sum() % Q)
    ratio = lambda a, b: np.array([int(L[a, j]) * pow(int(L[b, j]), -1, Q) % Q for j in range(M)], object)
    shown = lambda y: int((L[0] * (mu + 4242) * y + L[0] * key - L[1] * mu).sum() - 4242) % Q
    check("one mask over two rounds, on formulas: false points at all parties cancel it and a lasting value shows, and true points do not", shown(ratio(1, 0)) == slot(key, 0) and shown(mu * 0 + 1) != slot(key, 0))
    tag = (1234567 * 7654321 - slot(mu, 0)) % Q
    read = lambda y: (tag + int((L[1] * mu * y).sum())) * pow(7654321, -1, Q) % Q
    check("one wire for a loose and a kept place, on formulas: a later bare product on false points at all parties gives the key, and on true points not", read(ratio(0, 1)) == 1234567 and read(mu * 0 + 1) != 1234567)
    same_bits = []
    for drop in ((), ("ring of a pad",)):
        s, hit = Batch(7, 2, 2, 1, drop), 0
        for name, shape in ((("level", 0), (4, 9, 8)), ("blind", (9, 8))):
            pe, pr = (s.pads(r, shape, name).reshape(7, -1) for r in "ER")
            hit += int(sum((pe[:, i] == pr[:, i // 64] & 1).sum() for i in range(7, pe.shape[1], 64)))
        same_bits.append(hit)
    check("pads of a level and of Blind in two rings: %d of 49 bits over bits meet parities over the ring, and %d if the label names no ring" % tuple(same_bits), same_bits[0] < 40 and same_bits[1] == 49)
    x = [sum(padded(seed, drop) for seed in range(6)) for drop in (("ring of a pad",), ())]
    check("three places by values in each of two rings, numbered in each ring: a hidden factor of 12 bits is read in %d of 6 runs if the label of a pad names no ring, and in %d if it does" % tuple(x), x == [6, 0])
    equal = lambda v: gF.poly(np.full((1, K), v), rnd(F, "key", v))[0][:, 0].astype(object)
    fits = lambda k0, k1, d: (slot(equal(k0) * mu, 0) + slot(equal(k1) * mu, 1) - k0 * (slot(mu, 0) + d) - k1 * (slot(mu, 1) - d)) % Q == 0
    check("a tag over two slots, on formulas: under one key it also fits values that are moved by 5 and -5, and under two keys only the true ones", fits(1234567, 1234567, 5) and fits(1234567, 7654321, 0) and not fits(1234567, 7654321, 5))


if __name__ == "__main__":
    print("1. Honest runs: parties that pass, and outputs")
    for m, f, k in ((7, 2, 2), (11, 3, 3), (13, 4, 3)):
        out = [run(m, f, k, seed)[1:] for seed in range(3)]
        check("%d parties, f = %d, %d slots: %s" % (m, f, k, out), all(x == (m, "true") for x in out))
    print("2. Lies under all rules: where the batch stops")
    level = lambda x, r, lv: flip(3)(x) if (r, lv) == ("E", 0) else x
    split = lambda x, lv: [x[0] if j < 7 or lv == 0 else dict(x[0], E=flip(0)(x[0]["E"])) for j in range(M)]
    chosen = {"notes": lambda x: [bytes(32 * M)] * M}
    lies = {"a false sum": {"sum d": flip(2)}, "a false point at one party": {"d": flip(8 * 5)}, "a false list for a mask": {"list": lambda x, p, l: flip(0)(x) if (p, l) == (10, "gate") else x},
            "a false list for a cover": {"list": lambda x, p, l: flip(175)(x) if (p, l) == (10, "gate") else x},
            "a false sum by values": {"sum u": lambda x: x + 1}, "a false product of residues": {"sum y": lambda x: x + 1}, "the other root": {"root l0": lambda x: (-1 - x) % (1 << 17)},
            "a false level": {"level": level}, "a split level": {"split level": split}, "a false Open": {"open": lambda x, r, _: flip(5)(x) if r == "E" else x},
            "a false last sum": {"blind": lambda x, r, _: flip(0)(x) if r == "E" else x}, "a false point of beta": {"beta R": add(gR, word(gR))},
            "notes of the coordinator's choice": chosen, "no notes": {"notes": lambda x: [b""] * M}, "one note too many": {"notes": lambda x: [v + bytes(32) for v in x]}}
    for name, move in lies.items():
        x = run(M, F, K, 1, (), move)[1:]
        check("%s: %s" % (name, x), x[0] == 0)
    x = [run(M, F, K, 1, drop, {"d": flip(0)})[1:] for drop in ((), ("reach",))]
    check("a move on a party that gets no slice: %s, since nothing reaches it; control, if it did: %s" % tuple(x), x[0] == (M, "true") and x[1][0] == 0)
    print("3. Rules dropped")
    pair("the row of a kept place", ("row of c",), {"sum c": flip(1)})
    x = [run(M, F, K, 1, drop, {"y": add(gF, word(gF))})[1:] for drop in ((), ("form",))]
    check("the test of form, on a word that is zero on the slots: %s under all rules, and %s without, so the last sum refuses it too" % tuple(x), x == [(0, "macs of form"), (0, "error")])
    pair("the raised entry of a single wire", ("raised",), {"u": add(gR, high)})
    pair("the domain of a kept wire", ("domain of d",), {"d": add(gE, poly(gE, junk))})
    pair("the words", ("words",), {"a": add(gE, poly(gE, gE.inn[0]))})
    pair("the row of iota", ("row of iota",), {"iota l0": lambda x: x + 2})
    pair("the row of the root", ("row of the root",), {"root l1": lambda x: x + 2})
    names, back = ["c", "d", "h", "t", "singles", "l0", "l1"], np.roll(np.arange(12), 5)
    for name, rule, move in (("the notes", "notes", {}), ("the own note in the reply, on notes of the coordinator's choice", "own note", chosen)):
        first = run(M, F, K, 1, (rule,), move)[0]
        a, a2 = first.log["row weights", "E"]
        rows = [gE.R.lm(a[first.log["index", "row of " + n]], a2[v]).ravel() for n in names for v in range(12)]
        kernel = next(c << 0 | 1 << i for i in range(83, 0, -1) for c in [span(rows[:i], rows[i])[0]] if c is not None)
        at = lambda i, n: [back[v] if n == "t" else v for v in range(12) if kernel >> 12 * i + v & 1]
        pair("%s (%d false sums in the kernel of the weights)" % (name, bin(kernel).count("1")), (rule,), move | {"sum " + n: flip(*at(i, n)) for i, n in enumerate(names)})
    known = run(M, F, K, 1, ("beta",), {"sum d": flip(2)})[0].log["error"]["E"]
    pair("the blind (the known error is taken off the last sum)", ("beta",), {"sum d": flip(2), "blind": lambda x, r, _: x ^ known if r == "E" else x})
    pair("the last sum in the last MACs", ("e in the last MAC",), {"sum d": flip(2), "late e": lambda e, value: {r: -value[r] % RINGS[r].mod for r in e}})
    err = run(M, F, K, 1, (), {"sum d": flip(2)})[0].log["error"]["E"]
    bend = lambda x, r: x ^ gE.poly(err, np.zeros((9, 8 * F), np.int64), True, (8, 9, 10)) if r == "E" else x
    pair("MACs and own point on the last list", ("macs of the last list", "own point"), {"sum d": flip(2), "last": bend})
    for m, f, k in ((7, 2, 2), (11, 3, 3), (13, 4, 3)):
        g = geo("E", m, f, k)
        words = (x.reshape(1, m, 8) for j in range(f, m) for x in hidden(g, g.code("wire"), (*range(f), j)))
        shift = next(x for x in words if g.values(x).any() and x[0].any(1).sum() == m - f - 1)      # fits, lies in the domain, and is zero at the owner, the others with no slice and one more party
        kept, (s, _, why), calm = run(m, f, k, 1, (), {"a": lambda x: x ^ shift})[1:], run(m, f, k, 1, ("wait",), {"a": lambda x: x ^ shift}), run(m, f, k, 1, ("wait",))[0]
        P = tuple(np.flatnonzero(s.alive & s.log["given"])) if why in ("true", "false") else ()
        false = lambda s: sum(bool((g.values(mm(x[list(P)].reshape(1, -1), g.through(0, P), g.R.mod).reshape(m, -1))[:4] != v).any()) for g, x, v in s.log["single outputs"])      # read from those that pass
        check("the wait for the first echo among %d: %s under all rules; without it %d honest parties hold all replies and pass, and their points give false values on %d of %d single outputs, with no move on %d"
              % (m, kept, len(P), false(s), k + 1, false(calm)), kept[0] == 0 and len(P) == f + 1 and false(s) > 0 and false(calm) == 0)
    out = [[claim(seed, drop) for seed in range(n)] for drop, n in ((("wait",), 16), ((), 4))]
    check("the same on an own claim of a party that gets no slice, moved in one lane: the last sum shows a hidden bit in %d of 16 runs, %d of them ones, and under all rules it does not open" % (sum(a == b for a, b in out[0]), sum(b for _, b in out[0])),
          all(a == b for a, b in out[0]) and 0 < sum(b for _, b in out[0]) < 16 and all(a is None for a, _ in out[1]))

    print("4. What shows")
    for drop in ((), ("y0",)):
        s = run(M, F, K, 2, drop)[0]
        st, y = s.log["state", "E"], s.log["open"]["E"]
        n = st["n"] - 2
        basis = [np.einsum("r,el->rel", np.eye(8, dtype=np.int64)[t], st["c"][0, i]).ravel() for i in range(n) for t in range(8)]
        got = [span(basis, y[slot].ravel())[0] for slot in range(K)]
        hit = None if None in got else int(sum((np.array([x >> 16 + t & 1 for t in range(8)]) @ gE.R.OUT & 1 == s.log["values"]["r2"][4 * i:4 * i + 4]).sum() for i, x in enumerate(got)))
        check("Open %s y0: bits of a hidden factor read from it: %s of 12" % ("without" if drop else "under", hit), hit == (12 if drop else None))
    s = run(M, F, K, 2, ("last echo",), {"split level": split})[0]
    xs, y, wa, wb = s.log["tested", "E"], s.log["form", "E"], s.log["form weights", "E", 0], s.log["form weights", "E", 7]
    other = y[:, :F] ^ gE.R.sl(xs[:, :F], (wa ^ wb)[:, None]).sum(0).transpose(1, 0, 2) & 1      # three cheaters list for both coins
    slots = lambda pts, who: gE.slots(mm(pts.reshape(9, -1), gE.through(0, who), 2).reshape(9, M, 8))
    gap = slots(y[:, :6], tuple(range(6))) ^ slots(np.concatenate([other, y[:, 7:10]], 1), (0, 1, 2, 7, 8, 9))
    true = gE.R.sl(gE.slots(xs).reshape(-1, K, 8), (wa ^ wb)[:, None]).sum(0).transpose(1, 0, 2).reshape(9, -1) & 1
    check("with no second echo two coins give a form in all tested wires with no b_y, and under all rules no list leaves", gap.any() and (gap == true).all() and ("form", "E") not in run(M, F, K, 2, (), {"split level": split})[0].log)
    n = still_masked(150)
    check("over bits with a row, among 7, two coins show nothing: x0 moves this form in %d of 144 dimensions while the sums of the levels stay, and y0 moves Open in %d of 1,152" % n, n == (144, 1152))
    x = [[coins(seed, cls, drop) for seed in range(2)] for cls, drop in (([0] * 7 + [1] * 3 + [2] * 3, ("last echo",)), ([0] * 10 + [1] * 3, ("last echo",)), ([0] * 7 + [1] * 3 + [2] * 3, ()))]
    check("over residues with a row, among 13, three coins fix %d of 6 slots of a hidden factor, %d of them true; two coins fix %d; under all rules no list leaves"
          % (sum(a for a, _ in x[0]), sum(b for _, b in x[0]), sum(a for a, _ in x[1])), x == [[(3, 3)] * 2, [(0, 0)] * 2, [None] * 2])
    x = [[no_row(seed, drop, move) for seed in range(3)] for drop, move in ((("last echo",), {"split level": split}), ((), {"split level": split}), ((), {}))]
    check("over residues with no row and three wires, as many as the degree of the check ring, two coins give %d of 27 drawn values; under all rules %s and no list leaves; with no move %s" % (sum(n or 0 for _, n in x[0]), x[1][0][0], x[2][0][0]),
          all(n == 9 for _, n in x[0]) and set(x[1]) == {((0, "last echo"), None)} and set(x[2]) == {((M, "pass"), None)})
    for drop in ((), ("mix",)):
        s = run(M, F, K, 3, drop)[0]
        z = s.log["dealt", "gate", 0][0].reshape(2, M, 8)[1]
        d = Batch(M, F, K, 3, drop).draw("E", "gate", 2, "gate", [(mm(gE.out, gE.inn, 2), False)])[1][0, 1]
        hit = int((gE.values(s.log["message", "c"] ^ d ^ z) == s.log["values"]["c"]).sum())
        check("one cheating dealer reads %d of 12 values of a gate %s" % (hit, "if a row of the mix reads it alone" if drop else "under the mix"), (hit == 12) == bool(drop))
    R, vs = gE.R, np.array([[v >> i & 1 for i in range(4)] for v in range(16)])
    sq = R.mul(vs @ R.IN & 1, vs @ R.IN & 1) ^ (vs @ R.IN & 1)
    check("parities that fit a square modulo 2: %d of 16 on its values, %d on the whole slot" % (((sq @ R.OUT & 1) == 0).all(1).sum(), (sq == sq[5]).all(1).sum()), (sq == sq[5]).all(1).sum() < 16)
    g7 = geo("R", 7, 2, 2)
    base, off, us = g7.through(2, (0, 1))[:16], g7.R.rnd((7, 8), "off"), np.array(np.meshgrid(*[range(4)] * 8)).reshape(8, -1).T
    def shown(p):
        x = (mm((p + 2 * us) @ g7.inn % g7.R.mod, base, g7.R.mod).reshape(-1, 7, 8) + off) % g7.R.mod
        return {v.tobytes() for v in g7.values((g7.R.mul(x, x) + x) % g7.R.mod) % 8}
    ps = [g7.R.rnd((8,), i, "parity") & 1 for i in range(3)]
    sets = [shown(p) for p in ps]
    check("a square modulo 8 on points that fit no polynomial takes all 65,536 values of one class modulo 2, once each, and the same class for three vectors of parities",
          all(len(x) == 65536 and x == sets[0] for x in sets) and len({(np.frombuffer(v, np.int64) & 1).tobytes() for v in sets[0]}) == 1 and len({p.tobytes() for p in ps}) == 3 and not g7.fits(off[None], g7.d))
    apart()

    if "--small" in sys.argv:
        sys.exit(1 if bad else 0)
    print("5. One hundred parties, 33 corrupt, 17 slots, with no unpacking")
    x = run(100, 33, 17, 0, unpack=False)[1:], run(100, 33, 17, 0, (), {"d": flip(8 * 70)}, "E", False)[1:]
    check("an honest run, and one false point: %s" % (x,), x[0] == (100, "true") and x[1][0] == 0)
    sys.exit(1 if bad else 0)
