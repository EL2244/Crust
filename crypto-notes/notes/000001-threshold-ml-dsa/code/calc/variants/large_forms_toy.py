"""The five forms of the engine for large groups (proofs/seed-engine-large-forms.md), on small programs of the kinds in proofs/exact-on-large.md.

Run:  python3 large_forms_toy.py        (about five minutes)
Batch one makes lines of nonces with an open top and a gate from squares. Batch two reads them as carried wires under public selectors, rounds two coefficients,
makes digits modulo 1021 and moves bits between lanes. Short programs serve single moves.
Real, on points: dealings from pair keys, slices, places, both echoes, the link with its tree, levels, the test of form, Open, Blind and the last list.
Ideal: arrays hold the points of all parties in place of messages, so there are no rounds, no Join, no split views and no note under form (b). A move changes an
array at a named step. A rule on time is dropped by letting the move run at a later step, and a rule on programs by running another program, so no holder refuses.
The notes of the check are a hash of the seed of the run. Coins and open places by values are sums with no pads. Returned wires are zero at the first f parties.
Smaller: check fields of 72, 69 and 30 bits, two sums modulo q and three modulo p in the link, with quotients of 30 and 20 bits, gates and digits of four bits,
and the code (1, ..., 1) on f + 1 dealers.
A result is the number of honest parties that pass with the verdict of a judge on values, or 0 with the first test that an honest party fails.
"""
import sys
from types import SimpleNamespace as Box

from _fips204 import G1, high_bits
from _large_forms import *

bad, ones = [], lambda s: [1] * s.k


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Toy(Forms):
    """Cheaters never stop. They send the MAC that each receiver expects, and list the points that fit those of honest parties."""
    refused = None

    def macs(s, name, sent, seen):
        n = s.f * s.cheat; s.alive[:n] = True
        try: super().macs(name, lambda j, v: seen(j, v) if j < n else sent(j, v), seen)
        except Stop: pass
        if not s.alive[n:].all(): s.refused = s.refused or name
        if not s.alive[n:].any(): raise Stop(s.refused)
        s.alive[:n] = True

    def listed(s, r, x, deg, name):
        if s.cheat:
            g, who = s.G(r), tuple(range(s.M - deg - 1, s.M)); x = x.reshape(-1, s.M, x.shape[-1]).copy()
            x[:, :s.f] = mm(x[:, list(who)].reshape(len(x), -1), g.through(0, who), g.R.mod).reshape(x.shape)[:, :s.f]
        return super().listed(r, x, deg, name)

    def row(s, r, name, terms, const=0):      # 'tie row F' or 'tie row P' drops the row of the ties in this ring, and keeps the trees
        if name != "tie" or "tie row " + r not in s.drop: super().row(r, name, terms, const)

    def bend(s, r, slots, fixed):             # a tree moves a mask with no party fixed
        s.log["moved masks"] = s.log.get("moved masks", 0) + (fixed == ())
        return super().bend(r, slots, fixed)

    def notes(s, name):
        s.do("before the notes", s)
        super().notes(name)


def size(n): return blocks(n + 3)
def root(a): return min((r := tonelli_shanks(int(a))), Q - r)
def tonelli_shanks(a):      # q - 1 = 2^13 * 1023, and 10 is no square
    if a == 0: return 0
    m, c, t, r = 13, pow(10, 1023, Q), pow(a, 1023, Q), pow(a, 512, Q)
    while t != 1:
        i = next(i for i in range(1, m) if pow(t, 1 << i, Q) == 1); b = pow(c, 1 << m - i - 1, Q); m, c, t, r = i, b * b % Q, t * b * b % Q, r * b % Q
    return r
assert pow(10, (Q - 1) // 2, Q) == Q - 1


def gate(s, a, b=4):
    """Squares open to the coordinator only. It names gates to drop, and returns roots and inverses as slices."""
    sq = np.array([s.opens("F", [(x, x)], [], "square", public=False) for x in a]); s.log["squares"] = sq
    live = s.do("names", (sq != 0).all(0) * 1); s.reply("names", live)
    rt = np.array([[root(v) for v in row] for row in sq]); inv = np.array([[pow(int(v), -1, Q) if v else 0 for v in row] for row in rt])
    r, rb = s.returned("F", rt, "roots"), s.returned("F", inv, "inverses")
    for i in range(b):
        s.row("F", "row of the root", [(r[i], r[i], s.pick("F", None, live)), (a[i], a[i], s.pick("F", None, -live))])
        s.row("F", "row of the inverse", [(r[i], rb[i], s.pick("F", None, live))], -live % Q)
    half = (Q + 1) // 2
    return s.keep("F", [(a[i] * (half << i) % Q, rb[i]) for i in range(b)], [], "gate", (2 ** b - 1) * half % Q), live


def first(M, f, k, seed, drop=(), move=None, lines=4, **o):
    """Parts K and F of one coefficient each, from two lines each, and a gate."""
    s = Toy(M, f, k, seed, drop, move, **o); dealers = (M - 1,) + tuple(range(f)); c = Wired(s, "nonce")
    xi, own = columns(s, "F", dealers, lines, "xi"); num = {p: [s.chosen(p, bits(v, 23), ("V", p, i)) for i, v in enumerate(own[p])] for p in dealers}
    a = s.source("F", "whole", 4, "a")
    s.link_deal({p: lines * 23 * 4 * k for p in dealers}); s.supplies("EFP", dict(E=size(lines * (23 * f + 33) + 12 * (f + 1)), F=size(16), P=[2, 2]))
    s.reply("round 1", b""); s.echo("first echo", True)
    m, live = gate(s, a); out = []
    for i in range(lines):
        U, h, near = EG.nonce(c, c.line([num[p][i] for p in dealers], 2 ** 23 - 1)); h = word([x[0].e for x in h])
        sel = (h > 0) * (1 - (out[-1].sel if i % 2 else 0))      # the first kept line of its part
        y = [(xi[i, b] + s.In("F", 8191 - (h[b::4] << 20) - G1 + 1)) % Q for b in range(4)]
        out.append(Box(sel=sel, h=h, y=y, U=c.pts(U), flag=s.keep("E", [], [(near[0].pts, sel)], "chosen")))
        s.tie("F", [(p, num[p][i], own[p][i]) for p in dealers], [[(xi[i, b], ones(s))] for b in range(4)], 0 * h)
    s.link(); s.check()
    return Box(s=s, lines=out, m=m, live=live, res=[sum(own[p][i] for p in dealers) % Q for i in range(lines)])


def true_first(o):
    s, ok = o.s, True
    for x, res in zip(o.lines, o.res):
        h, U, y = (res + 8191) >> 20, (res + 8191) % 2 ** 20, np.array([s.read("F", w) for w in x.y]).T.ravel()
        got = word([s.read("E", w) for w in x.U]); top = got >> 9
        ok &= (x.h == h).all() and ((got == U) & (y == (U - G1 + 1) % Q) | (h == 0)).all() and (s.read("E", x.flag) == x.sel * ((top == 0) | (top == 2047))).all()
    m = s.read("F", o.m)
    return ok and ((0 <= m) & (m < 16) | (o.live == 0)).all()


def named(o, turn=(1, 2)):
    """Attempt (slot, lane) takes K from lane + 1 and F from lane + 2 of its slot. Gives for each position and part the line and lane, and the nonce on values."""
    s, at, y = o.s, [], []
    for v in range(4 * s.k):
        src = [(next((i for i in (2 * t, 2 * t + 1) if o.lines[i].sel[v - v % 4 + (v + d) % 4]), None), (v + d) % 4) for t, d in enumerate(turn)]
        at.append(None if any(i is None for i, _ in src) else src)
        y.append([0, 0] if at[-1] is None else [int(s.read("F", o.lines[i].y[b])[v // 4]) for i, b in src])
    return at, np.array(y)


def second(o, A, seed, drop=(), move=None, digits=3, **more):
    old, (at, y) = o.s, named(o); M, f, k = old.M, old.f, old.k; V = 4 * k
    s = Toy(M, f, k, seed, drop, move, old.g[-1], **more); x1 = s.move.get("x1", M - 1)
    dealers = (x1,) + tuple(p for p in (M - 1,) + tuple(range(f)) if p != x1); n = len(A)
    xi, own = columns(s, "F", dealers, n, "xi"); own = {p: s.do("numbers of %d" % p, v) for p, v in own.items()}
    num = {p: [s.chosen(p, bits(v, 23), ("V", p, i)) for i, v in enumerate(own[p])] for p in dealers[1:]}
    wait = [s.mask("E", x1, 23, ("late mask", i), "wire", False) for i in range(n)]
    dg, down = columns(s, "P", dealers, digits, "digit") if digits else (None, {}); dnum = {p: [s.chosen(p, bits(v, 10), ("D", p, i)) for i, v in enumerate(down[p])] for p in down}
    plain = s.draw("E", "wire", 4, "mask")
    s.link_deal({p: (23 * n + 10 * digits) * V for p in dealers}); s.supplies("EFP", dict(E=size(n * (23 * f + 40) + digits * (10 * f + 26) + 12 * (f + 1)), F=[2, 2], P=size(8)))
    s.reply("round 1", b""); s.echo("first echo", True)
    back = [v if at[v] is None else v - v % 4 + at[v][0][1] for v in range(V)]
    moved = [s.by_values("E", [(o.lines[i].U[t], None, s.pick("E", back, np.array([at[v] is not None and at[v][0][0] == i for v in range(V)]) * 1)) for i in (0, 1)], (plain[0][t], plain[1][t]), "moved") for t in range(4)]
    out, c = Box(s=s, w1=[], flag=[], moved=moved), Wired(s, "round")
    for r in range(n):
        side = [[(o.lines[i].y[l], [-16 * int(A[r][i // 2]) % Q * (at[4 * sl + b] is not None and at[4 * sl + b][i // 2] == (i, l)) for sl in range(k)]) for i in range(4) for l in range(4)] for b in range(4)]
        side = [[t for t in x if any(t[1])] for x in side]
        D = np.array([s.opens("F", [], side[b] + [(xi[r, b], [-1] * k)], "D %d %d" % (r, b), (Q - 1) // 2, False) for b in range(4)]).T.ravel()
        mine = s.do("number %d" % r, (own[x1][r] + D) % Q); w = s.late(x1, wait[r], bits(mine, 23), "late %d" % r)
        if "tie reads x" in s.drop: side, const = [[(xi[r, b], ones(s))] for b in range(4)], D
        else: const = np.full(V, (Q - 1) // 2)
        s.tie("F", [(x1, w, mine)] + [(p, num[p][r], own[p][r]) for p in dealers[1:]], side, const)
        w1, near, _ = EG.rounding(c, c.line([w] + [num[p][r] for p in dealers[1:]], 2 ** 23 - 1)); out.w1.append(c.pts(w1)); out.flag.append(near[0].pts)
    if digits:
        c, used, pick, stray = Wired(s, "digit"), np.zeros(V, np.int64), [], 0
        for i in range(digits):
            m = c.triple(c.triple(c.line([dnum[p][i] for p in dealers], 1023), 11, 0), 10, 3); top = word([c.show(x)[0].e for x in m[6:]])
            kept = (top > 0) * (1 - used) * np.array([a is not None for a in at]); used += kept; sel = kept if "selector" not in s.drop else 0 * kept + 1
            mid = word([s.opens("E", [], [(x[0].pts, sel)], "middle") for x in m[4:6]]); stray += int(((mid > 0) * (top == 0)).sum())
            pick.append((kept, m[:4], 3 - 16 * (mid + 4 * top)))
            s.tie("P", [(p, dnum[p][i], down[p][i]) for p in dealers], [[(dg[i, b], ones(s))] for b in range(4)], 0 * top)
        out.V = [s.keep("E", [], [(m[t][0].pts, kept) for kept, m, _ in pick], "digit bits") for t in range(4)]
        out.hat = [s.keep("P", [], [(dg[i, b], kept[b::4]) for i, (kept, _, _) in enumerate(pick)], "digit residue", sum(kept * c0 for kept, _, c0 in pick)[b::4] % P) for b in range(4)]
        out.square = [s.keep("P", [(x, x)], [], "power") for x in out.hat]
        out.theta = word([s.opens("E", [], [(out.V[t], None), (moved[t], used)], "theta") for t in range(4)])
        out.used, out.stray, out.dropped = used, stray, sum(int((sum(down[p][i] for p in dealers) % P < 61).sum()) for i in range(digits))
    s.link(); s.check()
    return out


def true_second(o, A, z):
    s, (at, y), ok = z.s, named(o), True
    live = np.array([a is not None for a in at])
    for row, w1, flag in zip(A, z.w1, z.flag):
        w = (y.astype(object) @ np.array(row, object) % Q).astype(np.int64); x = ((Q - 1) // 2 - 16 * w) % Q
        ok &= (word([s.read("E", t) for t in w1]) == np.where(x == Q - 1, 15, high_bits(w))).all() and (s.read("E", flag) == ((x <= 8191) | (x >= Q - 8193))).all()
    place = word([s.read("E", t) for t in z.moved])
    ok &= (place == live * ((y[:, 0] + G1 - 1) % Q % 16)).all()
    if hasattr(z, "V"):
        V, lanes = word([s.read("E", t) for t in z.V]), lambda ws: np.array([s.read("P", t) for t in ws]).T.ravel()
        ok &= (lanes(z.hat) == V).all() and (lanes(z.square) == V * V % P).all() and (z.theta == V ^ place * z.used).all() and (V * (1 - z.used) == 0).all()
    return ok


def ends(make, true):
    """Runs a batch. Gives the honest parties that pass and whether outputs are true, or where it stops."""
    try: z = make()
    except Stop as why: return 0, str(why)
    s = z.s
    return int(s.alive[s.f * s.cheat:].sum()), "true" if true(z) else "false"


def plant(o):
    """A matrix that puts the first live attempt at the lone point in row 0, and the last one near the cut in row 1."""
    at, y = named(o); live = [v for v, a in enumerate(at) if a]
    solve = lambda v, x, b: (((Q - 1) // 2 - x) * pow(16, -1, Q) - b * int(y[v, 1])) * pow(int(y[v, 0]), -1, Q) % Q
    return [[solve(live[0], Q - 1, 4242), 4242], [solve(live[-1], 5000, 777), 777]]


def small(M, f, k, seed, drop, move, rings, deal, body, **o):
    """A short program: deal(s) gives the sources, and body(s, sources) the outputs."""
    s = Toy(M, f, k, seed, drop, move, **o); x = deal(s); s.supplies(rings, dict(E=size(30), F=size(16), P=[2, 2]))
    s.reply("round 1", b""); s.echo("first echo", True); z = Box(s=s, **body(s, x)); s.check()
    return z


def pair(name, rule, make, true, move, M, f, text="outputs are false"):
    kept, lost, calm = (ends(lambda: make(d, m), true) for d, m in (((), move), ((rule,), move), ((rule,), {})))
    check("%s: %s under all rules; without it %s, %s; and with no move %s" % (name, kept, lost, text, calm), kept[0] == 0 and lost[1] == "false" and lost[0] >= M - f and calm == (lost[0], "true"))


def moves(M, f, k):
    gE, gF, V = geo("E", M, f, k), geo("F", M, f, k), 4 * k
    o = first(M, f, k, 1); A = plant(o); two = lambda d, m, **x: second(o, A[:1], 5, d, m, 0, **x); good = lambda z: true_second(o, A[:1], z)
    def follow(s, free, values):      # the late wire moves by these values at the parties that may still take a slice; if no honest party may, the cheaters keep their points
        if max(free) >= f: s.log["late"] ^= s.bend("E", values @ gE.inn % 2, tuple(j for j in range(M) if j not in free))

    # form (b): words
    vals = RINGS["E"].rnd((1, V), "input")
    def late(d, m, owner=M - 1):
        body = lambda s, x: (lambda w: dict(w=w, r=x[1], z=s.keep("E", [(w, x[1])], [], "product")))(s.late(owner, x[0], vals, "late")[0])
        return small(M, f, k, 3, d, m, "E", lambda s: (s.mask("E", owner, 1, "mask", "wire", False), s.source("E", "wire", 1, "r")[0]), body, cheat=True)
    shift = lambda n: lambda x: x ^ Forms(M, f, k, 0).bend("E", np.r_[gE.inn[:1], np.zeros((n - 1, 8 * k), np.int64)], (M - 1,))
    pair("the words on a late input", "words on a late input", late, lambda z: (z.s.read("E", z.w) == vals[0]).all(), {"late": shift(1)}, M, f, "an honest owner's bit has moved")
    x = ends(lambda: two(("words on a late input",), {"late 0": shift(23)}, cheat=True), good)
    check("the same move on a number that a tie reads, with no words: %s, so the link refuses it too" % (x,), x[0] == 0)

    got = {}
    def bare(s, x):
        w = s.late(M - 1, x[0], 0 * vals, "late")[0]; got.update(e=s.opens("E", [(w, x[1])], [], "bare"), r=s.read("E", x[1]))
        return {}
    every = lambda x: x ^ Forms(M, f, k, 0).bend("E", gE.inn.sum(0)[None] % 2, (M - 1,))
    shows = lambda seed, m: (ends(lambda: small(M, f, k, seed, (), m, "E", lambda s: (s.mask("E", M - 1, 1, "mask", "wire", False), s.source("E", "wire", 1, "r")[0]), bare, cheat=True), lambda z: True), got["e"], got["r"])
    (x, e, r), (y, e0, _) = (zip(*[shows(seed, m) for seed in range(1, 5)]) for m in ({"late": every}, {})); e, r, e0 = np.array(e), np.array(r), np.array(e0)
    check("under all rules a bare place on a moved input of zeros shows the other factor in %d of %d values, %d of them ones, before each of four batches stops, %s; with no move it shows %d ones, %s"
          % ((e == r).sum(), r.size, r.sum(), sorted(set(x)), e0.sum(), sorted(set(y))), all(t[0] == 0 for t in x) and (e == r).all() and 0 < r.sum() < r.size and not e0.any() and set(y) == {(M - f, "true")})

    # form (b): later open places
    def after(d, m):
        def body(s, x):
            w = s.late(0, x[0], vals, "late")[0]; panel = {"panel": tuple(range(gE.d + 1)), "all": tuple(range(M))}.get(s.move.get("from") if not d else "panel")
            return dict(w=w, r=x[1], e=s.opens("E", [], [(w, None), (x[1], None)], "open", panel=panel))
        return small(M, f, k, 4, d, m, "E", lambda s: (s.mask("E", 0, 1, "mask", "wire", False), s.source("E", "wire", 1, "r")[0]), body, cheat=True)
    def steer(s, free): follow(s, free, s.log["shown open"][None])
    for how in ("elements", "all"):
        pair("a later open place, by %s" % {"elements": "elements", "all": "values from all"}[how], "panel", after, lambda z: (z.s.read("E", z.w) != z.s.read("E", z.r)).any(), {"after open": steer, "reply open": lambda e: 0 * e, "from": how}, M, f,
             "the cheater's input followed the sum from a panel and equals the drawn value")

    # the link
    def tied(d, m):
        def deal(s):
            xi, own = columns(s, "F", (0, M - 1), 1, "xi"); s.link_deal({0: 23 * V, M - 1: 23 * V})
            return xi, own, s.mask("E", 0, 23, "mask", "wire", False), s.chosen(M - 1, bits(own[M - 1][0], 23), "V")
        def body(s, x):
            xi, own, mask, other = x; s.log["mine"] = mine = s.do("number", own[0][0].copy()); w = s.late(0, mask, bits(mine, 23), "late")
            s.tie("F", [(0, w, mine), (M - 1, other, own[M - 1][0])], [[(xi[0, b], ones(s))] for b in range(4)], 0 * mine); s.link()
            return dict(w=w, own=own[0][0])
        return small(M, f, k, 6, d, m, "EFP", deal, body, cheat=True)
    holds = lambda z: (word([z.s.read("E", t) for t in z.w]) % Q == z.own).all()
    check("an honest tie on a late input: %s" % (ends(lambda: tied((), {}), holds),), ends(lambda: tied((), {}), holds) == (M - f, "true"))
    def kernel(s, free):
        l = s.lam(s.log["coin", 0], 0, "F", 2, Q).astype(object); inv = pow(int(l[0, 0] * l[1, 1] - l[0, 1] * l[1, 0]), -1, Q)
        gap = np.zeros(V, np.int64); gap[:3] = [(l[0, 1] * l[1, 2] - l[1, 1] * l[0, 2]) * inv % Q, (l[1, 0] * l[0, 2] - l[0, 0] * l[1, 2]) * inv % Q, 1]
        new = (s.log["mine"] + gap) % Q; follow(s, free, bits(new, 23) ^ bits(s.log["mine"], 23)); s.log["mine"][:] = new
    pair("both coins from all", "coins from all", tied, holds, {"after coin 0": kernel}, M, f, "three false numbers followed the first coin")
    gap = (np.arange(V) == 1) * 5
    lie = {"number": lambda v: (v + gap) % Q, "note": lambda e, p, r, s: (e - s.lam(s.log["coin", 0], 0, "F", 2, Q) @ gap) % Q if (p, r) == (0, "F") else e}
    x = [ends(lambda: tied((), m), holds) for m in ({"number": lie["number"]}, lie)]
    check("a false number with true notes, and with notes that fit the residues: %s" % x, all(t[0] == 0 for t in x))
    moved = []
    pair("the masks of a tree take their slices in Deal", "tree lists in Deal", tied, lambda z: moved.append(z.s.log.get("moved masks", 0)) or holds(z), lie | {"try the late fix": 1}, M, f, "a value followed its coin and ended the lie")
    check("values of the tree that moved after their coin, in the lie and with no move: %s" % moved, moved == [1, 0])

    # returned wires
    lone = lambda d, m, seed=7: small(M, f, k, seed, d, m, "F", lambda s: s.source("F", "whole", 4, "a"), lambda s, a: dict(zip(("m", "live"), gate(s, a))))
    wide = lambda z: not np.isin(z.s.read("F", z.m), range(5, 11)).all()      # inverses times 2, 1/2, 1/4 and 1/8 leave 15/2 plus one sign and half a sum of three
    hidden = lambda z: (z.s.read("F", z.m) != 15 * ((Q + 1) // 2) % Q).any()      # inverses of zero leave the constant 15/2 modulo q in each slot
    base = lone((), {}); m0 = base.s.read("F", base.m)
    z = lone((), {"values of roots": lambda v: -v, "values of inverses": lambda v: -v})
    check("the other roots pass, and the gate is the complement: %s and %s" % (m0, z.s.read("F", z.m)), z.s.alive.all() and (z.s.read("F", z.m) == 15 - m0).all())
    rest = lambda v: v * (np.arange(k) > 0)
    x = [ends(lambda: lone((), m | {"values of inverses": rest}), lambda z: (z.s.read("F", z.m)[1:] == m0[1:]).all()) for m in ({"names": rest}, {})]
    check("a false inverse in a gate that is named passes, and the other gates keep their values: %s; in a gate that is not named, %s" % tuple(x), x[0] == (M, "true") and x[1][0] == 0)
    scale = lambda e: lambda v: v * np.array([[pow(2, e * i, Q)] for i in (-1, 1, 2, 3)]) % Q
    narrow = {"values of roots": scale(1), "values of inverses": scale(-1)}
    pair("the row of the root", "row of the root", lone, wide, narrow, M, f, "each gate of b = 4 bits lies in [5, 10], a span of b + 1")
    x = [np.concatenate([(z := lone(("row of the root",), m, seed)).s.read("F", z.m) for seed in range(10, 18)]) for m in (narrow, {})]
    check("in eight more batches with no row of the root, %d of %d gates lie in [5, 10] after this move, and %d with no move" % (np.isin(x[0], range(5, 11)).sum(), x[0].size, np.isin(x[1], range(5, 11)).sum()),
          np.isin(x[0], range(5, 11)).all() and np.isin(x[1], range(16)).all() and np.isin(x[1], range(5, 11)).mean() < 0.7)
    pair("the row of the inverse", "row of the inverse", lone, hidden, {"values of inverses": lambda v: 0 * v}, M, f, "each gate is the known number 15/2 modulo q")
    def fitted(s):      # roots whose rows cancel those of inverses of zero, under the weights that s holds
        B, (a, a2), i0, sq = BIG["F"], s.log["row weights", "F"], s.log["index", "row of the root"] - 6, s.log["squares"].ravel()
        w1, w2 = (np.array([B.lm(a[i0 + 2 * i + t], a2[v]) for i in range(4) for v in range(k)]) for t in (0, 1))
        for n in range(999):
            r = RINGS["F"].rnd((4 * k,), "try", n); rest = (w2.sum(0) + (w1 * sq[:, None] % Q).sum(0) - (w1[3:] * (r[3:] * r[3:] % Q)[:, None] % Q).sum(0)) % Q
            x = echelon(np.c_[w1[:3].T, rest], Q, range(3))[0][:, 3]
            if all(pow(int(v), (Q - 1) // 2, Q) == 1 for v in x): return np.r_[[root(v) for v in x], r[3:]].reshape(4, k)
    zero, seen = {"values of inverses": lambda v: 0 * v}, []
    def refit(s, free): s.log["roots"][:] = gF.poly(fitted(s), np.zeros((4, f), np.int64)); seen.append(fitted(s))
    lost = ends(lambda: lone(("slices before the notes",), zero | {"after weights": refit}), hidden)
    kept, idle = (ends(lambda: lone((), zero | {"values of roots": lambda v: seen[0], "fresh": n}), hidden) for n in (1, 0))
    check("roots before the notes: roots fitted to the weights of another run give %s; taken after the notes, %s, each gate is the known number 15/2 modulo q; outside the model, if all notes of that run repeat, %s"
          % (kept, lost, idle), kept[0] == 0 and lost == idle == (M, "false"))

    # notes that the coordinator foresees, outside the model
    def foresee(early, known):
        """The first 'early' honest parties take their last slices and send their notes. Of the others the coordinator foresees the notes of 'known', and guesses the rest."""
        def move(s):
            true, wait = H(s.seed, "notes", 0, size=32 * M), range(f + early, M)
            guess = b"".join(bytes(32) if j in wait[known:] else true[32 * j:32 * j + 32] for j in range(M))
            a = BIG["F"].rnd((len(s.rows["F"]),), "rows", "F", H("chain", s.g[-1], "notes", guess, size=64))[s.log["index", "row of square"] - 3:][:4]
            c = np.r_[-echelon(a.T, Q, range(3))[0][:, 3] % Q, 1]      # four errors that cancel under these weights
            N = gF.through(0, tuple(range(f, f + gF.d + 1)))[-1].copy(); N[f:f + early] = 0      # degree f', and zero at f' honest parties
            for i in range(4): x = s.log["square#%d" % i]; x[0, :, 0] = (x[0, :, 0] + int(c[i]) * N) % Q
        body = lambda s, a: dict(a=a, z=[s.keep("F", [(x, x)], [], "square#%d" % i) for i, x in enumerate(a)])
        return ends(lambda: small(M, f, k, 9, (), {"before the notes": move} if early else {}, "F", lambda s: s.source("F", "whole", 4, "a"), body, cheat=True),
                    lambda z: all((z.s.read("F", y) == z.s.read("F", x) ** 2 % Q).all() for x, y in zip(z.a, z.z)))
    n = M - f - gF.d; x = [foresee(gF.d, n), foresee(gF.d, n - 1), foresee(gF.d + 1, n - 1), foresee(0, 0)]
    check("outside the model, with the notes of M - f - f' = %d honest parties foreseen four false squares cancel, %s; with one note less, guessed %s or awaited %s; with no move %s" % (n, *x),
          x[0] == (M - f, "false") and x[1][0] == x[2][0] == 0 and x[3] == (M - f, "true"))

    # form (a)
    y, sel = o.lines[0].y[0], (np.arange(k) == 0) * 1; other = o.s.read("F", y)[1]
    def carried(how):
        got = {}
        def body(s, _):
            one = s.In("F", ones(s)); w = s.keep("F", [], [(one, sel)], "selector"); u = s.opens("F", [], [(one, sel)], "factor")
            got["e"] = s.opens("F", [(w, y)] * (how == "product"), [(y, u if how == "reply" else sel)] * (how != "product"), "item")
            return {}
        return ends(lambda: small(M, f, k, 8, (), {"sum selector": lambda e: (e + 1 - sel) % Q, "reply factor": lambda e: 0 * e + 1}, "F", lambda s: None, body, after=o.s.g[-1]), lambda z: True), got["e"][1]
    x = [carried(h) for h in ("name", "product", "reply")]
    check("a carried wire under a factor from the name, in a product, and under a reply: each batch stops, and the slot of a neighbour shows %s (its value is %d)" % ([int(t[1]) for t in x], other),
          all(t[0][0] == 0 for t in x) and [t[1] for t in x] == [0, other, other] and other > 0)

    # form (c)
    false = {"reply D 0 0": lambda e: (e + 16 * 999 + 1) % Q}
    pair("the row of the ties modulo q", "tie row F", two, good, false, M, f, "a false private reply gives false high bits")
    pair("the tie reads x, and not the private reply", "tie reads x", two, good, false, M, f, "the same")
    up = np.zeros((4, k), np.int64); up[0] = 16 * 999 + 1
    x = ends(lambda: two((), false | {"xi": lambda c: (c + gF.poly(up, np.zeros((4, f), np.int64))) % Q}), good)
    check("a false private reply that a shift of the row makes up: %s" % (x,), x == (M, "true"))
    x = ends(lambda: two((), false | {"x1": 0, "number 0": lambda v: (v - up.T.ravel()) % Q}, cheat=True), good)
    check("a false private reply to a cheater, who enters the true number: %s" % (x,), x == (M - f, "true"))
    x = [ends(lambda: two((), m | {"numbers of 0": lambda v: (v - up.T.ravel()) % Q}, cheat=True), good) for m in (false, {})]
    check("a false private reply to an honest dealer that the number of a cheater makes up: %s; this number alone, %s" % tuple(x), x[0] == (M - f, "true") and x[1][0] == 0)


if __name__ == "__main__":
    print("1. Honest runs")
    for M, f, k, seeds in ((7, 2, 2, (1, 2)), (11, 3, 3, (1,))):
        for seed in seeds:
            o = first(M, f, k, seed); A = plant(o); z = second(o, A, seed + 1); at = named(o)[0]
            check("%d parties, f = %d, %d slots: both batches pass with true outputs, on %d rows; %d dropped lines of nonces, %d empty attempts, %d near places, %d dropped digits, trees of depth %d"
                  % (M, f, k, sum(len(b.rows[r]) for b in (o.s, z.s) for r in "EFP"), sum((x.h == 0).sum() for x in o.lines), at.count(None), sum(z.s.read("E", t).sum() for t in z.flag), z.dropped, z.s.lk[0]["depth"]),
                  o.s.alive.all() and z.s.alive.all() and true_first(o) and true_second(o, A, z))
    M, f, k = 7, 2, 2
    o = first(M, f, k, 1); A = plant(o)
    check("control: the test of outputs fails on another matrix", not true_second(o, [[A[0][0] + 1, A[0][1]], A[1]], second(o, A, 2)))
    print("2. Lies under all rules, among 7")
    flip = lambda i: lambda x, *_: x ^ (np.arange(x.size) == i).reshape(x.shape)
    bump = lambda i, m: lambda x, *_: (x + (np.arange(x.size) == i).reshape(x.shape)) % m
    one = {"a false carry": {"sum nonce#9": flip(3)}, "a false top of a nonce": {"reply nonce#68": flip(0)}, "a false bit chosen": {"sum chosen": flip(1)}, "a false point of a root": {"roots": bump(5, Q)},
           "a false root": {"values of roots": bump(1, Q)}, "a false gate": {"sum gate": bump(0, Q)}, "a false coin": {"coin 0": flip(0)}, "a false second coin": {"coin 1": flip(2)}, "a false note": {"note": lambda e, p, r, s: (e + 1) % Q if (p, r) == (0, "F") else e}}
    for name, move in one.items():
        x = ends(lambda: first(M, f, k, 1, (), move, 2), true_first); check("%s: %s" % (name, x), x[0] == 0)
    both = {"a false private reply": {"reply D 1 2": bump(1, Q)}, "a false point of a late input": {"late 0": flip(8 * 4)}, "false bits from the dealer": {"number 1": bump(3, Q)},
            "a false shift of a row": {"xi": lambda c: (c + geo("F", M, f, k).poly(np.ones((8, k), np.int64), np.zeros((8, f), np.int64))) % Q, "reply D 0 0": bump(0, Q)},
            "a false moved bit": {"sum moved": flip(2)}, "a false middle digit": {"reply middle": flip(1)}, "a false link of place and digit": {"reply theta": flip(0)},
            "a false residue of a digit": {"sum digit residue": bump(0, P)}, "a false power": {"sum power": bump(1, P)}}
    for name, move in both.items():
        x = ends(lambda: second(o, A, 2, (), move), lambda z: true_second(o, A, z)); check("%s: %s" % (name, x), x[0] == 0)
    x = ends(lambda: second(o, A, 2, ("tie row P",), {"digit": lambda c: (c + geo("P", M, f, k).poly(np.ones((12, k), np.int64), np.zeros((12, f), np.int64))) % P}), lambda z: true_second(o, A, z))
    y = ends(lambda: second(o, A, 2, (), {"digit": lambda c: (c + geo("P", M, f, k).poly(np.ones((12, k), np.int64), np.zeros((12, f), np.int64))) % P}), lambda z: true_second(o, A, z))
    check("a shift of the rows modulo p: %s under all rules, %s without the row of the ties modulo p" % (y, x), y[0] == 0 and x == (M, "false"))
    x = [[second(o, A[:1], seed, d) for seed in (2, 4, 5, 6, 7)] for d in ((), ("selector",))]
    check("the selector on digits: of %d dropped lines, %d show lower digits under the rule, and %d without it" % (sum(z.dropped for z in x[0]), sum(z.stray for z in x[0]), sum(z.stray for z in x[1])), sum(z.stray for z in x[0]) == 0 < sum(z.stray for z in x[1]))
    for M, f, k in ((7, 2, 2), (11, 3, 3)):
        print("3. Rules dropped, among %d, by the coordinator alone or beside %d cheaters" % (M, f)); moves(M, f, k)
    print("%d checks fail" % len(bad)); sys.exit(1 if bad else 0)
