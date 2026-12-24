#!/usr/bin/env python3
"""A toy of the set-up in proofs/glaze-lasting-pool-setup.md: parties on messages, a lying coordinator, and plays on tests of Table 1 and on the rules and limits of section 6.
Run: python3 lasting_setup_toy.py   (from code/calc/variants; needs numpy; under five minutes)

Most plays have five parties with threshold three and two cheaters, or four of four with three. Others have two of five, three of four or five of five with T - 1 cheaters, and most limits have one cheater or none.
The moduli are small: P has 24 bits and Q has 89. v has 20 entries, the MAC key one coordinate in place of three, D two in place of five, and digits six bits.
A play works if a store stands that the rules or Lemma T (c) or (d) bar, or if the adversary computes a hidden value. It reads messages, public weights and the state of cheaters.
The plays on erasure and on a recording also read the kept values or the pair keys of one honest party, as their rows say.
Real: steps 1 to 4 and 6 to 11 on messages, with covers, pads, points, trees, rows, tosses, MACs and tags.
Ideal: the engine. It draws all values, and its rounds stand in the digest as one listed draw of each party. Its theorem hides the shares of one honest party only. Plays marked "engine's shares"
read those of other honest parties through given(), so they show what the proof needs, and no read of the lattice engine.
Left out: the runs of step 5 (each ordered pair has transfers from the engine for its trees), load, the count of starts, and sessions but for one fresh row (lasting_setup_sessions.py runs them).
Links have pads under the differences d only, and no play reads what else passes between two honest parties. Pieces of a toss are committed by a plain hash.
"""
import bisect
import itertools
import math
import sys

from _inputs_kit import H, Net, controls, xor
from _lasting_setup_toy import *

FIVE, FOUR, TWO, NONE = (5, 3, (2, 4)), (4, 4, (1, 2, 3)), (5, 2, (2,)), (5, 3, ())


class Run:
    def __init__(r, net, shape=FIVE, form=FORM, own=FORM, after=None, values=None):
        """form stands in the coordinator's task and own in the code. A run after another has the same parties, with their keys and stores. values fixes the draws of the engine."""
        r.net, (r.n, r.t, r.bad), r.f, r.xi, r.rng = net, shape, form, [0] * NV, net.rng if values is None else np.random.default_rng(values)
        keys = {(i, j): net.rng.bytes(32) for i in range(r.n) for j in range(i + 1, r.n)}
        r.ps = [Member(net, i, r.n, r.t, {j: keys[min(i, j), max(i, j)] for j in range(r.n) if j != i}, i in r.bad, own) for i in range(r.n)]
        for p, x in zip(r.ps, after.ps if after else ()):
            p.keys, p.host = x.keys, x.host
        r.good, r.c = [i for i in range(r.n) if i not in r.bad], r.ps[(*r.bad, 0)[0]]

    def go(r, **lie):
        """One session. lie names a moment and a function on the run that the adversary calls there."""
        ps, n, act = r.ps, r.n, lambda name: lie.get(name, lambda r: None)(r)
        every = lambda xs: all(x is not None for x in xs)
        to = lambda boxes, i: {j: boxes[j][i] for j in range(n) if j != i}
        r.nonces = [p.start(form=r.f) for p in ps]
        act("nonces")
        r.entries = [p.named(nonces=r.nonces) for p in ps] if every(r.nonces) else [None]
        act("entries")
        if not every(r.entries) or not every([p.listed(entries=r.entries) for p in ps]):
            return False
        r.v, shares = engine(r.rng, n, r.f)
        for p, x in zip(ps, shares):
            p.passed(x)
        r.hand = [p.hand(**lie.get("dealers", {})) for p in ps]
        r.o, r.coms = [sum(x) % P for x in zip(*[m["lift"] for m in r.hand])], [m["com"] for m in r.hand]
        act("lift")
        names = lambda i: [x for x in shares[0] if isinstance(x, tuple) and dest(x) == i]
        r.deal = [p.deal(sums={x: [sum(y) % P for y in zip(*[r.hand[j]["box"][x] for j in range(n) if j != p.i])] for x in names(p.i)}, o=r.o, coms=r.coms) for p in ps]
        if not every(r.deal):
            return False
        r.totals = [[sum(m["points"][i][x] for m in r.deal if i in m["points"]) % Q for x in range(NV)] for i in range(n)]
        act("deal")
        r.rows = [None] * n
        for p in sorted(ps, key=lambda p: p.corrupt):
            r.rows[p.i] = p.commit(total=r.totals[p.i], d=to([m["d"] for m in r.deal], p.i))
        if not every(r.rows) or not every([p.hold(box=to(r.rows, p.i)) for p in ps]):
            return False
        act("rows")
        if not (r.step_8(act) and r.step_10(act)):
            return False
        act("last")
        r.stored = [i for i in r.good if ps[i].store(opened=r.last)]
        return r.stored == r.good

    def step_8(r, act=lambda name: None):
        """Toss A and the claims."""
        ps, to = r.ps, lambda boxes, i: {j: boxes[j][i] for j in range(r.n) if j != i}
        r.a = getattr(r, "early", None) or [p.open(which=0) for p in ps]
        act("toss A")
        r.claims = [p.claim(opened=r.a) for p in ps] if all(r.a) else [None]
        if not all(r.claims):
            return False
        r.w, r.polys = [sum(x) % Q for x in zip(*[m["w"] for m in r.claims])], [m["poly"] for m in r.claims]
        act("claims")
        return all([p.claimed(polys=r.polys, hashes=to([m["hashes"] for m in r.claims], p.i), w=r.w) for p in ps])

    def step_10(r, act=lambda name: None):
        """Toss B and the tie, up to the openings of check shares."""
        ps, to = r.ps, lambda boxes, i: {j: boxes[j][i] for j in range(r.n) if j != i}
        r.b = [p.open(which=1) for p in ps]
        act("toss B")
        r.ties = [p.tie(opened=r.b) for p in ps] if all(r.b) else [None]
        if not all(r.ties):
            return False
        r.polys, r.hashes, r.dcoms = [m["poly"] for m in r.ties], [m["hashes"] for m in r.ties], [m["com"] for m in r.ties]
        act("tie")
        r.last = [p.tied(polys=r.polys, hashes=to(r.hashes, p.i), coms=r.dcoms, tags=to([m["tags"] for m in r.ties], p.i)) for p in ps]
        return all(r.last)

    def true(r):
        return all((sum(weight(j, s) * r.ps[j].held[x] for j in s) - r.v[x]) % Q == 0 for s in itertools.combinations(range(r.n), r.t) for x in range(r.f["tied"]))

    def off(r, *xi):
        """Corrupt parties commit shares whose value at 0 is v + xi, on polynomials that vanish at the honest points (a false deal does the same)."""
        bump, r.xi = through([0] + [j + 1 for j in r.good], [1] + [0] * len(r.good)), list(xi) + [0] * (NV - len(xi))
        for j in r.bad:
            r.ps[j].bend["share"] = lambda x, j=j: [(a + b * at(bump, j + 1)) % Q for a, b in zip(x, r.xi)]


class Stop(Exception):
    pass


def until(r, moment, look, **lie):
    """Runs up to the moment, ends the run there and gives what look finds, or None if the run ended before."""
    found = []
    def end(r):
        found.append(look(r))
        raise Stop
    try:
        r.go(**{**lie, moment: end})
    except Stop:
        pass
    return found[0] if found else None


def given(r, j):
    """The engine's shares of party j, which the ideal engine hands out for all parties but 0."""
    assert j
    return r.ps[j].sh


dot = lambda a, b: sum(x * y for x, y in zip(a, b))
ring = lambda a, b: [sum((1 if i + j < 4 else -1) * a[i] * b[j] for i in range(4) for j in range(4) if (i + j) % 4 == t) for t in range(4)]
whole = lambda a, b: a + b + ring(a, a) + ring(a, b) + ring(b, b)
ALL = [whole(list(g[:4]), list(g[4:])) for g in itertools.product((-1, 0, 1), repeat=8)]
share_weights = lambda p, j: (lambda rows: [at(rows[x // 3], x % 3 + 1) for x in range(NV)])(p.wb(j))
slope = lambda r, j: at(through([0] + [i + 1 for i in r.bad], [1] + [0] * len(r.bad)), j + 1)
known = lambda r, j: [at(through([0] + [i + 1 for i in r.bad], [0] + [r.ps[i].share[x] for i in r.bad]), j + 1) for x in range(NV)]      # Lemma T (b): the share of j is slope times v plus this
from_share = lambda r, j, share: [mid((a - b) * inv(slope(r, j)), Q) for a, b in zip(share, known(r, j))]


def reduce(rows, count):
    """Elimination modulo Q on the first count columns. It gives the rows with a pivot, by column, and the other rows."""
    rows, pivots = [[x % Q for x in row] for row in rows], {}
    for c in range(count):
        top = next((row for row in rows if row[c]), None)
        if top:
            rows.remove(top)
            top = scale(inv(top[c]), top)
            clear = lambda row: [(x - row[c] * y) % Q for x, y in zip(row, top)]
            rows, pivots = [clear(row) for row in rows], {**{k: clear(row) for k, row in pivots.items()}, c: top}
    return pivots, rows


def solve(rows):
    """The one solution of linear equations modulo Q, each with its value last, or None."""
    count = len(rows[0]) - 1
    pivots, rest = reduce(rows, count)
    return [mid(pivots[c][-1], Q) for c in range(count)] if len(pivots) == count and not any(x[-1] for x in rest) else None


def from_gap(g):
    """v from v less the v of another run. The gaps on tr are linear in sk."""
    a, b, unit = g[:4], g[4:8], [[int(i == j) for j in range(4)] for i in range(4)]
    times_ = lambda x: list(zip(*[ring(x, u) for u in unit]))
    rows = [[2 * y for y in x] + [0] * 4 for x in times_(a)] + [list(x) + list(y) for x, y in zip(times_(b), times_(a))] + [[0] * 4 + [2 * y for y in x] for x in times_(b)]
    key = solve([x + [y + z] for x, y, z in zip(rows, g[NSK:], whole(a, b)[NSK:])])
    return key and whole(key[:4], key[4:])


def honest(net): r = Run(net); return r.go() and r.true()
def honest_four(net): r = Run(net, FOUR); return r.go() and r.true()
def honest_late(net): r = Run(net, form=LATE, own=LATE); return r.go() and r.true()
def honest_seeded(net): r = Run(net, form=SEEDED, own=SEEDED); return r.go() and r.true()
def honest_two(net): r = Run(net, TWO); return r.go() and r.true()
def stands(r, **lie): return r.go(**lie) and not r.true()
def shift_o(by): return lambda r: r.o.__setitem__(0, (r.o[0] + by) % P)


def lift_error(net): return stands(Run(net), lift=shift_o(1))
def no_lanes(net): return stands(Run(net, form=dict(FORM, lanes=0)), lift=shift_o(1))
def late_error(net): return stands(Run(net, form=LATE, own=LATE), lift=shift_o(1))
def twice(net): r = Run(net); return r.go() and Run(net, after=r).go()


def side_by_side(net):
    """A second run starts and stores while the last message of the first is held back."""
    a, out = Run(net), []
    return a.go(last=lambda r: out.append(Run(net, after=a).go())) and out[0]


def split_runs(net):
    """Two runs are open. Party 0 gets the last message of one, and party 1 that of the other."""
    a = Run(net)
    return until(a, "last", lambda a: until(Run(net, after=a), "last", lambda b: b.ps[0].store(opened=b.last)) and a.ps[1].store(opened=a.last))


def later_store(net):
    """Party 0 alone stores. It takes part in a later run, which stores at parties 1 and 3 with no drop."""
    a = Run(net)
    until(a, "last", lambda a: a.ps[0].store(opened=a.last))
    b = Run(net, after=a)
    return not b.go() and getattr(b, "stored", None) == [1, 3]


def multiple_of_p(net):
    r = Run(net, FOUR)
    r.off(P)
    return stands(r)


def fix_w(r): r.w = [(w - dot(o, r.xi)) % Q for w, o in zip(r.w, r.c.om)]       # the corrupt side knows its offset and takes it out of the sums


def false_sum(net):
    r = Run(net, FOUR)
    r.off(5)
    return stands(r, claims=fix_w)


def any_offset(net):
    """Uniform residues on all entries of sk, among five."""
    r = Run(net)
    r.off(*res(NSK, Q, net.rng.bytes(16)))
    return stands(r, claims=fix_w)


def fit(r, i):
    """The polynomial at place i is moved so that the sums meet."""
    gap = sum(c * mid(w, Q) for c, w in zip(r.c.chi, r.w)) - sum(at(p, x) for p in r.polys for x in spots(r.f))
    r.polys[i] = [(r.polys[i][0] + gap * inv(r.f["k"])) % Q] + r.polys[i][1:]
    return gap * inv(r.f["k"]) % Q


def false_r(net):
    r = Run(net, FOUR)
    r.off(5)
    return stands(r, claims=fix_w, tie=lambda r: fit(r, r.c.i))


def other_place(net):
    r = Run(net, FOUR)
    r.off(5)
    return stands(r, claims=fix_w, tie=lambda r: fit(r, 0))


def covers(net):
    """Three honest parties: the adversary lacks the shares of party 0, and reads them on their way to party 1."""
    def deal(r):
        name = ("a", r.c.i, 1)
        a = [(r.hand[0]["box"][name][t] + sum(given(r, j)[name][t] for j in range(1, 5))) % P for t in range(len(r.c.sh[name]))]
        return [(x + d - y) % P for x, d, y in zip(a, r.deal[1]["d"][r.c.i][0], r.c.link(1, 1, len(a)))] == r.ps[1].b[r.c.i]
    return until(Run(net), "deal", deal)


def rows_from(r, g, D):
    """A corrupt verifier that knows the D of its grower g forms both strings of each transfer, so all leaves, the rows of g and then v."""
    c, f = r.c, r.f
    keep, b, (trees, diffs, _), vecs = list(c.got["z", g, c.i]), c.b[g], r.rows[g][c.i][0], []
    other = [(keep[WIDE * t + u] + (1 - 2 * b[t]) * D[WIDE * (t // 4) + u]) % P for t in range(len(b)) for u in range(WIDE)]
    for col in range(3):
        one, hole = c.rebuild(g, col, trees[col][0], b)
        c.got["z", g, c.i] = other
        one[hole] = c.rebuild(g, col, trees[col][0], [1 - x for x in b])[0][hole]
        c.got["z", g, c.i] = keep
        vecs.append([(d + sum(x)) % Q for d, x in zip(diffs[col], c.leaf_rows(g, c.i, col, one, len(diffs[col])))])
    return from_share(r, g, [at(through(cols(f)[:3], [u[x // 3] for u in vecs]), x % 3 + 1) for x in range(NV)])


def bare_product(net):
    """The grower is party 1 and the holder is corrupt. It reads the share of party 0 alone, so aD, and divides by a."""
    r, D = Run(net), []
    def lift(r):
        c, name = r.c, ("z", 1, r.c.i)
        def total(n):
            veil = c.cover("cover", 0, len(c.sh[n]), P, *c.handed(0, n))
            return [r.hand[0]["box"][n][t] - veil[t] + sum(given(r, j)[n][t] for j in range(1, 5)) for t in range(len(c.sh[n]))]
        z, a, mine = total(name), total(("a", 1, c.i)), known_pad(r, 0, name, len(c.sh[name]), P, "hand pad")
        D.extend((z[WIDE * t + u] - mine[WIDE * t + u]) * inv(a[t], P) % P for t in range(0, len(a), 4) for u in range(WIDE))
    return until(r, "rows", lambda r: rows_from(r, 1, D) == r.v, lift=lift)


def rest(r, x): return sum(given(r, j)["v"][x] for j in range(1, r.n))
def lift_pad(net):
    x = next(x for x in range(NV) if 0 not in [(x + u) % 5 for u in range(3)])
    return until(Run(net), "lift", lambda r: mid(r.hand[0]["lift"][x] - known_pad(r, 0, "lift")[x] + rest(r, x), P) == r.v[x])


def known_pad(r, i, label, count=NV, m=P, rule="lift pad"):
    return [sum(x) % m for x in zip(*[[(1 if i < j else -1) * y for y in r.ps[j].cover(rule, i, count, m, label)] for j in r.bad])]


def opened_lift(r): return [mid(o - sum(r.ps[j].w[x] for j in r.bad), P) for x, o in enumerate(r.o)]
def no_mask(net): return until(Run(net), "lift", lambda r: opened_lift(r) == r.v)
def named_dealers(net): return until(Run(net), "lift", lambda r: opened_lift(r) == r.v, dealers=dict(dealers=[[2, 4]] * NV))


def deal_shows(net):
    """Value 2 has the dealers 2, 3, 4. The honest dealer 3 has a point from a seed at party 4 and sends points to 1 and 2."""
    def deal(r):
        four = r.ps[4].point(3, 3)[2]
        two = r.deal[3]["points"][2][2] - r.ps[2].veil(3, 3)[2]
        w = -through([2, 3, 5], [r.deal[3]["points"][1][2], two, four])[0]
        return mid(opened_lift(r)[2] - w, Q) == r.v[2]
    return until(Run(net), "deal", deal)


def same_k(net):
    """A corrupt holder solves each D from two transfers on one K."""
    def rows(r):
        a, z = r.c.got["a", 0, r.c.i], r.c.got["z", 0, r.c.i]
        return rows_from(r, 0, [(z[WIDE * t + u] - z[WIDE * (t + 1) + u]) * inv(a[t] - a[t + 1], P) % P for t in range(0, len(a), 4) for u in range(WIDE)]) == r.v
    return until(Run(net), "rows", rows)


def same_label(net):
    """All rows of a column read one residue, so what is sent for them gives each row less M_0. The opening of step 8 then gives M_0."""
    def claims(r):
        xs, beta = cols(r.f)[:3], [w[0] for w in r.c.wa[:8]]
        gaps = [[x - d[8] for x in d[:8]] for d in r.rows[0][r.c.i][0][1][:3]]
        return from_share(r, 0, from_columns(r, xs, [[y + (at(r.polys[0], x) - dot(beta, g)) * inv(1 + sum(beta)) for y in g] for x, g in zip(xs, gaps)])) == r.v
    return until(Run(net), "claims", claims)


def same_column(net): return until(Run(net), "rows", lambda r: (lambda d, v: (d[0][0] - d[1][0] - v[0][0] + v[0][1]) % Q == 0)(r.rows[0][r.c.i][0][1], r.ps[0].vecs))
def both_ways(net): return until(Run(net), "rows", lambda r: (r.rows[0][r.c.i][0][1][0][0] - r.rows[r.c.i][0][0][1][0][0] - r.ps[0].vecs[0][0] + r.c.vecs[0][0]) % Q == 0)


def in_session(net):
    """A fresh row of a session reads the residues of the first row of the store. Party 0 holds 8/15 of v plus a known vector, so short masks leave three entries of sk modulo 15."""
    r = Run(net)
    if not r.go():
        return False
    sent = r.ps[0].session(nonces=r.nonces)[r.c.i]
    gap = through(cols(r.f)[:3], [d[0] - x for d, x in zip(r.rows[0][r.c.i][0][1], sent[:3])])
    return [mid(2 * mid(15 * (at(gap, x + 1) - known(r, 0)[x]), Q), 15) for x in range(3)] == r.v[:3]


def two_sessions(net):
    r = Run(net)
    if not r.go():
        return False
    (a, y), (b, z) = [(r.ps[0].session(nonces=r.nonces)[r.c.i], r.ps[0].y) for _ in range(2)]
    gap = through(cols(r.f)[:3], [u - w for u, w in zip(a[:3], b)])
    return [mid(at(gap, x), Q) for x in spots(r.f)] == [u - w for u, w in zip(y, z)]


def on_keys(net, look): return until(Run(net, form=SEEDED, own=SEEDED), "toss A", look)
def from_columns(r, xs, ys): return [at(through(xs, [y[x // 3] for y in ys]), x % 3 + 1) for x in range(NV)]


def two_verifiers(net):
    """One seeded stream toward two cheaters: the difference of their keys is the value times the difference of their digits."""
    def look(r):
        a, b = (r.ps[j] for j in r.bad)
        use = [c for c in range(len(cols(r.f))) if a.digit[0][c] != b.digit[0][c]][:3]
        return from_share(r, 0, from_columns(r, [cols(r.f)[c] for c in use], [[(x - y) * inv(a.digit[0][c] - b.digit[0][c]) for x, y in zip(a.key[0][c], b.key[0][c])] for c in use])) == r.v
    return on_keys(net, look)


def two_columns(net):
    """One residue under all columns of a row: seven keys fix three coefficients and the residue."""
    def look(r):
        c = r.c
        rows = [solve([[d * pow(x, e, Q) for e in range(3)] + [-1, k[u]] for d, x, k in zip(c.digit[0], cols(r.f), c.key[0])]) for u in range(7)]
        return None not in rows and from_share(r, 0, [at(rows[x // 3][:3], x % 3 + 1) for x in range(NV)]) == r.v
    return on_keys(net, look)


def two_rows(net):
    """One residue under all rows of a column: two keys differ by the digit times the difference of the rows."""
    def look(r):
        use = [c for c, d in enumerate(r.c.digit[0]) if d][:3]
        share = [at(through([cols(r.f)[c] for c in use], [(r.c.key[0][c][u] - r.c.key[0][c][6]) * inv(r.c.digit[0][c]) for c in use]), 3) for u in range(6)]
        return [mid((a - b) * inv(slope(r, 0)), Q) for a, b in zip(share, known(r, 0)[2::3])] == r.v[2::3]
    return on_keys(net, look)


def early_toss(net):
    r = Run(net, FOUR)
    r.off(5)
    def deal(r):
        early = [p.open(which=0) if not p.corrupt else (p.secret[0], {j: p.tag(j, p.i, j, "echo", 0) for j in p.others}) for p in r.ps]
        if all(early):
            r.early = early
            om = Member.toss_a(r.f, H("toss", r.c.dg, 0, [x[0] for x in early]), 8)[1]
            r.c.bend["Y"] = lambda y: [(a - 5 * o[0]) % Q for a, o in zip(y, om)]
    return stands(r, deal=deal)


def ground_toss(net):
    """A secret that need not open its commitment is chosen until all weights on the false place are small."""
    r = Run(net, FOUR)
    r.off(P)
    def toss(r):
        for _ in range(200000):
            x = net.rng.bytes(32)
            seed = H("toss", r.c.dg, 0, [x if j == r.c.i else y[0] for j, y in enumerate(r.a)])
            if all(abs(res(1, 2 ** r.f["e"] + 1, seed, "omega", l)[0] - 2 ** (r.f["e"] - 1)) <= 60 for l in range(r.f["lanes"])):
                r.a[r.c.i] = (x, r.a[r.c.i][1])
                return
    return stands(r, **{"toss A": toss})


def no_word(net):
    r = Run(net)
    a, b = r.bad
    r.ps[a].bend["share"] = lambda x: [(x[0] + weight(b, range(5))) % Q] + x[1:]
    r.ps[b].bend["share"] = lambda x: [(x[0] - weight(a, range(5))) % Q] + x[1:]
    return stands(r)


def offset_for_set(net):
    """Shares that keep the sum over all five and give the set of party 0 and the two cheaters a uniform offset of their choice on all entries of sk."""
    r, xi = Run(net), res(NSK, Q, net.rng.bytes(16)) + [0] * (NV - NSK)
    (a, b), five = r.bad, range(5)
    s = (0, a, b)
    k = inv(weight(a, s) * weight(b, five) - weight(b, s) * weight(a, five))
    for j, by in ((a, weight(b, five)), (b, -weight(a, five))):
        r.ps[j].bend["share"] = lambda x, by=by: [(y + k * by * z) % Q for y, z in zip(x, xi)]
    return r.go() and all((sum(weight(j, s) * r.ps[j].held[x] for j in s) - r.v[x] - xi[x]) % Q == 0 for x in range(NV))


def fraction_row(net):
    """The last row of shares has a spare place, where all weights vanish, so a quotient by its factor passes step 10."""
    r, row, spare = Run(net, FOUR), 6, 3
    c = r.c
    def vecs(v):
        c.rows[row] = through(spots(r.f), [c.held[18], c.held[19] + 3, 0])      # the quotient adds 0 and -3 to the values that the sum reads
        return [[((at(c.rows[row], x) + inv(x - spare)) if i == row else y) % Q for y, x in zip(u, cols(r.f))] for i, u in enumerate(v)]
    c.bend["vecs"] = vecs
    c.bend["R"] = lambda p: plus(p, through(cols(r.f)[:2], [at(c.wb(c.i)[row], x) * inv(x - spare) % Q for x in cols(r.f)[:2]]))
    fits = lambda pts: all(at(through([x for x, _ in pts[:3]], [y for _, y in pts[:3]]), x) == y for x, y in pts)
    return r.go() and not any(fits(pts) for pts in itertools.combinations(zip(cols(r.f), c.vecs[row]), len(cols(r.f)) - r.f["d"]))


def claim_shows(net):
    """Party 0 has the weight 8/3 on the key, so its bare claim shows each weighted sum modulo 3."""
    def claims(r):
        lam, mine = weight(0, range(5)), known_pad(r, 0, "claim", r.f["lanes"], Q, "claim pad")
        got = [mid(3 * (w - m - lam * dot(o, known(r, 0))), Q) for w, m, o in zip(r.claims[0]["w"], mine, r.c.om)]
        return all(abs(x) < 2 ** 40 for x in got) and [x % 3 for x in got] == [8 * dot(o, r.v) % 3 for o in r.c.om]
    return until(Run(net), "claims", claims)


def row_shows(net):
    """With no mask the opened row is one equation on seven small values and one mask of a lane."""
    def claims(r):
        beta, places, base = [w[0] for w in r.c.wa], range(0, NV, 3), known(r, 0)
        left = (at(r.polys[0], 1) - sum(b * base[x] for b, x in zip(beta, places))) * inv(beta[7]) % Q
        step_ = [b * slope(r, 0) * inv(beta[7]) % Q for b in beta]
        fits = [g for g in itertools.product(*[range(-1, 2) if x < NSK else range(-4, 5) for x in places]) if abs(mid(left - dot(g, step_), Q)) < 2 ** 31]
        return fits == [tuple(r.v[x] for x in places)]
    return until(Run(net, FOUR), "claims", claims)


def late_share(net):
    """An opening that need not meet its fingerprint gives a random value. After the honest openings the two cheaters search for two openings whose values close the sum."""
    r = Run(net)
    def last(r):
        (a, b), value = r.bad, lambda j, rnd: masked(r.c.sid, j, rnd, r.dcoms[j][1])[1]
        goal = -sum(value(j, r.last[j][0]) for j in r.good) % P
        table = {x: z for z in (net.rng.bytes(32) for _ in range(2 ** 13)) if (x := value(a, z)) < P}
        more, zb = next((n, z) for n, z in enumerate(iter(lambda: net.rng.bytes(32), None), 1) if (x := value(b, z)) < P and (goal - x) % P in table)
        net.openings = 2 ** 13 + more
        for j, z in ((a, table[(goal - value(b, zb)) % P]), (b, zb)):
            r.last[j] = (z, {h: r.ps[j].tag(h, j, h, "last", z) for h in r.ps[j].others})
    return stands(r, lift=shift_o(1), last=last)


def four_lists(net, size=512):
    """Four cheaters search on a tree of four lists. Two pairs of lists give short sums, and two of these cancel."""
    r = Run(net, (5, 5, (1, 2, 3, 4)))
    def last(r):
        value = lambda j, rnd: masked(r.c.sid, j, rnd, r.dcoms[j][1])[1]
        lists = [sorted((x, z) for z in (net.rng.bytes(32) for _ in range(size)) if (x := value(j, z)) < P) for j in r.bad]
        def short(a, b, goal):
            keys = [x for x, _ in b]
            return {y - t: (z, u) for x, z in a for t in [(goal - x) % P] for y, u in b[bisect.bisect_left(keys, t - P // size):bisect.bisect_right(keys, t + P // size)]}
        one, two = short(*lists[:2], -value(0, r.last[0][0])), short(*lists[2:], 0)
        for j, z in zip(r.bad, next((x + two[-d] for d, x in one.items() if -d in two), ())):
            r.last[j] = (z, {h: r.ps[j].tag(h, j, h, "last", z) for h in r.ps[j].others})
    return stands(r, lift=shift_o(1), last=last)


def short_count(net):
    """A polynomial of higher degree meets all columns and has a free sum."""
    r = Run(net, FOUR)
    r.off(5)
    def tie(r):
        zero = [1]
        for x in cols(r.f):
            zero = times(zero, [-x, 1])
        gap = sum(c * mid(w, Q) for c, w in zip(r.c.chi, r.w)) - sum(at(p, x) for p in r.polys for x in spots(r.f))
        r.polys[r.c.i] = plus(r.polys[r.c.i], scale(gap * inv(sum(at(zero, x) for x in spots(r.f))), zero))
    return stands(r, claims=fix_w, tie=tie)


def alter_d(net):
    r = Run(net)
    def deal(r):
        m, t = r.deal[0]["d"][1]
        r.deal[0]["d"][1] = ([(m[0] + 1) % P] + m[1:], t)
    return r.go(deal=deal)


def spoiled_side(net):
    """The coordinator flips bits in one side of the first level on the link from party 0 to party 1. A run passes if party 1 reads the other side, which gives the first bit of its digit."""
    first = Run(net)
    for _ in range(12):
        r = Run(net, after=first)
        def hold(box, plain=r.ps[1].hold):
            (trees, *more), t = box[0]
            (low, high), *levels = trees[0][0]
            return plain(box={**box, 0: (([([[xor(low, bytes([1] * 32)), high]] + levels, *trees[0][1:])] + trees[1:], *more), t)})
        r.ps[1].hold = hold
        if r.go():
            return r.ps[1].digit[0][0] >> r.f["bits"] - 1 == 0
    return False


def bad_tree(net):
    r = Run(net)
    r.c.bend["trees"] = lambda t: [([[bytes(32), bytes(32)]] + t[0][0][1:], *t[0][1:])] + t[1:]
    return r.go()


def flat_trees(net):
    """Corrupt provers send trees of depth 0, so each digit and each key is 0."""
    r = Run(net, FOUR)
    r.off(5)
    for j in r.bad:
        r.ps[j].bend["trees"] = lambda t: [([], bytes(32), H([bytes(32)])) for _ in t]
    def rows(r):
        for j in r.bad:
            r.ps[j].tags[0] = [[0] * len(x) for x in r.ps[j].tags[0]]
    return stands(r, rows=rows, claims=fix_w, tie=lambda r: fit(r, r.c.i))


def short_toss(net, more=()):
    """The honest party is last. The list of secrets leaves it out, or holds another piece at its place, so toss A is known at step 2."""
    r = Run(net, (4, 4, (0, 1, 2)))
    r.off(5)
    def deal(r):
        r.early = [(p.secret[0], {j: p.tag(j, p.i, j, "echo", 0) for j in p.others}) for p in r.ps[:3]] + list(more)
        om = Member.toss_a(r.f, H("toss", r.c.dg, 0, [x[0] for x in r.early]), 8)[1]
        r.c.bend["Y"] = lambda y: [(a - 5 * o[0]) % Q for a, o in zip(y, om)]
    return stands(r, deal=deal)


def other_piece(net): return short_toss(net, [(bytes(32), {})])


def tied_twice(net):
    """Party 0 answers the tie a second time, on a commitment that was chosen after its check share opened."""
    def tie(r):
        p, c, tag = r.ps[0], r.c, lambda j, dg, *m: H("tag", r.ps[j].keys[0], j, 0, dg, m)
        call = lambda dg, coms: p.tied(polys=r.polys, hashes={j: (r.hashes[j][0][0], tag(j, dg, r.hashes[j][0][0])) for j in r.bad}, coms=coms, tags={j: tag(j, dg, "check", coms[j]) for j in r.bad})
        first, dg = call(c.dg, r.dcoms), H(c.dg, r.polys, r.dcoms)
        x = -(masked(c.sid, 0, first[0], r.dcoms[0][1])[1] + sum(r.ps[j].delta for j in r.bad if j != c.i)) % P
        rnd = {j: net.rng.bytes(32) if j == c.i else r.ps[j].rnd for j in r.bad}
        coms = [masked(c.sid, j, rnd[j], x) if j == c.i else y for j, y in enumerate(r.dcoms)]
        second, dg = call(dg, coms), H(dg, r.polys, coms)
        return second and p.store(opened=[second] + [(rnd[j], {0: tag(j, dg, "last", rnd[j])}) for j in r.bad]) and not r.true()
    return until(Run(net, FOUR), "tie", tie, lift=shift_o(1))


def claim_rows(r):
    """The claim of party 0 among four as equations on v and its three masks Y."""
    lam, mine = weight(0, range(4)), known_pad(r, 0, "claim", 3, Q, "claim pad")
    return [[lam * slope(r, 0) * x for x in o] + [int(l == u) for u in range(3)] + [w - m - lam * dot(o, known(r, 0))] for l, (o, w, m) in enumerate(zip(r.c.om, r.claims[0]["w"], mine))]


def opened_rows(r, ws, size):
    """The listed polynomial of party 0 as equations on its 21 places of shares, its three Y and the coefficients of its mask."""
    unit = [through(spots(r.f), [int(u == x) for u in range(3)]) for x in range(3)]
    parts = [times(w, u) + [0] * size for w in ws[:8] for u in unit]
    return [[p[e] for p in parts] + [int(e == u) for u in range(size)] + [r.polys[0][e]] for e in range(size)]


def again(net, step_, moment, count, rows, read):
    """The coordinator asks for an answer again and again, on the pieces that are open. Each pass moves the digest, so each toss is new, and the masks stay."""
    r, seen = Run(net, FOUR), []
    def more(r):
        r.ps[0].open = lambda which, kept=(r.a[0], r.b[0]): kept[which]
        for _ in range(count):
            if not step_(r, lambda name: name == moment and seen.extend(rows(r))):
                return False
        return read(r, seen) == r.v
    return until(r, "last", more)
def claims_again(net): return again(net, Run.step_8, "claims", 8, claim_rows, lambda r, x: solve(x)[:NV])
def rows_again(net): return again(net, Run.step_8, "claims", 9, lambda r: opened_rows(r, r.c.wa, 3), lambda r, x: from_share(r, 0, solve(x)))


def ties_again(net):
    """Toss A stays, so the answers give twelve equations on the share, which pick v."""
    def read(r, x):
        left, base = reduce(reduce([y[21:-1] + y[:20] + y[-1:] for y in x], 8)[1], 28)[0].values(), known(r, 0)      # the spare place holds 0
        fits = [v for v in ALL if all((dot(y[8:-1], [slope(r, 0) * a + b for a, b in zip(v, base)]) - y[-1]) % Q == 0 for y in left)]
        return len(left) == 12 and len(fits) == 1 and fits[0]
    return again(net, Run.step_10, "tie", 4, lambda r: opened_rows(r, r.c.wb(0), 5), read)


def copies(net):
    """Eight runs on equal bytes and equal values of the engine. A cheater lists another piece in each, so toss A is new and the masks Y stay."""
    first, seen = Run(net, FOUR), []
    for n in range(8):
        r = Run(net, FOUR, after=first, values=1)
        r.c.bend["secret"] = lambda x: [H(n), x[1]]
        seen += until(r, "claims", claim_rows)
    got = solve(seen)
    return got and got[:NV] == r.v


def other_values(net):
    """Two runs on equal bytes, beside other values of the engine. The masks of the lift cancel, and the second run stores."""
    first = Run(net, FOUR)
    before, r = until(first, "lift", opened_lift), Run(net, FOUR, after=first)
    return r.go() and from_gap([a - b for a, b in zip(opened_lift(r), before)]) == r.v


def kept_d(net): r = Run(net); return r.go() and rows_from(r, 1, r.ps[1].host["kept"].get("D", {r.c.i: [0] * 99})[r.c.i]) == r.v
def kept_w(net): r = Run(net, FOUR); return r.go() and [a - b for a, b in zip(opened_lift(r), r.ps[0].host["kept"].get("w", [0] * NV))] == r.v


def swap(net, victims, told):
    """The coordinator lists commitments of its own at the honest places but those of the victims, toward the parties in told. It forms the check shares of the victims from their shares of the engine."""
    def tie(r):
        ps, c = r.ps, r.c
        cp = c.toss_b(c.toss(1, r.b))[2]
        bare = lambda sh: sum(k * (dot(o, sh["mac"]) + sh["mac"][NV + l] - sh["key"][0] * w) for l, (k, o, w) in enumerate(zip(cp, c.om, c.W)))
        guess = sum(bare(given(r, j)) + known_pad(r, j, "check", 1, P, "check pad")[0] for j in victims)
        rnd, x = {j: net.rng.bytes(32) for j in r.good if j not in victims}, -(guess + sum(ps[j].delta for j in r.bad)) % P
        coms = [masked(c.sid, j, rnd[j], x * (j == 0)) if j in rnd else y for j, y in enumerate(r.dcoms)]
        last = [p.tied(polys=r.polys, hashes={j: r.hashes[j][p.i] for j in p.others}, coms=coms if p.i in told else r.dcoms, tags={j: r.ties[j]["tags"][p.i] for j in p.others}) for p in ps]
        last = [(rnd[j], y[1] if y else {}) if j in rnd else y for j, y in enumerate(last)]
        return all(last) and any([ps[j].store(opened=last) for j in victims]) and not r.true()
    return until(Run(net), "tie", tie, lift=shift_o(1))


swaps = [lambda net: swap(net, (1, 3), range(1, 5)), lambda net: swap(net, (1,), (1, 2, 4)), lambda net: swap(net, (1, 3), range(5))]


def tries(net):
    """A refused step takes another message. The prover finds one digit at each of steps 6, 8 and 10, and a false polynomial that differs on these three columns passes."""
    r = Run(net, FOUR)
    r.off(5)
    p, c, f, digit = r.ps[0], r.c, r.f, []
    hold, claimed, tied, xs, move = p.hold, p.claimed, p.tied, cols(f), [0]
    tagged = lambda m: (m, c.tag(0, c.i, 0, m))
    def search(call):
        for g in range(2 ** f["bits"]):
            if out := call(g):
                digit.append(g)
                return out
    def sums(ws, off): return tagged(H([(sum(at(w, x) * t for w, t in zip(ws, c.tags[0][k])) + (off[k] if k < len(off) else 0)) % Q for k, x in enumerate(xs)]))
    def holds(box):      # the sides that the guess does not read are spoiled in column 0, and M_0 is off by one in column 1
        trees, diffs, moves = box[c.i][0]
        diffs = [[(y + ((k, u) == (1, len(x) - 2))) % Q for u, y in enumerate(x)] for k, x in enumerate(diffs)]
        spoil = lambda g: [[bytes(32) if u == g >> (f["bits"] - 1 - t) & 1 else y for u, y in enumerate(pair)] for t, pair in enumerate(trees[0][0])]
        return search(lambda g: hold(box={**box, c.i: tagged(([(spoil(g), *trees[0][1:])] + trees[1:], diffs, moves))}))
    def tie(r):
        zero = [1]
        for x in xs[3:]:
            zero = times(zero, [-x, 1])
        gap = sum(a * mid(w, Q) for a, w in zip(c.chi, r.w)) - sum(at(y, x) for y in r.polys for x in spots(f))
        move[:] = scale(gap * inv(sum(at(zero, x) for x in spots(f))), zero)
        r.polys[c.i] = plus(r.polys[c.i], move)
    p.hold = holds      # the coordinator repeats these three calls, each time with another message
    p.claimed = lambda hashes, **m: search(lambda g: claimed(hashes={**hashes, c.i: sums(c.wa, [0, -g])}, **m))
    p.tied = lambda hashes, **m: search(lambda g: tied(hashes={**hashes, c.i: sums(c.wb(c.i), [d * at(move, x) for d, x in zip(digit + [g], xs)])}, **m))
    return stands(r, claims=fix_w, tie=tie)


def same_sid(net):
    """Twelve runs stop at the lift and one stores, all on one list of nonces and one list for the engine's rounds. The pads of the lift repeat."""
    first, fixed = Run(net), [net.rng.bytes(32) for _ in range(5)]
    own = "own entry" not in net.drop      # where a party tests its entry, the coordinator lists the true ones
    lies = dict(nonces=lambda r: setattr(r, "nonces", fixed), entries=lambda r: own or setattr(r, "entries", fixed))
    bare = lambda r: [(r.hand[0]["lift"][x] + rest(r, x)) % P for x in range(NV)]      # v and the pad, where party 0 does not deal
    seen, r = [until(Run(net, after=first), "lift", bare, **lies) for _ in range(12)], Run(net, after=first)
    if not r.go(**lies):
        return False
    gaps = {x: [mid(bare(r)[x] - y[x], P) for y in seen] for x in range(NSK) if 0 not in [(x + u) % 5 for u in range(3)]}
    read = {x: (max(g) + min(g)) // 2 for x, g in gaps.items() if max(g) - min(g) == 2}
    return len(read) > 1 and all(r.v[x] == y for x, y in read.items())


def same_link(net):
    """Two runs on one list of nonces. The pad of the link from party 0 to party 1 repeats."""
    first, fixed = Run(net), [net.rng.bytes(32) for _ in range(5)]
    look = lambda r: (r.deal[0]["d"][1][0], [b - a for a, b in zip(r.ps[0].got["a", 1, 0], r.ps[0].b[1])])      # what is sent, and for the judge what lies under the pad
    got = [until(Run(net, after=first), "deal", look, nonces=lambda r: setattr(r, "nonces", fixed)) for _ in range(2)]
    return all(got) and all((x - y - u + w) % P == 0 for x, y, u, w in zip(got[0][0], got[1][0], got[0][1], got[1][1]))


def same_points(net):
    """One run stops after the deal and the next stores. If the points repeat, a corrupt receiver reads the change of each honest mask, so the change of v."""
    size = (5, 3, (1, 3))
    def look(r):
        sent = {d: next((c, [p - k for p, k in zip(r.deal[d]["points"][c], r.ps[c].veil(d, d))]) for c in r.bad if c in r.deal[d]["points"]) for d in r.good}
        scale_ = {d: inv(at(through([0] + [(d + u) % 5 + 1 for u in (1, 2)], [1, 0, 0]), c + 1)) for d, (c, _) in sent.items()}
        return [o + sum(y[x] * scale_[d] for d, (_, y) in sent.items()) for x, o in enumerate(opened_lift(r))]
    first = Run(net, size)
    before, r = until(first, "deal", look), Run(net, size, after=first)
    now = []
    return r.go(deal=lambda r: now.extend(look(r))) and from_gap([mid(a - b, Q) for a, b in zip(now, before)]) == r.v


def one_stream(net):
    """With no direction in the label one stream covers both messages of parties 0 and 1, field by field of one kind. It shows D of the grower 1, then all leaves, its rows and v."""
    def rows(r):
        c, mine = r.c, ("D", 1, r.c.i)
        to = lambda i: [x for x in c.sh if isinstance(x, tuple) and x[0] == "D" and x[1] == i]
        back = to(0)[to(1).index(mine)]
        stream = [a - b for a, b in zip(r.hand[1]["box"][back], given(r, 1)[back])]
        return rows_from(r, 1, [(r.hand[0]["box"][mine][t] - x + sum(given(r, j)[mine][t] for j in range(1, 5))) % P for t, x in enumerate(stream)]) == r.v
    return until(Run(net), "rows", rows)


def tied_masks(net, shape, gap):
    """For two honest dealers gap gives the value of each at the point of the other, place by place, less the like value of the other, or None. These gaps tie the masks of the lift, which leaves equations on v."""
    def deal(r):
        mine = {d: [x for x in range(NV) if d in r.c.dealers[x]] for d in r.good}
        place = {(d, x): n for n, (d, x) in enumerate((d, x) for d in r.good for x in mine[d])}
        at_ = {(d, c): [a - b for a, b in zip(r.deal[d]["points"][c], r.ps[c].veil(d, d))] if c in r.deal[d]["points"] else r.ps[c].point(d, d) for d in r.good for c in r.bad}
        base = lambda d, x, j: at(through([0] + [c + 1 for c in r.bad], [0] + [at_[d, c][x] for c in r.bad]), j + 1)      # the value of d at j is this, less w times the slope
        row = lambda terms, v, value: [terms.get(n, 0) for n in range(len(place))] + [int(x == v) for x in range(NV)] + [value]
        rows = [row({place[d, x]: 1 for d in r.good if (d, x) in place}, x, o) for x, o in enumerate(opened_lift(r))]
        for i, j in itertools.combinations(r.good, 2):
            rows += [row({place[i, x]: -slope(r, j), place[j, y]: slope(r, i)}, None, g - base(i, x, j) + base(j, y, i)) for x, y in zip(mine[i], mine[j]) if (g := gap(r, i, j, x, y)) is not None]
        left = reduce(rows, len(place))[1]
        return [v for v in ALL if all((dot(x[len(place):-1], v) - x[-1]) % Q == 0 for x in left)] == [r.v]
    return until(Run(net, shape), "deal", deal)


def both_covers(net):
    """Two of five: dealers two places apart send to each other, which needs N >= 2T. One stream covers both messages."""
    return tied_masks(net, TWO, lambda r, i, j, x, y: r.deal[i]["points"][j][x] - r.deal[j]["points"][i][y] if j in r.deal[i]["points"] and i in r.deal[j]["points"] else None)


def both_points(net):
    """Three of four: the dealers 0 and 2 have points at each other, which needs N <= 2T - 2. One stream gives both points."""
    return tied_masks(net, (4, 3, (1, 3)), lambda r, i, j, x, y: 0)


def near_class(w, mu, span):
    """All sums of three integers in given classes modulo P under the weights w."""
    a, b, c = ([x * (m + P * t) % Q for t in span] for x, m in zip(w, mu))
    return {(x + y + z) % Q for x in a for y in b for z in c}


def bare_m(net):
    """With no pad in M the sum of R at party 1 is one equation modulo Q on v and on three masks that are known modulo P."""
    def rows(r): r.mine = known_pad(r, 1, "M", 1, Q, "pad in M")[0]
    def tie(r):
        w = share_weights(r.c, 1)
        total = sum(at(r.polys[1], x) for x in spots(r.f)) - r.mine - dot(w, known(r, 1))
        table = near_class(r.c.chi, given(r, 1)["mu"], range(-30, 31))
        return [v for v in ALL if (total - slope(r, 1) * dot(w, v)) % Q in table] == [r.v]
    return until(Run(net), "tie", tie, rows=rows)


def split_toss(net):
    """With no echo at toss B party 0 gets other sums W. The pads in M cancel, and the total is one equation on v and the masks of parties 1 and 3."""
    r = Run(net)
    claimed = r.ps[0].claimed
    r.ps[0].claimed = lambda **m: claimed(**dict(m, w=[(m["w"][0] + 1) % Q] + m["w"][1:]))      # the coordinator changes this message
    def rows(r): r.mine = {j: known_pad(r, j, "M", 1, Q, "pad in M")[0] for j in r.good}
    def tie(r):
        ps, total, on = r.ps, 0, [0] * NV
        for j in r.good:
            w = share_weights(ps[j], j)      # weights are public once the pieces are open
            total += sum(at(r.polys[j], x) for x in spots(r.f)) - r.mine[j] - dot(w, known(r, j))
            on = [a + slope(r, j) * b for a, b in zip(on, w)]
        star = [mid(x - sum(ps[j].Y[l] for j in r.bad), Q) for l, x in enumerate(r.w)]      # the sums that step 8 showed
        table = near_class([b - a for a, b in zip(ps[0].chi, ps[1].chi)], [(a + b) % P for a, b in zip(given(r, 1)["mu"], given(r, 3)["mu"])], range(-42, 42))
        return [v for v in ALL if (total - dot(on, v) - sum(c * (s - dot(o, v)) for c, s, o in zip(ps[0].chi, star, r.c.om))) % Q in table] == [r.v]
    return until(r, "tie", tie, rows=rows)


def left_bits(chain, lanes, bits, prime=240 * 2 ** 13 * 8380417 + 1):
    """At the constants of Table 2: the bits of Q less the entropy of the masks Y of one party, where they are known modulo P and where they are not."""
    a = [1, 6]
    while len(a) < chain:
        a.append(7 * a[-1] - a[-2])
    width = 13.2 * math.sqrt(sum(x * x for x in a) * 2 * math.pi * math.e)
    return round(bits - lanes * math.log2(width / prime)), round(bits - lanes * math.log2(width))


# Limits, under all rules.
def misses(r, s): return [mid(sum(weight(j, s) * r.ps[j].share[x] for j in s) - r.v[x], Q) for x in range(NV)]
def sets(r, lacks=None): return [s for s in itertools.combinations(range(r.n), r.t) if lacks not in s]


def veto(net, form=LATE):
    """All parties are honest. The coordinator moves one entry of o at a place of tr: all store, and each set misses tr by this move."""
    r = Run(net, NONE, form, form)
    return r.go(lift=lambda r: r.o.__setitem__(NSK, (r.o[NSK] + 12345) % P)) and r.true() and all(misses(r, s)[NSK] == 12345 for s in sets(r))


def veto_in_sums(net, form=LATE):
    """The same with an error in each sum of step 3."""
    r, by = Run(net, NONE, form, form), res(5, Q, net.rng.bytes(16))
    def deal(r):
        for x, e in zip(r.totals, by):
            x[NSK] = (x[NSK] + e) % Q
    return r.go(deal=deal) and r.true() and all(misses(r, s)[NSK] == mid(sum(weight(j, s) * by[j] for j in s), Q) != 0 for s in sets(r))


def false_points(net, form=LATE):
    """One cheater deals false points at a place of tr. Each set that lacks it misses tr, by a value that the cheater knows."""
    r, x = Run(net, (5, 3, (4,)), form, form), NSK + 1
    by = dict(zip((2, 3), res(2, Q, net.rng.bytes(16))))
    r.c.bend["points"] = lambda m: {j: [(y + by[j] * (u == x)) % Q for u, y in enumerate(v)] for j, v in m.items()}
    return r.go() and r.true() and all(misses(r, s)[x] == mid(sum(weight(j, s) * by.get(j, 0) for j in s), Q) != 0 for s in sets(r, 4))


def stopped(net):
    """One cheater moves its part of the lift. All honest parties refuse at the sum of the check shares, which names nobody."""
    r = Run(net, (5, 3, (4,)))
    r.c.bend["lift"] = lambda x: [x[0] + 1] + x[1:]
    return not r.go() and not r.stored and net.refused == [(i, "store", "check zero") for i in r.good]


def one_stores(net):
    """One cheater tags its last opening toward party 0 only. Party 0 stores, later starts end there, and a run stores again after the drop."""
    r = Run(net, (5, 3, (4,)))
    r.go(last=lambda r: r.last.__setitem__(4, (r.last[4][0], {0: r.last[4][1][0]})))
    waits = not Run(net, (5, 3, (4,)), after=r).go() and net.refused[-1] == (0, "start", "no store")
    r.ps[0].host["stores"].clear()
    return r.stored == [0] and waits and Run(net, (5, 3, (4,)), after=r).go()


def recording(net, shape, j, keys=True):
    """The shares of the T - 1 cheaters, all messages and the pair keys of the honest party j. These open its points and covers. At N > T it has T values of each own polynomial among them, so its share follows."""
    r, box = Run(net, shape), {}
    def deal(r):
        p = Member(net, j, r.n, r.t, r.ps[j].keys if keys else {i: k if i in r.bad else bytes(32) for i, k in r.ps[j].keys.items()}, True)
        p.dg, p.dealers = r.c.dg, r.c.dealers
        sent = r.deal[j]["points"]
        mine = {i: [a - b for a, b in zip(sent[i], p.veil(i, j))] if i in sent else p.point(i, j) for i in p.others}
        got = [[a - b for a, b in zip(r.deal[i]["points"][j], p.veil(i, i))] if j in r.deal[i]["points"] else p.point(i, i) for i in p.others]
        use = list(mine)[:r.t]
        box["share"] = [r.c.o[x] + at(through([i + 1 for i in use], [mine[i][x] for i in use]), j + 1) + sum(y[x] for y in got) for x in range(NV)]
    return r.go(deal=deal) and from_share(r, j, box["share"]) == r.v


E = " (engine's shares)"
TABLE = [("task", "a form from the message has no lane", [no_lanes]), ("no store, no store at the write", "a second store stands", [twice]),
         ("one run, no store at the write", "two runs side by side both store", [side_by_side]),
         ("one run", "two open runs store at two parties, one each", [split_runs]), ("no store", "a later run stores at other parties, with no drop", [later_store]),
         ("own nonce", "replayed nonces repeat the pad of a link, which shows the gap of two lists d and no choice", [same_link]),
         ("own nonce, own entry", "replayed lists of nonces and of the engine's rounds repeat the pads, which shows entries of sk" + E, [same_sid]),
         ("digest in points", "points that repeat show v after one stopped run", [same_points]), ("direction", "one stream under both messages of a pair in step 1 shows D, then v" + E, [one_stream]),
         ("direction", "one stream under both messages of a pair in step 3, at two of five, shows v", [both_covers]), ("direction in points", "one stream for both points of a pair, at three of four, shows v", [both_points]),
         ("depth", "trees of depth 0", [flat_trees]), ("one secret each, own secret", "a list of secrets without the own one", [short_toss]),
         ("own secret, commitments", "another piece at the own place", [other_piece]), ("tag", "flipped bits on a link of two honest parties give a bit of a digit, and all store", [spoiled_side]),
         ("pad in M", "a bare sum of R picks v among all 6,561" + E, [bare_m]), ("echo", "two tosses pick v among all 6,561" + E, [split_toss]), ("cover", "bare hand-over shows the choices" + E, [covers]),
         ("hand pad", "a bare share of a product shows D, then v" + E, [bare_product]), ("fresh K", "one K for four transfers shows D, then v", [same_k]), ("dealers", "named dealers are all corrupt", [named_dealers]),
         ("mask", "a lift with no mask shows v", [no_mask]), ("lift pad", "a bare share of a party that does not deal shows a value" + E, [lift_pad]), ("deal cover", "bare points show a value", [deal_shows]),
         ("place of a row", "one residue under all rows shows v", [same_label]), ("domain, session in labels", "one residue in the set-up and in a session shows three entries of sk", [in_session]),
         ("session in labels", "one residue in two sessions shows the gap of their masks", [two_sessions]),
         ("verifier in seeded tags", "one seeded stream toward two verifiers shows v", [two_verifiers]), ("column in seeded tags", "one seeded residue under all columns shows v", [two_columns]),
         ("row in seeded tags", "one seeded residue under all rows shows six entries of v", [two_rows]),
         ("toss late", "masks fitted to known weights", [early_toss]), ("commitments", "a secret chosen last, by a search over tosses", [ground_toss]),
         ("row test", "a row that is no word of the code", [fraction_row]), ("row mask", "the opened row shows seven values", [row_shows]), ("claim pad", "a bare claim shows sums modulo 3", [claim_shows]),
         ("bound", "an offset by P", [multiple_of_p]), ("degree", "points of a higher degree, also for a chosen uniform offset in one set", [no_word, offset_for_set]), ("columns", "a false polynomial", [false_r]), ("own place", "the own polynomial replaced", [other_place]),
         ("counts", "a longer polynomial", [short_count]), ("sum", "false claims, for an offset of 5 and for uniform offsets on all of sk", [false_sum, any_offset]),
         ("check zero", "an error in the lift", [lift_error, late_error]), ("check opens", "openings of check shares that two or four cheaters search last", [late_share, four_lists]),
         ("order", "a second answer at the tie, on a commitment chosen after the honest share opened", [tied_twice]),
         ("order", "answers on new tosses under the same Y, M_0 or M show v", [claims_again, rows_again, ties_again]),
         ("refusal closes", "a refused step takes another message, and three digits are found one by one", [tries]),
         ("check pad, echo", "commitments of the coordinator at one or two honest places" + E, swaps[:2]),
         ("fresh bytes", "equal bytes under eight tosses, or beside other values of the engine, show v", [copies, other_values]),
         ("erasure", "a kept D, or the kept masks of the one honest dealer, show v", [kept_d, kept_w])]
IDLE = [("tag", "tags on links, for a changed d (the run ends)", [alter_d]), ("tree check", "the check of trees (the row test refuses)", [bad_tree]),
        ("check pad", "the pads on check shares alone", [lift_error] + swaps), ("echo", "the echoes alone, for a commitment of the coordinator", swaps),
        ("own nonce", "the own nonce alone, on the pads of the lift (the digest of the pass is new)", [same_sid]), ("own entry", "the own entry in the engine's lists alone", [same_sid]),
        ("own secret", "the own secret at its place alone (the count or the commitment refuses)", [short_toss, other_piece]),
        ("no store", "the test at the start alone, for a second store at one party", [twice]), ("one run", "the one open run alone, for a second store at one party", [side_by_side]),
        ("no store at the write", "the test at the write alone", [twice, side_by_side, split_runs, later_store]),
        ("column in labels", "the column in labels of leaves (roots are fresh)", [same_column]), ("direction in labels", "the direction in labels of leaves (roots are fresh)", [both_ways]),
        ("domain", "the domain in labels alone, between a set-up and a session (its sid is new)", [in_session]), ("session in labels", "the session in labels alone, between a set-up and a session", [in_session])]

if __name__ == "__main__":
    fails = []
    check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    controls(check, TABLE, IDLE, [honest, honest_late, honest_four, honest_seeded, honest_two])
    net = Net(0, ["check opens"])
    check("the search of two cheaters works, after %d openings, where 10,240 are expected; four cheaters take 2,048" % (late_share(net) and net.openings), 2 ** 13 < net.openings < 2 ** 15)
    bits = 3 * math.log2(240 * 2 ** 13 * 8380417 + 1)      # a check share has three residues in 17 bytes, so one opening in 2^(136 - bits) has the form
    print("estimate at the real size, by the birthday counts for 2 and for 16 lists: 2^%.0f and 2^%.0f openings" % (1 + bits / 2 + 136 - bits, 4 + bits / 5 + 136 - bits))
    print("bits of Q less the entropy of one party's masks Y at Table 2, known modulo P or not known: late form %d or %d, main form %d or %d" % (*left_bits(18, 12, 132), *left_bits(21, 50, 160)))
    check("a limit of the late form: the coordinator alone spoils tr, and all store", veto(Net(0)))
    check("a limit of the late form: the same by errors in the sums of step 3", veto_in_sums(Net(0)))
    check("a limit of the late form: a dealer of false points spoils tr in each set that lacks it, and all store", false_points(Net(0)))
    nets = [Net(0) for _ in range(3)]
    refused = [not play(n, FORM) and ", ".join(sorted({x[2] for x in n.refused})) for n, play in zip(nets, (veto, veto_in_sums, false_points))]
    check("control, the main form refuses these three moves, at %s; %s; %s" % tuple(refused), refused == ["check zero", "bound", "bound"])
    check("a limit: one cheater stops a run, and the refusal names nobody", stopped(Net(0)))
    check("a limit: one cheater lets a single party store, and no run passes until this store is dropped", one_stores(Net(0)))
    check("a limit: two stores of five, a recording and the pair keys of one honest party show v, for each honest party", all(recording(Net(j), FIVE, j) for j in (0, 1, 3)))
    check("control, the same with the keys of cheaters only fails", not any(recording(Net(j), FIVE, j, False) for j in (0, 1, 3)))
    sys.exit(1 if fails else 0)
