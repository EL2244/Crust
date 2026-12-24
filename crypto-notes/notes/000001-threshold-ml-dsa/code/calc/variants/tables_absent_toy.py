"""A toy of Frazil for large groups with absent holders (proofs/tables-large-absent.md), under a stock verifier.

Run:  python3 tables_absent_toy.py          (about five minutes; --small leaves out the runs among 100)

Part 1 runs the engine on real dealings among a set L. Part 2 signs at full size through absences, repairs and refreshes.
Part 3 plays moves under all rules and with one rule dropped. This toy has no admission of runs and no test on the size of the old batch, so "own runs"
and "panel" each stand for both tests of their part of Table 1. Under "erasure" and "birth" no step changes: the reader is given the keys that would stay or show.
"""
import sys
from itertools import combinations

import _absent_engine as AE
from _absent_refresh import *

BIG = "--small" not in sys.argv
print("1. The engine on a set L: parties that pass, and whether x and u are true")
for N, f, L, k, values, public in ((7, 2, range(7), 2, 0, 0), (7, 2, (0, 2, 3, 5, 6), 1, 1, 0), (7, 2, (1, 2, 3, 4, 6), 1, 1, 1), (4, 1, (0, 2, 3), 1, 1, 0), (10, 2, range(9), 3, 0, 0), (10, 2, range(1, 8), 2, 1, 1),
                                   (13, 3, range(13), 4, 0, 0), (13, 3, range(2, 11), 2, 0, 0), (13, 3, range(0, 13, 2), 1, 1, 1)) + ((100, 33, range(33, 100), 1, 1, 1),) * BIG:
    x = AE.batch(N, f, list(L), k, 1, values, public)[:2]
    check("%d of %d prepare, f = %d, %d slots, gates by %s, %s: %s" % (len(L), N, f, k, "values" if values else "elements", "public lifts" if public else "lifts in points", x), x == (len(L), "true") and not AE.STRIPPED)
L7, gR = [0, 1, 3, 4, 6, 7, 9], AE.place("R", (0, 1, 3, 4, 6, 7, 9), 2, 2)
bump = lambda at, by=1: lambda x, *_: (x + by * (np.arange(x.size) == at).reshape(x.shape)) % 2 ** 17
moved = lambda *at: lambda x: (x + gR.poly(np.isin(np.arange(16), at)[None].astype(I), np.zeros((1, 16), I))) % 2 ** 17
seven = lambda move, drop=(), public=0: AE.batch(10, 2, L7, 2, 2, public, public, drop, move)[:2]
for what, move, public in (("a false sum of the load", {"sum load 0": bump(1)}, 0), ("a false point on the load", {"load 1": bump(40)}, 0), ("a false x", {"sum x": bump(3)}, 0), ("a false u", {"sum u": bump(5)}, 0),
                           ("a false bit of a lift", {"sum bits l0": lambda x: x ^ (np.arange(8) == 2)}, 0), ("the same, public", {"sum bits l0": lambda x: x ^ (np.arange(8) == 2)}, 1),
                           ("a false square", {"sum square l0": bump(2, 2)}, 0), ("the same, public", {"sum square l0": bump(2, 2)}, 1), ("an odd square, public", {"sum square l0": bump(2)}, 1)):
    x = seven(move, (), public)
    check("seven of ten, %s: %s" % (what, x), x[0] == 0)

print("2. Signatures under one key: signatures, lists, tests, responses and faults, and whether all stored points hold the key")
most = lambda M, f: (M - 2 * f + 1) // 2
low = lambda M, f: 2 ** int(log2(most(M, f)))


def phase(g, what, L, n, turns=False):
    L = sorted(L)
    if turns: g.make_turns(L, low(len(L), g.f))
    g.prepare(L, most(len(L), g.f))
    x = g.sign(n, max(g.chain, 1))
    TOTAL[:] += x
    check("%s: %d prepare on %d slots, turns on %d: %s, %s" % (what, len(L), g.k, g.turns.kz, x.tolist(), g.holds()), x[0] == n and not x[4] and g.holds() and not g.bare)


TOTAL = np.zeros(5, I)
for N, f, T, w, lanes, chain, n in ((7, 2, 5, 5, 3, 0, 5), (7, 2, 5, 8, 4, 3, 4), (25, 8, 17, 5, 3, 0, 4), (25, 8, 17, 5, 3, 3, 3)):
    print("   %d of %d, points of %d bits%s" % (T, N, w, ", chains of three" * bool(chain)))
    g, every = Committee(N, f, T, w, lanes, most(N, f), N + chain, chain=chain), list(range(N))
    phase(g, "all", every, n, True)
    phase(g, "one away", every[1:], n)
    phase(g, "f away", every[:N - f], n)
    g.reseat(2)
    g.repair([j for j in every if j != 2][:2 * f + 1], [2])
    phase(g, "a new machine at seat 2, repaired", every[:N - 1], n, True)
    g.reseat(0)
    g.refresh(every[1:2 * f + 2], every[:2 * f + 2])
    phase(g, "refreshed beside absent holders, with a newcomer at seat 0", every[:2 * f + 2], n, True)
    g.repair(every[:2 * f + 1], every[2 * f + 2:])
    phase(g, "the absent holders repaired", every, n, True)
if BIG:
    print("   67 of 100")
    g, every = Committee(100, 33, 67, 8, 4, 17, 5), list(range(100))
    g.make_turns(every, 16)
    phase(g, "33 away", every[33:], 2)
    g.refresh(every[33:], every[33:])
    phase(g, "refreshed beside 33 absent holders", every[33:], 1, True)
    g.repair(every[33:], every[:33])
    phase(g, "the 33 repaired", every, 2, True)
print("   in all: %d signatures, %d lists, %d tests, %d responses, %d faults" % tuple(TOTAL))

print("3. Moves: under all rules, and with one rule dropped")
for rule, what, move in (("row of load 0", "a false sum", {"sum load 0": bump(1)}), ("domain of the load", "a coefficient above the shape wraps round", {"load 0": moved(7, 15)}),
                         ("domain of the load", "slots that differ", {"load 0": moved(8)}), ("domain of x", "a coefficient above the shape", {"x": moved(6)})):
    x = seven(move), seven(move, (rule,))
    check("%s, %s: %s and %s" % (rule, what, *x), x[0][0] == 0 and x[1] == (7, "false"))
x = seven({"sum square l0": bump(2, 2)}, (), 1), seven({"sum square l0": bump(2, 2)}, ("row of the square",), 1)
check("row of a public square: %s and %s" % x, x[0][0] == 0 and x[1] == (7, "false"))
kept = [AE.batch(10, 2, list(range(9)), k, 3)[2] for k in (2, 1)]
x = [AE.batch(10, 2, list(range(1, 8)), 2, 4, carried=c)[:2] for c in kept]
check("a kept load is read on its own slots only: from two slots %s, from one %s" % tuple(x), x == [(7, "true"), (7, "false")])
x = AE.batch(10, 2, L7, 2, 2, panel=3)[:2], AE.batch(10, 2, L7[:6], 2, 2)[:2]
check("controls on honest runs: a panel of f + 1 for the load %s; two slots among six with f = 2 %s" % x, x[0][0] == x[1][0] == 0)


def last_list():
    """A false sum of the load. Preparers 2 and 3 cheat: they put their points of the last list on the polynomial through honest points 0 and 1 and the value that passes."""
    e = {}
    def bend(x, g, r): return np.concatenate([x[:, :2], AE.mm(np.c_[-e[r] % g.R.mod, x[:, 0], x[:, 1]], g.through(1, (0, 1)), g.R.mod).reshape(x.shape)[:, 2:4], x[:, 4:]], 1)
    return {"sum load 0": bump(1), "blind": lambda v, r, a: e.setdefault(r, v), "bend last": bend}


x = [AE.batch(7, 2, list(range(M)), k, 1, 1, 0, (), last_list())[:2] for M, k in ((4, 1), (5, 1), (5, 2))] + [AE.batch(7, 2, list(range(5)), 2, 1, 1)[:2]]
check("M > 2f' with f = 2, a false load and a bent last list: one slot among four %s, among five %s; two slots among five %s, and with no move %s" % tuple(x), x[0] == (4, "false") and x[1][0] == x[2][0] == x[3][0] == 0)
x = [(AE.batch(7, 2, [0, 2, 3, 5, 6], 1, 1, 1, 0, d)[:2], len(AE.STRIPPED)) for d in ((), ("wire in a pad",))]
check("the wire in the label of a pad: sums under which two messages differ by their bare terms: %d and %d" % (x[0][1], x[1][1]), x[0] == ((5, "true"), 0) and x[1][1] > 0)

C, S5 = [1, 2], [0, 1, 2, 3, 4]


def small(seed, *drop):
    g = Committee(7, 2, 5, 5, 3, 2, seed, drop, key=1 + seed % 3)
    g.make_turns(list(range(7)), 2)
    g.prepare(list(range(7)), 2)
    return g


move = lambda g, kind, **adv: g.run(b"%d" % next(IDS), S5, [(g.attempt(), g.kit(kind))], dict(adv, cheats=C))
opens = lambda x: bool(x.z) and not x.tested[-1]
down = lambda g: g.R.one * U(-40 * 2 ** 57 % 2 ** 64)
bent = lambda g: lambda P, j, log: P + np.array([mul(x, down(g), g.R.taps) for x in g.wt([-1, j, (j + 1) % 5], [-1, 0, 1], True)[:, 0]])[:, None]


def oracle(g):
    """Holders 5 and 6 were absent, and still hold the items. One is given a true guess of the new value, and one a false guess."""
    x, S, out = move(g, ""), [1, 2, 3, 5, 6], []
    for j, gap in ((5, 0), (6, 1)):
        st = g.step1(j, S, b"again", x.pos, x.pos[0][0].coin, g.turns)
        g.step2(st, next(v for v in (raw(g.B, "star", i) for i in count()) if g.pick(st, v, 0) is not None))
        pts = g.number(*x.pos[0], *st.picks[0][3:])[1]
        value = apply(g.wt(S5[:3], [-1], True), np.array([pts[l] for l in S5[:3]])[:, None], g.R.taps)[0, 0] + U(gap << 47)
        g.test(st, 0 * st.xi, np.array([value] + [pts[l] for l in C])[:, None])
        out.append(g.release(st, 1) is not None)
    return out == [True, False]


def from_points(g, pts, shift=0): return (centre(g.wt(list(pts), [-1], False)[0] @ np.array(list(pts.values())) + shift, q) == g.K.s[:1280]).all()


def reads(g, O, how):
    """Old places 0 and 1 were read before, and new places 2 and 3 are read after. The reader takes off all pads that it knows."""
    g.log = None
    try: g.refresh(O, list(range(7)), dict(runs=1) if how == "swap" else None)
    except Stopped: pass
    if not (x := g.log): return False
    old, new, n = [0, 1] + [2, 3] * ("erasure" in g.drop), [2, 3] + [0, 1] * (x.new is x.old), g.size()
    def bare(j):
        t = x.m[j]
        for keys, known, rule in ((x.old, old, "old pads"), (x.new, new, "new pads")):
            if rule not in g.drop: t = g.plus(t, g.pads(j, O if j in known else known, [keys], n, *x.label), -1)
        return t[2]
    over = lambda j: bare(j) * pow(int(x.w[j][1]), -1, q) % q
    if how == "mask": return from_points(g, {0: (x.store[0][2] - over(0)) % q, 2: x.rho[2][2], 3: x.rho[3][2]}, x.true[2])
    if how == "swap": return from_points(g, {0: (x.store[0][2] - over(0)) % q, 1: (x.store[1][2] - over(1)) % q, 2: x.rho[2][2]}, x.true[2])
    if how == "key": return from_points(g, {0: x.store[0][2], 1: x.store[1][2], 2: (over(2) + x.rho[2][2]) % q})
    wt, both = g.wt([-1, 2, 3], [0, 1], False), sum(x.w[j][1] * x.store[j][2] - bare(j) for j in (0, 1)) % q      # the sum of two weighted points of the mask
    rest = (both - sum(x.w[j][1] * (wt[j, 1] * x.rho[2][2] % q + wt[j, 2] * x.rho[3][2] % q) % q for j in (0, 1))) % q
    return (centre(rest * pow(int(sum(x.w[j][1] * wt[j, 0] for j in (0, 1)) % q), -1, q) + x.true[2], q) == g.K.s[:1280]).all()


def false_key(g, adv):
    """All pass, and the new points hold another key."""
    try: g.refresh(S5, list(range(7)), adv)
    except Stopped: return False
    return not g.holds()


def planted(g, adv=(), newcomers=True):
    """Old place 0 was read early and holds a false point. Corrupt newcomers at seats 5 and 6 know two points of the blind, and so the offset of Blind."""
    gap, (wr, wq) = g.draw(g.size(), "gap"), (g.wt([-1, 5, 6], [0], r)[0] for r in (True, False))
    g.store[0] = g.plus(g.store[0], gap)
    if not newcomers: return false_key(g, {})
    g.reseat(5), g.reseat(6)
    shift = lambda v: g.plus(g.plus(v, g.times(*g.log.w[0], gap), -1), g.times(*g.log.w[0], g.times(wr[0], wq[0], gap)))
    known = lambda log: g.plus(*(g.times(wr[i], wq[i], log.beta[4 + i]) for i in (1, 2)))
    return false_key(g, dict(adv, shift=shift, e=lambda v, al, log: g.plus(v, g.times(*log.w[0], g.product(known(log), g.sum(al, gap))), -1)))


def forged(g):
    def F0(v, to, pts, mac):
        base = [0, 1, 2] if to == 0 else [1, 2, 3]
        seen = g.line({j: pts[j] for j in base}, S5 + [-1])
        return seen, {j: m ^ mac(g.log.old, j, pts[j]) ^ mac(g.log.old, j, seen[j]) if 0 in (j, to) else m for j, m in v[1].items()}
    return planted(g, dict(F0=F0))


def born(g):
    """The new place of bridge 4 was read before its old place was born, so its new keys are known. A false slice moves its point of the blind by 1."""
    n = g.size()
    def slices(v):
        if len(v[4][0]) > n[0]:
            v[4][0][n[0], 0] += U(1); v[4][1][n[1], 0] += U(1); v[4][2][n[2]] += 1
        return v
    def form(v, to, pts, mac):
        if "birth" not in g.drop: return v
        seen = g.line({j: pts[j] for j in (4, 0, 1)}, list(range(7)) + [-1]) if to == 4 else v[0]
        return seen, {j: mac(g.log.new, j, seen[j]) if 4 in (j, to) else m for j, m in v[1].items()}
    try: g.refresh(S5, list(range(7)), dict(slices=slices, form=form))
    except Stopped: pass
    x = g.log
    if not hasattr(x, "e"): return False
    W = g.sum(x.al, g.plus(g.plus(x.store[4], x.rho[4], -1), x.shift, -1))
    return g.same(g.plus(x.e, g.value(x.mu)), g.times(*x.w[4], W)) and W[2].any()


def spare(g):
    """One ordinary release on turns with one slot. The value of its polynomial at the second slot is read as that of the mask."""
    g.make_turns(list(range(7)), 1)
    g.prepare(list(range(7)), 2)
    x = move(g, "p")
    a, c = x.pos[0][0], x.st[0].picks[0][3]
    Z = g.wt(S5, [-1, -2], False) @ np.array([x.Z[j] for j in S5]) % q
    mu = g.wt([-2] + C, [-1], False)[0] @ np.r_[Z[1:], a.pmu[C]] % q
    return ((Z[0] - mu - times(c, g.K.s[:1280])) % q == 0).all()


def unblind(g):
    gap = g.draw(g.size(), "gap")
    return false_key(g, dict(shift=lambda v: g.plus(v, gap), e=lambda v, al, log: g.plus(v, g.sum(al, gap))))


def false_point(g, O, adv):
    g.reseat(6)
    try: g.repair(O, [6], adv)
    except Stopped: return False
    return not g.holds()


def kernel(g):
    def V(v, d):
        a = g.alpha(g.size(), H("repair", d))[2]
        v[6][2][:12] = (v[6][2][:12] + np.r_[solve(a[:11].T % q, -a[11] % q)[:, 0], 1]) % q
        return v
    return false_point(g, S5, dict(V=V))


def through(g):
    """Cheaters 0 and 1 bend the list through two honest senders."""
    O, gap = S5[:4 if "listers" in g.drop else 5], g.draw(g.size(), "gap")
    def W(v, to, pts, mac, al, given):
        wr, wq = (g.wt([6, 2, 3], O + [6], r)[:, 0] for r in (True, False))
        seen = {j: g.plus(v[0][j], g.times(a, b, g.sum(al, gap))) for j, a, b in zip(O + [6], wr, wq)}
        return seen, {j: mac(g.pair, j, seen[j]) if j < 2 else m for j, m in v[1].items()}
    return false_point(g, O, dict(V=lambda v, d: {6: g.plus(v[6], gap)}, W=W))


for rule, what, play in (
        ("own point", "a refused response opens on a false number", lambda g: opens(move(g, "r", P=lambda P, j, log: np.r_[P[:1] + down(g), P[1:]]))),
        ("P in d3", "lists bent through each signer's point open a refused response", lambda g: opens(move(g, "r", P=bent(g)))),
        ("showing", "an absent holder tells a true guess of the number from a false one", oracle),
        ("coin", "with no blind on the coin a response leaves on a false coin", lambda g: move(g, "p", coin=lambda v: [v[0] ^ B8(1)] * 5).z),
        ("late weights", "a repaired holder stores a false point", kernel),
        ("listers", "2f senders: a repaired holder stores a false point", through),
        ("new pads", "old pads only: two early and two late reads give s_1", lambda g: reads(g, S5, "mask")),
        ("old pads", "new pads only: the same", lambda g: reads(g, S5, "key")),
        ("panel", "a panel of 2f: the same", lambda g: reads(g, S5[:4], "sum")),
        ("erasure", "old pair keys stay: the same", lambda g: reads(g, S5, "key")),
        ("F0", "beside two corrupt newcomers a false stored point moves the key, and all pass", planted),
        ("both MACs", "F0 under old keys only: the same", forged),
        ("blind", "a false shift passes", unblind),
        ("own runs", "the old run in both lists: two early reads and one late read give s_1", lambda g: reads(g, S5, "swap")),
        ("birth", "a new place that is older than its old place: a failed run shows a weighted sum of the old points", born),
        ("low turns", "turns of a higher degree than the mask: one release shows c s_1", spare),
        ("last block", "a mask off the domain of the last block: the load opens coefficient 255 of the key", lambda g: (g.make_attempts(), g.bare)[1])):
    n = [sum(bool(play(small(10 * i + len(d), *d))) for i in range(1, 4)) for d in ((), (rule,))]
    check(f"{rule}: {what}: {n[0]} and {n[1]} of 3", n == [0, 3])
n = sum(reads(small(60 + i), S5, how) for i, how in enumerate(("mask", "key", "sum")))
check("with a panel of 2f + 1 and both pads, %d of the three readings give s_1" % n, n == 0)


def fixed(N, f, O, old, new, pads):
    """Whether points, messages of Shift and known pads fix the value: unknowns are both polynomials and the hidden pads."""
    wt, hidden = qweights([j + 1 for j in O], [0])[0], [(j, l, t) for t, known in enumerate((old, new)) if pads[t] for j, l in combinations(O, 2) if j not in known and l not in known]
    power = lambda j: [pow(j + 1, e, q) for e in range(f + 1)]
    rows = [power(j) + [0] * (f + 1 + len(hidden)) for j in old] + [[0] * (f + 1) + power(j) + [0] * len(hidden) for j in new]
    rows += [[x * int(w) % q for x in power(j)] + [-x * int(w) % q for x in power(j)] + [(a == j) - (b == j) for a, b, _ in hidden] for j, w in zip(O, wt)]
    rank = lambda m: len(AE.echelon(np.array(m), q, range(len(m[0])))[1])
    return rank(rows) == rank(rows + [[1] + [0] * (len(rows[0]) - 1)])


sets = list(combinations(range(7), 2))
n = [sum(fixed(7, 2, O, a, b, p) for a in sets for b in sets) for O, p in ((S5, (1, 1)), (S5, (1, 0)), (S5, (0, 1)), (S5[:4], (1, 1)))]
check("by ranks, over 441 pairs of an old and a new set among seven, Shift fixes the key for %d, with old pads only for %d, with new pads only for %d, and with a panel of four for %d" % tuple(n), n[0] == 0 and all(n[1:]))

print("   with no F0 and no corrupt newcomer, a false stored point passed in %d of 3 runs" % sum(planted(small(90 + i, "F0"), (), False) for i in range(3)))
n = sum(bool(move(small(70 + i, "showing"), "p", coin=lambda v: [v[0] ^ B8(1)] * 5).z) for i in range(3))
print("   with no showing, a false coin gave %d responses in 3 lists" % n)
n = 0
for i in range(3):
    g = small(80 + i, "turns in d1")
    one = g.turns
    g.make_turns(list(range(7)), 2)
    x = move(g, "p", turns=lambda v: v[:4] + [one])
    a, c = x.pos[0][0], x.st[0].picks[0][3]
    z, g.use = (a.Y[:1280] + times(c, g.K.s[:1280]) - a.e) % q, one
    n += (x.Z[4] == g.wt([-1, -2] + C, [4], False)[0] @ np.r_[z.reshape(-1, 2).T, g.number(a, x.pos[0][1], *x.st[0].picks[0][3:])[2][C]] % q).all()
print("   with no set of turns in d_1 and one signer on another set, its points followed from the response and the points of C in %d of 3 lists" % n)
sys.exit(1 if bad else 0)
