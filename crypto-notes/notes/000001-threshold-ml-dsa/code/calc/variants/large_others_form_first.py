"""The order of profile (F') in proofs/large-others-adaptive.md (Table B, rows B4 to B14) on the small engine of large_adaptive_exact.py.

Run:  python3 large_others_form_first.py        (about two minutes)

Values are affine forms in all streams, modulo 11, on two slots, among five parties with one fall and seven with two.
Real: dealing, slices with false points, the list of the test, the sums of coins and of opened values, the lists of the link, rows, one level and Open.
Ideal: pads show a sum when it closes, an echo asks that all honest parties have sent the round before and has no words, coins expand by a table,
weights of the test and of rows are drawn apart from 0, the level reads the point 10, and the check ends with a pass if its last error is 0.
In parts 1 and 2 the test passes if all tested wires fit among the honest parties. In part 3 it reads the listed points.
One field serves bits, residues and the test, so the integer claims of the link are plain rows, and one product stands for a tree.
Parts 1 and 2 compare views, with one factor of each product fixed. Part 3 plays an adversary that picks its victims late.
"""
import random
import sys
from itertools import combinations, product

import numpy as np

import large_adaptive_exact as E
import large_others_exact as O
from large_adaptive_exact import NEVER, P, bad, check, image, lag, syndrome

E.NV = O.NV = NV = 1300
More = O.More


def hides_given(s, target, extra):
    keep = list(s.fixed); s.fixed += extra; r = s.hides(target); s.fixed = keep; return r


def ending(s, X, Y, w, cover, star, J, r):
    """One level in round r, the echo, Open, Blind and the last list. Gives the state and the last error on the system of J."""
    L, one, val = s.L, s.const(1), lambda x, t: s.slots(x, J, s.d)[t]
    ext = lambda U, at: np.tensordot(lag(range(len(U)), at, P), U, 1) % P
    n, kept = len(X), []
    for m in range(1, 2 * n - 1):
        mk, slot = w["m%d" % ((m - 1) // 2)], (m - 1) % 2
        e = s.padded((s.ev(ext(Y, m))[..., None] * np.einsum("sj,sljv->ljv", L, ext(X, m)) - L[slot][:, None] * mk) % P, r)
        kept.append(np.array([mk * (slot == t) + (t == 0) * (e + (m == 1) * s.lie.get("level", 0) * one) for t in (0, 1)]) % P)
    X, Y, Z = ext(X, 10), ext(Y, 10), np.tensordot(lag(range(2 * n - 1), 10, P), np.array([-sum(kept[:n - 1])] + kept), 1) % P
    if not s.all_in(r, r + 1): return "stops", None
    yy = (L @ (s.elements((Y - cover[0][0]) % P, r + 1) + cover[1][0]) + np.outer(s.lie.get("open", [0, 0]), one)) % P
    if not s.all_in(r + 1, r + 2): return "stops", None
    D = sum(s.ev(val(Y, t)) * val(X[t], t) - val(Z[t], t) for t in (0, 1)) % P
    true = s.ev(D) == 0 and all(s.ev(val(Y, t) - yy[t]) == 0 for t in (0, 1))
    if all(s.ever(j, r + 2) for j in range(s.M)): s.view.append((s.var() * (not true) - val(star, 0)) % P)
    s.elements(star, r + 3)
    return "true" if true else "false", D


def first(s):
    """A batch that carries a wire (y in this function) and ties its slot 1 to the numbers of f + 1 dealers. The sources of the program and slot 1 of y are given away."""
    M, f, L, one = s.M, s.f, s.L, s.const(1)
    v = [s.var(), s.var()]
    y, sel = s.dealt(v), np.array([(1 - x) % P for x in s.pts])
    pk = s.draw("packed") + s.draw("packed") + (s.draw("packed") if M - f < 5 else [])
    sg, bd, zs = s.draw("single"), s.draw("bundle")[0], s.draw("zero")
    w = {n: s.hand(n, a[0], c[0]) for n, (a, c) in zip(["x", "r", "x0", "y0", "m0", "m1", "m2", "m3"], pk)}
    by = s.hand("by", pk[8][0][0], pk[8][1][0], tested=False)
    star, o1, o2 = (s.hand(n, sg[i][0][0], sg[i][1][0], single=True) for i, n in enumerate(("star", "o1", "o2")))
    dealers = list(range(M - f - 1, M))
    cols, mask = [s.deal("packed", p) for p in dealers], s.deal("packed", dealers[0])
    xi = s.hand("xi", sum(c[0] for c in cols) % P, sum(c[1] for c in cols) % P)
    numbers = []
    for p, c in list(zip(dealers, cols))[1:]:
        d = s.deal("packed", p)
        numbers.append(s.hand("n", d[0], d[1], s.listed((L @ (c[2] - d[2])) % P, p, 1)))
    own = {(p, n): s.deal("packed", p) for p in dealers for n in ("nu", "k")}
    own.update({(dealers[0], n): s.deal("packed", dealers[0]) for n in ("A", "B", "c")})
    held = {k: s.hand("u" if k[1] == "k" else "own", d[0], d[1]) for k, d in own.items()}      # masks of the link take their slices in Deal
    msg = s.elements((s.ev(w["r"])[..., None] * w["x"] - bd[0][1]) % P, 2)
    g = s.hand("g", bd[0][0], bd[1][0], (L @ (msg + bd[1][1]) + np.outer(s.lie.get("sum g", [0, 0]), one)) % P)
    for x in (w["r"], w["y0"], w["x"], g, xi, *numbers): s.fix(x)
    s.fixed += [v[0]] + [x for c in cols for x in c[2]] + [x for p in dealers for x in own[p, "nu"][2]]
    out = dict(other=[v[1]], state="stops", c1=None, c2=None, D=None)
    if not s.all_in(2, 3): return out
    shown = (L @ (s.elements((y * sel[:, None] - xi - zs[0][0][0]) % P, 3) + zs[0][1][0]) + s.lie.get("sum u", 0) * one) % P
    mine = {dealers[0]: (L @ cols[0][2] + shown) % P}; mine.update({p: L @ c[2] % P for p, c in list(zip(dealers, cols))[1:]})
    V = s.hand("u", mask[0], mask[1], s.listed((mine[dealers[0]] - L @ mask[2]) % P, dealers[0], 4))
    s.fix(V)
    wires = dict(zip(dealers, [V] + numbers))
    if not s.all_in(5, 6): return out          # notes in round 5, their echo
    s.elements((by * ("by" not in s.drop) + sum(s.rnd.randrange(1, P) * x for x in s.tested)) % P, 6)
    J = s.honest(7)
    if not (s.all_in(6, 7) and s.fits(J)): return out
    val = lambda x, t, deg=s.d: s.slots(x, J, deg)[t]
    rest = lambda z, but: [pt for x in s.tested for pt in x[0] if not (x is z or x is but or np.array_equal(x, z * np.array(s.pts)[:, None] % P))]
    coin = lambda z: [hides_given(s, [val(z, 0, f)], extra) for extra in (rest(z, None), rest(z, w["x0"]), [])]      # given all other tested wires; all but x0; none
    out["c1"] = coin(o1)
    e1 = s.padded(L[0][:, None] * o1 % P, 7) + s.lie.get("coin", 0) * one
    lam = random.Random(int(s.ev(e1))).randrange(1, P)
    note, kw = {}, {}
    I = lambda e: np.array([s.through(2, []).T @ e % P] * 2)
    for p in dealers:
        note[p] = s.listed(np.array([(lam * mine[p][0] - (L @ own[p, "nu"][2])[0]) % P]), p, 8)[0]
        kw[p] = (held[p, "k"] + I(s.listed((mine[p] - L @ own[p, "k"][2]) % P, p, 8))) % P
    out["c2"] = coin(o2)
    e2 = s.padded(L[0][:, None] * o2 % P, 9)
    chi, p0 = random.Random(int(s.ev(e2)) + 50).randrange(1, P), dealers[0]
    nu0 = L @ own[p0, "nu"][2] % P
    tree = dict(A=chi * mine[p0] % P, B=nu0, c=(s.ev(nu0)[:, None] * chi * mine[p0]) % P)
    tw = {n: (held[p0, n] + I(s.listed((tree[n] - L @ own[p0, n][2]) % P, p0, 10))) % P for n in tree}
    s.fix(tw["B"])
    om = [s.rnd.randrange(1, P) for _ in range(40)]
    ones, zero = np.tile(one, (2, M, 1)), np.zeros((2, M, NV), np.int64)
    lin = []
    for t in (0, 1):
        a = -om[t] * g - om[2 + t] * tw["c"] + om[4 + t] * (tw["A"] - chi * wires[p0]) + om[6 + t] * (tw["B"] - held[p0, "nu"])
        a = a + sum(om[10 + 2 * i + t] * (kw[p] - wires[p]) for i, p in enumerate(dealers))
        if t == 0:
            a = a + om[8] * (sum(held[p, "nu"] + note[p] for p in dealers) - lam * y) + om[9] * (o1 - e1) + om[20] * (o2 - e2)
            a = a + sum(om[22 + i] * (lam * wires[p] - held[p, "nu"] - note[p]) for i, p in enumerate(dealers))
        elif "tie" in s.drop:
            a = a + om[30] * y
        lin.append(a % P)
    X = np.array([[om[0] * w["x"], om[1] * w["x"]], lin, [om[2] * tw["A"], om[3] * tw["A"]], [w["x0"]] * 2, [zero] * 2]) % P
    out["state"], out["D"] = ending(s, X, np.array([w["r"], ones, tw["B"], zero, w["y0"]]), w, zs[1], star, J, 11)
    out["x0"] = [val(w["x0"], t) for t in (0, 1)]
    return out


def scenes(M, f, count, seed):
    rnd, wires = random.Random(seed), ["x", "r", "x0", "y0", "m0", "m3", "xi", "by", "o2", "star", "o1", "g", "u", "own", "n"]
    for i in range(count):
        fall = {j: rnd.randrange(1, 16) for j in rnd.sample(range(M), f if i % 4 else rnd.randrange(f + 1))}
        last, lie, kind = {}, {}, i % 6
        if kind == 1: last = {rnd.randrange(M): rnd.randrange(1, 15)}
        if kind == 2:      # false points at parties that fall just after the list of the test
            fall = {j: 7 for j in rnd.sample(range(f, M), f)}
            lie = {"off " + n: [rnd.randrange(P) for _ in range(M)] for n in rnd.sample(wires, 6)}
        if kind == 3: lie = {"off " + n: [rnd.randrange(P) for _ in range(M)] for n in rnd.sample(wires, 4)}
        if kind == 4: lie = {n: [rnd.randrange(P) for _ in range(M)] for n in rnd.sample(wires, 2)}
        if kind == 5: lie = rnd.choice([{"sum g": [1, 0]}, {"sum u": 3}, {"level": 2}, {"open": [0, 4]}, {"coin": 5}])
        yield fall, last, lie


print("1. A batch in this order")
for M, f, count in ((5, 1, 60), (7, 2, 24)):
    c, st = [0] * 8, {}
    for i, (fall, last, lie) in enumerate(scenes(M, f, count, M)):
        s = More(M, f, i, fall, last, lie); x = first(s)
        st[x["state"]] = st.get(x["state"], 0) + 1
        c[0] += s.hides(x["other"])
        if x["c1"] is not None: c[1] += 1; c[2] += x["c1"][0]; c[3] += x["c2"][0]
        if x["D"] is not None: c[4] += 1; c[5] += s.follows(x["D"])
    check("%d parties: the other slot hides in %d of %d runs %s; of %d runs past the test, the first coin hides in %d and the second in %d, up to its round and given all other tested wires; the last error follows in %d of %d"
          % (M, c[0], count, dict(sorted(st.items())), c[1], c[2], c[3], c[5], c[4]), c[0] == count and c[1] == c[2] == c[3] > count // 3 and c[4] == c[5] > count // 3)
n = np.zeros(10, int)
for i in range(6):
    s, b, t, u = (More(5, 1, i, fall, None, None, drop) for fall, drop in (({2: 14}, ()), ({2: 14}, ("by",)), ({2: 14}, ("tie",)), ({1: 14, 2: 14}, ())))
    x = first(b)
    n += [x[c][k] for k in range(3) for c in ("c1", "c2")] + [b.hides(x["x0"]), s.hides(first(s)["x0"]), t.follows(first(t)["D"]), u.hides(first(u)["other"])]
check("no blind on the list: the coins hide in %d and %d of 6 runs given all other tested wires, in %d and %d given all but x0, and in %d and %d on the view with the given sources" % tuple(n[:6]), list(n[:6]) == [0, 0, 6, 6, 6, 6])
check("no blind on the list: given the sources and the fixed factors, x0 hides to the end in %d of 6 runs; control, with the blind in %d" % tuple(n[6:8]), list(n[6:8]) == [0, 6])
check("controls: with a row on the other slot the error follows in %d of 6 runs; with two falls at f = 1 the other slot hides in %d" % tuple(n[8:]), list(n[8:]) == [0, 0])


def keygen(M, f, seed, fall, lie, planted, wait, read):
    """Two drawn packed wires with false points, the list of y in round 6, and t = a + 2 b from all parties in round 8. No row reads the wires, and no check follows.
    Gives the set of pairs of a view and the values of a and b at the parties that never fall. wait: a sender has passed the test in round 7.
    read: the game takes the value of t from the last points of the parties that stand in round 7 ("last"), or from a set of M - f that stand in round 8 and fit, plus this number."""
    s = More(M, f, seed, fall, None, lie)
    pk = s.draw("packed")
    a, b = (s.hand(n, pk[i][0][0], pk[i][1][0]) for i, n in enumerate("ab"))
    by = s.hand("by", pk[2][0][0], pk[2][1][0], tested=False)
    s.elements((by + 3 * a + 5 * b) % P, 6)
    J, H, t = s.honest(NEVER - 1), s.honest(7), (a + 2 * b) % P
    if wait and not s.fits(H): return None
    if planted:
        base, more = (H[::-1], 0) if read == "last" else (next(list(U) for U in combinations(s.honest(8), M - f) if s.fits(U)), read)
        key = [s.var(), s.var()]
        s.padded(s.L[0][:, None] * t % P, 8, key[0] + 2 * key[1] - s.slots(t, base, s.d)[0] - s.const(more))
    else:
        key = [s.slots(x, J, s.d)[0] for x in (a, b)]
        s.padded(s.L[0][:, None] * t % P, 8); s.var(), s.var()
    return image(s.view + key, s.n)


def junk(M, seed):
    rnd = random.Random(seed)
    return {"off " + n: [rnd.randrange(1, P) for _ in range(M)] for n in "ab"}


def two(c, out, r, victims):
    """Seven parties. The points of wire a fit on 0, 1, c with the pair out, and on 0, 1, c with the other pair. One of the pairs falls before round r."""
    gap = np.array([(x - 2) * (x - 3) * (x - c - 2) % P for x in range(2, 9)])
    rest = [j for j in range(2, 7) if j != c and j not in out]
    return ({j: r for j in out}, {"off a": gap}) if victims == 0 else ({j: r for j in rest}, {"a": gap, "off a": -gap})


print("2. A planted value on packed wires, behind the test")
equal = lambda cs, wait, read: sum(keygen(*c, False, wait, read) == keygen(*c, True, wait, read) for c in cs)
cases = [(M, f, i, dict(zip(v, r)), junk(M, i)) for M, f in ((5, 1), (7, 2)) for i, v in enumerate(combinations(range(M), f)) for r in product((1, 7, 8, 9), repeat=f)]
left = [keygen(*c, False, True, None) is not None for c in cases]
ran, late = [c for c, k in zip(cases, left) if k], [c for c, k in zip(cases, left) if not k]
same = equal(ran, True, "last")
check("false points at parties that fall: t leaves in %d of %d cases, and the planted value gives the real view in %d" % (len(ran), len(cases), same), same == len(ran) > 100)
same = [equal(late, False, "last"), equal(late, False, 0)]
check("no test before t, in the other %d cases: equal in %d if the game reads the last points, and in %d if it reads a set that fits" % (len(late), *same), same[0] < len(late) // 4 and same[1] == len(late))
pairs = [(c, (min(o), d)) for c in range(2, 7) for o in [set(range(2, 7)) - {c}] for d in sorted(o)[1:]]
both = lambda r: [(7, 2, i, *two(c, out, r, v)) for i, (c, out) in enumerate(pairs) for v in (0, 1)]
stays = sum(keygen(*c, False, True, None) is None for c in both(9))
best = sum(max(equal(both(9)[i:i + 2], False, k) for k in range(P)) for i in range(0, 30, 2))      # one number for both choices of victims
same = [equal(both(7), True, "last"), stays, best]
check("two systems among seven, 30 cases: behind the pass equal in %d, and t stays in %d if the victims fall after its round; with no test and such falls equal in %d, on the best of the 11 values that the game can take" % tuple(same), same == [30, 30, 15])


def linked(seed, aim, order, sees, answer):
    """Seven parties, f = 2. Two ties join the numbers of three dealers to the slots of their mixed wire xi, and a value opens in slot 1, with its row.
    The coordinator hands out points of one wire that fit on two sets.
    aim "tie": xi, false on both sets. The sum in play is the first coin, and answer is its expansion.
    aim "drawn": a, with values 5 apart. The sum in play is a + 2 b, on drawn wires that no other row reads, as for rho. answer runs through a stream behind b.
    aim "bound": the same on xi + 2 b, so the second system has false ties.
    order: the sum leaves with the list, after the public points of the reply with no wait for the pass (here the MACs may come later), or after the pass.
    sees: the adversary picks its victims only once the sum has shown. Gives the state, the gaps of the ties and the value, on the points of the survivors."""
    s = More(7, 2, seed, {})
    M, f, L, one, T = s.M, s.f, s.L, s.const(1), s.through(2, range(s.f))[:2]
    sets, q = ((0, 1, 2, 3, 4), (0, 1, 2, 5, 6)), T[0][2] * pow(int(T[1][2]), -1, P)
    moves = np.array([[1, 0], [0, q]] if aim == "tie" else [[0, 0], [5, -5 * q]]) % P      # slots of two words that vanish at parties 0 and 1 and agree at party 2
    off = np.array([(moves[0 if j in sets[0] else 1] @ T)[j] % P for j in range(M)])
    s.lie = {"a" if aim == "drawn" else "xi": off}
    pk, sg, zs = s.draw("packed") + s.draw("packed"), s.draw("single"), s.draw("zero")
    w = {n: s.hand(n, d[0], c[0], tested=n != "by") for n, (d, c) in zip(["x0", "y0", "m0", "m1", "m2", "a", "b", "by"], pk)}
    star, o1, o2 = (s.hand(n, sg[i][0][0], sg[i][1][0], single=True) for i, n in enumerate(("star", "o1", "o2")))
    dealers = (4, 5, 6)
    if aim != "tie": s.val[np.flatnonzero(s.slots(w["b"], list(range(M)), s.d)[0])[-1]] = answer
    cols = {p: s.deal("packed", p) for p in dealers}
    xi = s.hand("xi", sum(c[0] for c in cols.values()) % P, sum(c[1] for c in cols.values()) % P)
    mine = {p: L @ c[2] % P for p, c in cols.items()}
    own = {(p, n): s.deal("packed", p) for p in dealers for n in ("n", "nu", "k")}
    own.update({(4, n): s.deal("packed", 4) for n in ("A", "B", "c")})
    held = {k: s.hand("own", d[0], d[1], s.listed((mine[k[0]] - L @ d[2]) % P, k[0], 1) if k[1] == "n" else None) for k, d in own.items()}
    y = s.ev(s.elements((w["by"] + sum(s.rnd.randrange(1, P) * x for x in s.tested)) % P, 6))
    table = answer if aim == "tie" else divmod(random.Random(P * seed + answer).randrange(P * P), P)
    expand, send = lambda e: table, lambda x, r: s.padded(L[0][:, None] * x % P, r)
    wire = w["a"] if aim == "drawn" else xi
    value = lambda: ((xi if aim == "bound" else w["a"]) + 2 * w["b"]) % P
    seen = None if order == "pass" else send(o1 if aim == "tie" else value(), 6 if order == "list" else 7)
    pick = 0      # the adversary reads this sum, if it has shown, and its own moves
    if sees and seen is None: pick = None
    elif sees and aim == "tie": pick = int(moves[0] @ expand(seen) % P != 0)
    elif sees: pick = int((s.ev(seen) - L[0] @ off) % P >= 5)
    named = sets[0 if order == "reply" or pick is None else pick][:s.d + 1]      # the reply hands out y on these points; in the order "reply" it stood before the sum
    if pick is not None:
        s.fall = {j: 8 if order == "reply" else 7 for j in range(M) if j not in sets[pick]}
        for j in s.fall: wire[1][j] += ((moves[pick] @ T)[j] - off[j]) * one      # it speaks for a victim on the system that it has picked
        if seen is not None and aim != "tie": seen = seen + (moves[pick][0] - L[0] @ off) * one      # its reply is the value on this system
    J, t = s.honest(8), value()
    if any((syndrome(named + (j,), s.d, s.pts, P) @ y % P).any() for j in J if j not in named): return "stops", None, None
    e1 = seen if seen is not None and aim == "tie" else send(o1, 8)
    et = seen if seen is not None and aim != "tie" else send(t, 9)
    lam, I = expand(e1), lambda e: np.array([s.through(2, []).T @ e % P] * 2)
    note = {p: s.listed(np.array([(lam[0] * mine[p][0] + lam[1] * mine[p][1] - (L @ own[p, "nu"][2])[0]) % P]), p, 9)[0] for p in dealers}
    kw = {p: (held[p, "k"] + I(s.listed((mine[p] - L @ own[p, "k"][2]) % P, p, 9))) % P for p in dealers}
    e2 = send(o2, 10)
    chi, nu0 = random.Random(int(s.ev(e2))).randrange(1, P), L @ own[4, "nu"][2] % P
    tree = dict(A=chi * mine[4] % P, B=nu0, c=(s.ev(nu0)[:, None] * chi * mine[4]) % P)
    tw = {n: (held[4, n] + I(s.listed((tree[n] - L @ own[4, n][2]) % P, 4, 11))) % P for n in tree}
    om, lin = [s.rnd.randrange(1, P) for _ in range(24)], []
    for k in (0, 1):
        a = -om[k] * tw["c"] + om[2 + k] * (tw["A"] - chi * held[4, "n"]) + om[4 + k] * (tw["B"] - held[4, "nu"]) - om[6] * lam[k] * xi
        a = a + sum(om[10 + 2 * i + k] * (kw[p] - held[p, "n"]) + om[20 + i] * lam[k] * held[p, "n"] for i, p in enumerate(dealers))
        if k == 0:
            a = a + sum((om[6] - om[20 + i]) * (held[p, "nu"] + note[p]) for i, p in enumerate(dealers)) + om[7] * (o1 - e1) + om[8] * (o2 - e2) + om[9] * (t - et)
        lin.append(a % P)
    ones, zero = np.tile(one, (2, M, 1)), np.zeros((2, M, NV), np.int64)
    X = np.array([lin, [om[0] * tw["A"], om[1] * tw["A"]], [w["x0"]] * 2, [zero] * 2]) % P
    state, _ = ending(s, X, np.array([ones, tw["B"], zero, w["y0"]]), w, zs[0], star, J, 12)
    return state, s.ev(s.slots((xi - sum(held[p, "n"] for p in dealers)) % P, J, s.d)), s.ev(s.slots(t, J, s.d)[0])


print("3. Victims picked after a sum has shown")
ways = (("list", True), ("reply", True), ("pass", True), ("pass", False))
stops = lambda g: sum(x[0] == "stops" for x in g)
got = [[linked(i, "tie", *how, lam) for i, lam in enumerate(product(range(P), repeat=2))] for how in ways]
n = [sum(x[0] == "true" and x[1].any() for x in g) for g in got]
check("two false ties, two systems, all 121 expansions of the first coin: the survivors pass on %d if the coin leaves with the list, and on %d if it leaves after the public points; behind the pass on %d, where %d runs end at the test, and on %d with victims picked first"
      % (*n[:3], stops(got[2]), n[3]), n == [21, 11, 0, 11] and stops(got[0]) == stops(got[3]) == 0 and stops(got[2]) == 121)
for aim, name, want in (("drawn", "on drawn wires", 30), ("bound", "on the tied wire", 15)):
    got = [[linked(i, aim, *how, v) for i in range(3) for v in range(P)] for how in ways]
    n = [sum(x[0] == "true" and x[2] < 5 and not x[1].any() for x in g) for g in got]
    luck = sum(x[0] == "true" and x[1].any() for x in got[0])
    check("a value %s, two systems, three times its 11 values: the survivors pass with true ties on a value under 5 in %d of 33 runs if it leaves with the list (%d more runs pass false ties on a lucky coin), and in %d after the public points; behind the pass in %d, where %d runs end at the test, and in %d with victims picked first"
          % (name, n[0], luck, *n[1:3], stops(got[2]), n[3]), n == [want, 15, 0, 15] and stops(got[0]) == 0 and stops(got[2]) == 33 and all(x[0] == "true" for x in got[3]))
p, pts, rnd = 101, list(range(2, 9)), random.Random(3)
sets = ((0, 1, 2, 3, 4), (0, 1, 2, 5, 6))
free = E.solve_kernel(np.r_[tuple(syndrome(J, 3, pts, p) for J in sets)], p)
words = [sum(rnd.randrange(p) * k for k in free) % p for _ in range(2)]
gap = np.array([[sum(a * int(w[j]) for a, j in zip(lag([pts[i] for i in J[:4]], 0, p), J)) % p for w in words] for J in sets])
lam = np.array(np.meshgrid(np.arange(p), np.arange(p))).reshape(2, -1)
ok = gap @ lam % p == 0
check("the luck of the coin as a count modulo 101, on random gaps: lucky on %.2f / p of the weights if either system may serve, and on %.2f / p for one system" % (ok.any(0).mean() * p, ok[0].mean() * p), ok.any(0).mean() * p > 1.9 and ok[0].mean() * p < 1.001)
free1 = E.solve_kernel(np.r_[tuple(syndrome(J, 2, pts, p) for J in sets)], p)
one = [sum(rnd.randrange(p) * k for k in free1) % p for _ in range(200)]
loose = [[rnd.randrange(p) for _ in pts] for _ in range(200)]
same = [sum(len({sum(a * int(w[j]) for a, j in zip(lag([pts[i] for i in J[-3:]], 0, p), J[-3:])) % p for J in sets}) == 1 for w in ws) for ws in (one, loose)]      # the sets read unequal points
check("a single wire that fits on both sets has one value in %d of 200 draws; control, words that need not fit: %d" % tuple(same), same[0] == 200 and same[1] < 10)
sys.exit(1 if bad else 0)
