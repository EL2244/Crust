"""Frazil (Moulin's test on tables from seeds) under falls and quantum queries (proofs/frazil-adaptive.md).

Run:  python3 engine_adaptive_frazil.py          (under two minutes)
Losses and terms, exact tests of the shifts in Commit and of the rows, and a search over lists with falls. Each test has a control that fails.
Parts 3 and 4 compare views as linear forms modulo 7, with uniform noise and no hash. Part 5 holds marks on attempts, and no values, coins or kits.
"""
import itertools
import sys
from math import comb, e, exp, log, log2

import os
import types

QT = types.ModuleType("terms")      # the rules of the lift, without its tables
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)

bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


print("1. Bits lost on key-only forgery at Q = 2^65 and alpha = 256")
ROWS = {"3": (9.13 * 0.0583, -42.4), "2": (9.12 * 0.0583, -39.4), "2s": (9.14 * 0.0618, -41.0)}


def static(row, k):
    lam, et = ROWS[row]; p0, a = exp(-lam), 256
    eps = 2 ** et + 2.0 ** -52 + 2 * 2 ** -68.1
    big = 1.01 * p0 * (2 * 2 ** -61.4 / a + 2 ** -68.1 + a * eps ** 2 * (1 + p0 / 2 / (1 - p0)))
    return 2.0 ** 65 * big * log2(e) + k / a


worst = {k: max(static(r, k) for r in ROWS) for k in (128, 192)}
check("control: the static loss is at most %.3f and %.3f (printed 0.71 and 0.96)" % (worst[128], worst[192]), worst[128] <= 0.71 and worst[192] <= 0.96 and worst[128] > 0.66)
for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (17, 8), (21, 8), (25, 8), (25, 12)):
    g, n0 = log2(sum(comb(N, j) for j in range(f + 1))), log2(comb(N, f))
    print(f"{N}; {f}: the guess %.1f, far end under it 2^%.1f | no guess +%.3f: %.3f and %.3f" % (g, -94 + g, n0 / 256, worst[128] + n0 / 256 + log2(1.0018), worst[192] + n0 / 256 + log2(1.0018)))

print("\n2. Quantum terms, log2, at n = 2^100, 2^65 attempts, one set-up and one key among 25")
P = 60392640 * QT.q + 1
call = QT.add(log2(14) + QT.add(-256, log2(3) - 256, -11 * QT.LQ, -6 * log2(P)), 1 - 6 * log2(P))
check("control: the rule returns Serac's luck, %.1f (printed -54.5)" % QT.luck([QT.CALL["Serac"], QT.TREE, QT.STEP8], QT.W, QT.NU, 128, 64, QT.N_, QT.NS), abs(QT.luck([QT.CALL["Serac"], QT.TREE, QT.STEP8], QT.W, QT.NU, 128, 64, QT.N_, QT.NS) + 54.5) < 0.1)

def terms(Q, D, m=2, f=8):
    """The columns of Table 3. m counts the shut values of 256 bits that one point meets, and f is the number of corrupt holders under the guess."""
    n, A, M = QT.N_, 65, log2(25)
    s, th = QT.add(Q, n), QT.theta(Q, D, n)
    u, v, nct = (D + Q) / 2 - 128, s / 2 - 128, log2(600)
    lk = QT.luck([call], QT.W, QT.NU, Q, D, n, QT.NS)
    xk, xl = QT.add(2 + u, 1.5 + nct + v), QT.add(1 + (D + Q + QT.add(log2(m) - 256, n - 512)) / 2, n + (1 + s - 512) / 2)
    known = QT.luck([-319], QT.W, QT.NU, Q, D, n, QT.NS)
    coin, point = s + A - 512, s + A + 13 - 640
    core = QT.add(-217, -240, A + 1 - 160, known)
    rest = QT.add(QT.col(Q, D, n) + 1, th - 512, 76 - 251.9, log2(5) + th - 256, M + A + th - 384, QT.add(log2(5 + m) + n, 2 * nct) - 256, core)
    tot = QT.add(lk, QT.root(QT.add(xk, xl), rest))
    g = log2(sum(comb(25, j) for j in range(f + 1)))
    guess = QT.add(lk, log2(2 ** g + 300) + QT.root(QT.add(xk, xl), rest))
    nk = log2(comb(25, f))
    x1 = QT.add(log2(2 * 2 ** .5 + 2 + 2 * 2 ** .5) + u, v + QT.add(nct / 2 + 1, nk / 2))
    late = QT.add(lk, nct + th - 255, QT.root(QT.add(2 + u + (1 + nct) / 2, x1, xl + log2(4.5) / 2), QT.add(rest, s + nk - 256)))
    return lk, 2 * xl, 2 * xk, log2(5) + th - 256, M + A + th - 384, known, coin, point, tot, guess, late, D + Q - 225


for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    print(f"Q = 2^{Q}, D = 2^{D}: checks %.2f, shut values %.2f, pair keys %.2f, keys %.1f, seeds %.1f, known errors %.2f, coin %.2f, points %.0f | static %.1f; the guess at 8 of 25 %.1f; late streams (sketch) %.1f | search %d" % terms(Q, D))


def pairs(lists):
    """The pairs of a rank and a holder that stand in these lists of garblers. A list rises, and the field of rank r in a key holds a value of its garbler."""
    return {(r, g) for G in lists for r, g in enumerate(sorted(G))}


turns = lambda N, f: [[(t + i) % N for i in range(f + 1)] for t in range(N)]      # section 2 of specs/frazil.md: the arc of f + 1 holders from the turn on
most = lambda N, f, P: sum(sorted(sum(g == j for _, g in P) for j in range(N))[f:])      # each holder adds its own pairs, so the worst corrupt set takes the f holders with the fewest
small = ((7, 2), (10, 3), (13, 4))
check("garblers that a request picks: among 7, 10 and 13 all turns and all sets of f + 1 give the same pairs, and a search over corrupt sets leaves %d, %d and %d" % tuple(most(N, f, pairs(turns(N, f))) for N, f in small),
      all(pairs(turns(N, f)) == pairs(itertools.combinations(range(N), f + 1)) and most(N, f, pairs(turns(N, f))) == max(sum(g not in C for _, g in pairs(turns(N, f))) for C in itertools.combinations(range(N), f)) for N, f in small))
named = {f: most(25, f, pairs(turns(25, f))) for f in range(1, 13)}
check("among 25 the turns reach each pair with 0 <= holder - rank <= 24 - f, which holds each list that rises; at f = 8 these are %d pairs, and %d have a holder outside the worst corrupt set (at most %d, at f = %d)" % (
    len(pairs(turns(25, 8))), named[8], max(named.values()), max(named, key=named.get)), all(pairs(turns(25, f)) == {(r, r + d) for r in range(f + 1) for d in range(25 - f)} for f in named))
check("control: lists in the order of the arc, which do not rise, leave %d at f = 8" % most(25, 8, {(r, g) for G in turns(25, 8) for r, g in enumerate(G)}), most(25, 8, {(r, g) for G in turns(25, 8) for r, g in enumerate(G)}) > named[8])
print("values at a point | static, and the guess, at (Q, D) = (96, 64), (128, 40), (128, 64) | the rise of both over two values, at (128, 64)")
for name, m, f in (("one profile, a fixed turn", 2, 8), ("f + 1 values, as for profiles named in the run and one prime", 9, 8), ("six primes", 54, 8), ("one prime", 13, 12), ("six primes", 78, 12),
                   ("a named turn, two values for each of the f + 1 fields (m_L in section 5 of proofs/seed-engine-falls-quantum.md)", 18, 8), ("a named turn, entries drawn by rank and garbler", named[8], 8), ("the same", named[10], 10), ("the same", named[12], 12)):
    x, y = [terms(Q, D, m, f) for Q, D in ((96, 64), (128, 40), (128, 64))], terms(128, 64, 2, f)
    print(f"   {name}, f = {f}: {m} | " + "; ".join("%.1f, %.1f" % z[8:10] for z in x) + " | %.2f, %.2f" % (x[2][8] - y[8], x[2][9] - y[9]))
hoeffding = lambda dev: 1 + 383 + 2 * (dev + 59.4)      # log2 of the exponent in nats, on 2^383 inputs with the range 2^-59.4 (Lemma 6 of proofs/frazil.md)
chernoff = lambda d: 512 - 321 + log2(d * d / (2 + d))      # the same for a share above (1 + d) 2^-321 of 2^512 values
need = lambda bits: log2((256 + bits) * log(2))      # what a chance of 2^-256 asks for after a union over strings of this length
x = hoeffding(-200), need(2816 * QT.LQ), hoeffding(-245)
check("load of SampleInBall: a deviation of 2^-200 has 2^%.1f nats, and a union over all keys asks for 2^%.1f; control: 2^-245 has 2^%.1f" % x, x[0] > x[1] > x[2])
x = chernoff(3), need(2.0 ** 36), chernoff(2.0 ** -80)
check("load of names: a share of 2^-319 has 2^%.1f nats, and addresses of 2^36 bits ask for 2^%.1f; control: a share of (1 + 2^-80) 2^-321 has 2^%.1f" % x, x[0] > x[1] > x[2])

print("\n3. Shifts in Commit. Views are affine images of uniform values modulo 7, and equal spaces are equal distributions")
p, PTS, LANES = 7, (1, 2, 3, 4), (5, 6)


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]; inv = pow(rows[r][c], -1, p); rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p: t = rows[i][c]; rows[i] = [(x - t * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def lag(xs, j, at):
    o = 1
    for x in xs:
        if x != j: o = o * (at - x) * pow(j - x, -1, p) % p
    return o


def view(mode, victim, when, c, A, t):
    """Four holders, one falls, three sign. A form is a dict from a uniform variable (or 1) to its factor."""
    V = lambda *k: {k: 1}
    def lin(*ts):
        o = {}
        for a, fm in ts:
            for k, x in fm.items(): o[k] = (o.get(k, 0) + a * x) % p
        return o
    phi = lambda U, at, j: (j - U) * pow(at - U, -1, p) % p
    s1 = [V("s", i) for i in range(2)]
    mu = lambda i, at, j: lin(*[(phi(U, at, j), V("mu", i, U)) for U in PTS if U != j])
    muv = lambda i: lin(*[(1, V("mu", i, U)) for U in PTS])
    key = lambda i, j: lin((1, s1[i]), ((j - LANES[i]) % p, V("slope", i)))
    panel, S, out = (1, 2), (1, 2, 3), []
    cs = [lin((c, s1[i])) for i in range(2)]
    real = mode == "real"
    tt = {1: t}
    e = [lin(*[(1, V("y", i, j)) for j in panel], (-1, muv(i)), (0 if real or mode in ("points", "moved") else -1, cs[i])) for i in range(2)]
    s2 = lin((1, tt), (-A[0], s1[0]), (-A[1], s1[1]))
    shift = lin() if real or mode == "no w" else lin((-c, tt)) if mode in ("points", "moved") else lin((-c, s2))
    d = lin(*[(1, V("n", j)) for j in panel], (A[0], muv(0)), (A[1], muv(1)), (1, shift))
    Z = {j: lin(*[(lag(LANES, LANES[i], j), lin((1, mu(i, LANES[i], j)), (1, lin((c, key(i, j)))))) for i in range(2)]) for j in S}
    if mode in ("points", "moved"):
        C = [victim] if when == "before" else [4]
        for j in S: Z[j] = lin((1, Z[j]), *[(-lag(list(LANES) + C, LANES[i], j), cs[i]) for i in range(2)])
    out += e + [d] + [Z[j] for j in S]
    out += [lin((1, V("mu", i, U)), (-(mode == "moved" and U == 4), cs[i])) for i in range(2) for U in PTS if U != victim] + [key(i, victim) for i in range(2)]      # moved: the piece at the guessed set takes up the shift when it shows
    if victim in panel: out += [V("y", 0, victim), V("y", 1, victim), V("n", victim)]
    z = [lin((1, e[i]), *[(lag(S, j, LANES[i]), Z[j]) for j in S]) for i in range(2)]
    gap = lin((1, d), (A[0], e[0]), (A[1], e[1]), (-A[0], z[0]), (-A[1], z[1]), (c, tt))
    aim = lin(*[(1, V("n", j)) for j in panel])
    return out, gap, z, aim


def same(a, b):
    ks = sorted({k for fm in a + b for k in fm if k != 1}, key=str)
    cols = lambda o: [[fm.get(k, 0) for fm in o] for k in ks]
    off = [(x.get(1, 0) - y.get(1, 0)) % p for x, y in zip(a, b)]
    ra, rb = rank(cols(a)), rank(cols(b))
    return ra == rb == rank(cols(a) + cols(b) + [off])


cases = [(vi, wh, c, A, t) for vi in PTS for wh in ("before", "after") for c in (1, 3) for A in ((2, 5), (1, 4)) for t in (0, 6)]
clean = lambda fm: {k: x for k, x in fm.items() if x}
once = [k for k in cases if k[1] == "after"]      # these views do not read the time of the fall
check("shifted sums, true points: %d of %d views equal the real ones (uniform noise hides each shift of a sum, so only the next line tests the shifts)" % (sum(same(view("real", *k)[0], view("sums", *k)[0]) for k in once), len(once)), all(same(view("real", *k)[0], view("sums", *k)[0]) for k in once))
check("there z is the sum of the draws, and w - (Az - ct) is the sum of the narrow draws, with no key in them", all(clean(view("sums", *k)[1]) == clean(view("sums", *k)[3]) and all(q[0] == "y" for fm in view("sums", *k)[2] for q in clean(fm)) for k in cases))
late = [k for k in cases if k[1] == "after" and k[0] != 4]
check("control: shifted points, beside pieces of mu as they were drawn, differ in %d of %d views when a signer falls after the release" % (sum(not same(view("real", *k)[0], view("points", *k)[0]) for k in late), len(late)), all(not same(view("real", *k)[0], view("points", *k)[0]) for k in late))
early = [k for k in cases if k not in late]
check("shifted points give %d of %d real views when the fall comes first, or hits the holder that does not sign" % (sum(same(view("real", *k)[0], view("points", *k)[0]) for k in early), len(early)), all(same(view("real", *k)[0], view("points", *k)[0]) for k in early))
check("they give %d of %d late views if the fall shows one piece of mu moved by the shift, which is the game with shifted sums again" % (sum(same(view("real", *k)[0], view("moved", *k)[0]) for k in late), len(late)), all(same(view("real", *k)[0], view("moved", *k)[0]) for k in late))
check("control: with no shift of w the key stays in w - (Az - ct)", all(clean(view("no w", *k)[1]) != clean(view("no w", *k)[3]) for k in cases))



def swapped(victim, marked, other, c, move):
    """The key is opened under masks from seeds. A release shows all points, then the victim falls and the mark moves."""
    def lin(*ts):
        o = {}
        for a, fm in ts:
            for k, x in fm.items(): o[k] = (o.get(k, 0) + a * x) % p
        return o
    V = lambda *k: {k: 1}
    phi = lambda U, at, j: (j - U) * pow(at - U, -1, p) % p
    out, late = [], {}
    for i in range(2):
        out.append(lin((1, V("s", i)), *[(1, V("r", i, U)) for U in PTS]))
        out.append(V("s", i))
        for U in PTS: late["r", i, U], late["mu", i, U] = V("r", i, U), V("mu", i, U)
        if marked:
            late["r", i, marked], late["r", i, other] = V("r", i, other), V("r", i, marked)
            d = lin((1, V("r", i, other)), (-1, V("r", i, marked)))
            if move: late["mu", i, marked], late["mu", i, other] = lin((1, V("mu", i, marked)), (c, d)), lin((1, V("mu", i, other)), (-c, d))
    for j in (1, 2, 3):
        out.append(lin(*[(lag(LANES, LANES[i], j), lin((c, out[2 * i]), *[(phi(U, LANES[i], j), lin((1, V("mu", i, U)), (-c, V("r", i, U)))) for U in PTS])) for i in range(2)]))
    return out + [late[nm, i, U] for nm in ("r", "mu") for i in range(2) for U in PTS if U != victim]


sw = [(vi, m, c) for vi in PTS for m in PTS if m != vi for c in (1, 3)]
check("a swap of the key's masks after a release, with the move of mu: %d of %d views equal the real ones" % (sum(same(swapped(vi, 0, 0, c, 0), swapped(vi, m, vi, c, 1)) for vi, m, c in sw), len(sw)), all(same(swapped(vi, 0, 0, c, 0), swapped(vi, m, vi, c, 1)) for vi, m, c in sw))
check("control: with no move of mu all differ", not any(same(swapped(vi, 0, 0, c, 0), swapped(vi, m, vi, c, 0)) for vi, m, c in sw))

print("\n4. Rows. Four preparers, garblers 1 and 2, one falls; row 0 opens, row 1 does not")


def rows(mode, victim, when, b, other, garblers=(1, 2)):
    def lin(*ts):
        o = {}
        for a, fm in ts:
            for k, x in fm.items(): o[k] = (o.get(k, 0) + a * x) % p
        return o
    V = lambda *k: {k: 1}
    val = lambda nm, g: lin(*[(1, V(nm, g, U)) for U in PTS if U != g])
    out = []
    for g in garblers:
        for j, bit in ((0, b), (1, other)):
            H = {x: V("H", x, j, g) for x in garblers}
            R = lin((1, val("s", g)), (bit, val("d", g)), *[(1, H[x]) for x in garblers])
            if mode == "late":
                R = V("R", j, g)
                if j == 0:
                    last = min(x for x in garblers if not (x == victim and when == "before"))
                    H[last] = lin((1, R), (-1, val("s", g)), (-b, val("d", g)), *[(-1, H[x]) for x in garblers if x != last])
            out.append(R)
            out += [H[x] for x in garblers if j == 0 or x == victim]
        out += [V(nm, g, U) for nm in "sd" for U in PTS if U not in (g, victim)]
    return out


rc = [(vi, wh, b, o) for vi in PTS for wh in ("before", "after") for b in (0, 1) for o in (0, 1)]
check("rows set late: %d of %d views equal the real ones, for both values of the bit that stays shut" % (sum(same(rows("real", *k), rows("late", *k)) for k in rc), len(rc)), all(same(rows("real", *k), rows("late", *k)) for k in rc))
check("control: with one garbler, its fall shows the other bit", not same(rows("real", 1, "after", 0, 0, (1,)), rows("real", 1, "after", 0, 1, (1,))))

print("\n5. Lists with falls, in two rounds, where an opened bundle shows the keys of all preparers")


def twice(M, T, f, lists, forget=True):
    """Is there a schedule in which an attempt is live in two closed lists?"""
    start = (tuple((0, 0) for _ in range(M)), tuple(frozenset() for _ in lists), frozenset(), frozenset(), frozenset(), (0, 0))
    seen, todo = {start}, [start]
    while todo:
        mark, joined, C, closed, acc, live = todo.pop()
        nxt = []
        for i in range(M):
            if i in C: continue
            if len(C) < f: nxt.append((mark, joined, C | {i}))
            for x, (S, pos) in enumerate(lists):
                if i in S and i not in joined[x] and all(mark[i][a] == 0 for a in pos):
                    m = list(mark); m[i] = tuple(x + 1 if a in pos else mark[i][a] for a in range(2))
                    j = list(joined); j[x] = j[x] | {i}; nxt.append((tuple(m), tuple(j), C))
                if i in joined[x] and len(pos) == 2 and pos[0] in acc and mark[i][pos[1]] == x + 1:
                    m = list(mark); m[i] = tuple((9 if forget else 0) if a == pos[0] else 0 for a in range(2)); nxt.append((tuple(m), joined, C))
        for mark2, joined2, C2 in nxt:
            outs = [(closed, acc, live)]
            for x, (S, pos) in enumerate(lists):
                if x in closed or not joined2[x] or not set(S) - C2 <= joined2[x]: continue
                new = []
                for cl, ac, lv in outs:
                    for k in range(len(pos) + 1):
                        read = pos[:k + 1]; l2 = tuple(lv[a] + (a in read) for a in range(2))
                        new.append((cl | {x}, ac | ({pos[k]} if k < len(pos) else set()), l2))
                outs = new
            for cl, ac, lv in outs:
                if max(lv) > 1: return True
                st = (mark2, joined2, C2, frozenset(cl), frozenset(ac), lv)
                if st not in seen: seen.add(st); todo.append(st)
    return False


def family(M, T, k):
    one = [(S, pos) for S in itertools.combinations(range(M), T) for pos in ((0,), (1,), (0, 1), (1, 0))]
    first = [x for x in one if x[0] == tuple(range(T))]
    return [(a,) + r for a in first for r in itertools.combinations_with_replacement(one, k - 1)]


fam = family(4, 3, 2), family(4, 3, 3)
check("3 of 4, one fall: no attempt is live twice in the %d families of two lists and the %d of three whose first list is among 0, 1 and 2" % tuple(map(len, fam)), not any(twice(4, 3, 1, L) for F in fam for L in F))
fam = [L for L in family(7, 5, 2) if L[1][0] in ((0, 1, 2, 3, 4), (0, 1, 2, 3, 5), (0, 1, 2, 5, 6)) and L[0][1][0] == 0]
check("5 of 7, two falls: the same in %d families of two lists, which are all up to the names of holders and attempts" % len(fam), not any(twice(7, 5, 2, L) for L in fam))
for text, M, f, forget in (("3 of 5 with one fall, where 2T - M = f", 5, 1, True), ("3 of 4 with two falls", 4, 2, True), ("3 of 4 with one fall, where a showing frees its own position too", 4, 1, False)):
    hits, less = (sum(twice(M, 3, x, L, forget) for L in family(M, 3, 2)) for x in (f, f - 1))
    check("control: %s: an attempt is live twice in %d of %d families of two lists, and in %d with one fall less" % (text, hits, len(family(M, 3, 2)), less), hits > 0)
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
