"""The engine on coverings under falls and quantum queries (proofs/seed-engine-coverings-adaptive.md).

Run:  python3 coverings_adaptive.py          (about two minutes)
Losses, counts, exact tests on nine holders with seeds on the lines of a plane, a search over lists, and quantum terms. Each test has a control that fails.
"""
import contextlib
import hashlib
import io
import itertools
import sys
from math import comb, log2
from pathlib import Path

import numpy as np

import _coverings as CV

HERE, bad = Path(__file__).resolve().parent, []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


def part(name, end):
    space = {"__file__": str(HERE / name), "__name__": "part"}
    with contextlib.redirect_stdout(io.StringIO()): exec((HERE / name).read_text().split(end)[0], space)
    return space


print("1. Bits lost")
FZ, SR, QT = part("engine_adaptive_frazil.py", 'print("\\n2.'), part("engine_adaptive_serac.py", 'print("1.'), part("engine_quantum_terms.py", "\ncontrols()")
up = lambda x, k=2: "%.*f" % (k, -(-x * 10 ** k // 1) / 10 ** k)
frazil = lambda n, k: FZ["worst"][k] + log2(n) / 256 + log2(1.0018)
check("control: 8 of 25 gives %s and %s for Frazil, %s and %s for Serac (printed 0.79, 1.04, 0.334, 0.397)" % (x := (up(frazil(comb(25, 8), 128)), up(frazil(comb(25, 8), 192)), up(SR["loss"](128, comb(25, 8))[0], 3), up(SR["loss"](192, comb(25, 8))[0], 3))), x == ("0.79", "1.04", "0.334", "0.397"))
ROWS = ((25, 8, 9), (25, 8, 10), (28, 9, 11), (28, 9, 12), (32, 10, 13), (32, 10, 14), (34, 11, 14), (34, 11, 15))
for N, f in ((25, 8), (28, 9), (32, 10), (34, 11)):
    g, n = log2(sum(comb(N, j) for j in range(f + 1))), comb(N, f)
    print(f"{f} of {N}: the guess %.1f; far ends under it 2^%s, 2^%s | Frazil %s, %s | Serac %s, %s" % (g, up(-94 + g, 0), up(-99 + g, 0), up(frazil(n, 128)), up(frazil(n, 192)), up(SR["loss"](128, n)[0], 3), up(SR["loss"](192, n)[0], 3)))
print("Yedoma with no oracle set, bits on the stock signer: all send | kappa carriers | the same on all seeds | all send, cells by members")
for M, f, d in ROWS:
    k, k0 = min(M - 2 * d, d + 1), min(M - 2 * f, f + 1)
    print(f"{f} of {M}, d = {d}, {k} slots: %s | %s | %s | %s" % (up(log2(M / (M - f))), up(log2(comb(M, f) / comb(M - k, f)), 1), up(log2(comb(M, f) / comb(M - k0, f)), 1), up(log2(M / (M - d)))))
print("cells: sets of 8 among 25 2^%s; families 2^%s (d = 9) and 2^%s (d = 10)" % (up(log2(comb(25, 8)), 1), up(log2(163980), 1), up(log2(41111), 1)))
AC = part("engine_adaptive_costs.py", 'print("Controls")')
with contextlib.redirect_stdout(io.StringIO()): import exact_slots_costs as SC
tries, _, _, _, e3 = SC.wave(1); band = e3 * SC.OLD["BAND"][8][0] * SC.OLD["BAND"][8][1] * 23 / 8


def carriers(d, k, base, M=25, f=8):
    """The rules of engine_adaptive_slots.py with panels of d + 1: bits and kB as printed, with all sending, and with Top, Low and Release packed."""
    arcs, b, half = AC["cyclic"](M, f, d + 1), min(len(x) for x in AC["hitting"](M, d + 1)), (d + 1) / M
    return (log2(arcs * (comb(M - b, k - b) / comb(M - b - f, k - b) if k > b else 1)), base, base + (tries * 768 * (1 - 1 / k) + (e3 * 4416 + band + 3680) * (1 - half)) / 1e3,
            base + ((e3 * 4416 + 3680) * (1 / k - half) + band * (1 - half)) / 1e3)


check("control: on nine slots as printed at most %s bits at %.0f kB, all send %.0f kB, packed %.0f kB (printed 8.4, 46, 55, 44)" % (up((x := carriers(8, 9, 45.84))[0], 1), *x[1:]), up(x[0], 1) == "8.4" and abs(x[2] - 55) < 1 and abs(x[3] - 44) < 1)
for d, k, base in ((9, 7, 56.22), (10, 5, 72.59)): print("d = %d: as printed at most %s bits at %.0f kB, all send %.0f kB, packed %.0f kB" % (d, up((x := carriers(d, k, base))[0], 1), *x[1:]))
fits = lambda M, f, d, k, dd: M - f - k + 1 >= d + 1 and M - f >= 2 * k - 1 and M - f >= max(d, dd) + 1
check("on all rows a closed bundle has d + 1 senders that never fall, and M - f preparers outnumber each member", all(fits(M, f, d, min(M - 2 * d, d + 1), min(M - 1 - d, 2 * d)) for M in range(3, 41) for f in range(1, 20) for d in range(f, 20) if M >= 2 * d + 1))
check("control: not with M - 2f slots at d > f + 1", not fits(25, 8, 10, 9, 14))
check("40 guesses of Shift and the caps stay under 2^-254: 2^%.2f; control, 64 guesses: 2^%.2f" % (x := (log2(40 * 1021.0 ** -26 + 2.0 ** -299), log2(64 * 1021.0 ** -26))), x[0] < -254 < x[1])

print("\n2. Enclosed holders among 25: sets of 8 and of 7 with an honest holder in all members over them")


def enclosed(U, d, f, only=(1 << 25) - 1):
    out = []
    for U1 in np.array_split(U, 1 + len(U) * comb(d, f) // 4000000):
        out.append(CV.inside(U1, d, f))
    C, W = np.concatenate([x[0] for x in out]), np.concatenate([x[1] for x in out])
    order = np.argsort(C, kind="stable"); C, W = C[order], W[order]
    at = np.r_[0, np.nonzero(np.diff(C))[0] + 1]
    more = np.bitwise_and.reduceat(W, at) & ~C[at] & only
    return len(at), int((more != 0).sum()), int(CV.members(more).sum(1).max())


for line, d in ((0, 9), (1, 10)):
    U = CV.family(line)
    a, b = enclosed(U, d, 8), enclosed(U, d, 7)
    print(f"d = {d}: %d of %d sets of 8 (up to %d holders), %d of %d sets of 7" % (a[1], a[0], a[2], b[1], b[0]))
check("control: d = 10 returns the 677,787 of coverings_sets.py", a[1] == 677787)
CS = part("coverings_sets.py", 'print("d | sets')
good = CS["goodness"](10)[0]
g = np.concatenate([good(U[i:i + 20000]) for i in range(0, len(U), 20000)])
U = np.concatenate([U[g], CV.patch(CV.missed(U[g], 10, CS["every"]), 10, good)])
print("d = 10, the %d good members for Serac and Yedoma: %d sets of 8" % (len(U), enclosed(U, 10, 8)[1]))
V2, S17 = CV.second(17, 14), (1 << 17) - 1


def signers(fill):
    """Sets of 8 by the signers that all members over them hold: in V and S, or in V_S, which the least further signers fill up to eight."""
    VS, tally = V2 & S17, {}
    for j in range(17 * fill): VS = np.where((CV.members(VS).sum(1) < 8) & (VS >> j & 1 == 0), VS | 1 << j, VS)
    for h in range(256):
        at, c = (V2 >> 17) & h == h, bin(h).count("1")
        meet = np.full(1 << 17, S17, np.int64); np.bitwise_and.at(meet, V2[at] & S17, VS[at])
        for j in range(17):
            v = meet.reshape(-1, 2, 1 << j); v[:, 0] &= v[:, 1]
        a = CV.all_sets(17, 8 - c) if c < 8 else np.zeros(1, np.int64)
        for m, n in enumerate(np.bincount(CV.members(meet[a] & ~a).sum(1))): tally[m] = tally.get(m, 0) + int(n)
    return {m: n for m, n in sorted(tally.items()) if n and m}


check("the second family for 17 signers, sets of 8 by enclosed signers: %s; control, by V and S: %s, the 132 of the static file" % (x := (signers(1), signers(0))), sum(x[1].values()) == 132)

print("\n3. Frazil on nine holders, two fall. Views are affine images of uniform values modulo 17, and equal spaces are equal distributions")
p, PTS = 17, range(1, 10)
LINES = [frozenset(x) for x in ((1, 2, 3), (4, 5, 6), (7, 8, 9), (1, 4, 7), (2, 5, 8), (3, 6, 9), (1, 5, 9), (2, 6, 7), (3, 4, 8), (1, 6, 8), (2, 4, 9), (3, 5, 7))]
V = lambda *k: {k: 1}


def lin(*ts):
    o = {}
    for a, fm in ts:
        for k, x in fm.items(): o[k] = (o.get(k, 0) + a * x) % p
    return o


def through(zeros, at, x):
    o = 1
    for z in zeros: o = o * (x - z) * pow(at - z, -1, p) % p
    return o


def rank(A):
    A, r = np.array(A, np.int64) % p, 0
    for c in range(A.shape[1]):
        k = np.nonzero(A[r:, c])[0]
        if not len(k): continue
        A[[r, r + k[0]]] = A[[r + k[0], r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        A[r + 1:] = (A[r + 1:] - np.outer(A[r + 1:, c], A[r])) % p
        r += 1
        if r == len(A): break
    return r


def cols(o, ks): return [[fm.get(k, 0) for fm in o] for k in ks]


def same(a, b):
    ks = sorted({k for fm in a + b for k in fm if k != 1}, key=str)
    A, B = cols(a, ks), cols(b, ks)
    return len(a) == len(b) and rank(A) == rank(B) == rank(A + B + [[(x.get(1, 0) - y.get(1, 0)) % p for x, y in zip(a, b)]])


def known(view, fm):
    ks = sorted({k for x in view + [fm] for k in x if k != 1}, key=str)
    return rank(cols(view, ks)) == rank(cols(view + [fm], ks))


inside = lambda fam, C: frozenset.intersection(*[U for U in fam if C <= U]) - C
S7, LANES = range(1, 8), (10, 11, 12, 13)


def one_family(mode, plan, key, off=()):
    """plan: events in order. 'key' opens the key under masks, 'A' releases on c = 3, 'B' sends bodies that are refused, a number falls.
    real: the protocol. marked: the same with marks. last: the last game, with a dummy key and all short pieces known."""
    r = {(s, U): V("r", s, U) for s in LANES for U in LINES}
    mu = {(a, s, U): V("mu", a, s, U) for a in "AB" for s in LANES for U in LINES}
    out, C, seen, shut, done, e, mark, E = [], frozenset(), set(), {}, set(), {}, None, {s: V("E", s) for s in LANES}
    lane = lambda s, j: lin((1, e[s]), *[(-through(U, s, j), r[s, U]) for U in LINES])
    if "dealt" in off:      # a dealer's polynomial, of degree 3 or 2
        lane = lambda s, j: lin((1, key[s]), *[(pow(j - s, k, p), V("slope", s, k)) for k in range(1, 3 if "low" in off else 4)])
    Z = lambda a, c, j: lin(*[(through([x for x in LANES if x != s], s, j), lin((c, lane(s, j)), *[(through(U, s, j), mu[a, s, U]) for U in LINES])) for s in LANES])

    def show():
        for U in LINES:
            if U not in seen and not C <= U:
                seen.add(U); out.extend([r[s, U] for s in LANES] + [mu[a, s, U] for a in "AB" for s in LANES])
        if "A" in done:      # an enclosed holder can be led to answer a released attempt again
            for j in sorted(inside(LINES, C) | C | ({9} if "apart" in off else set())):
                if ("again", j) not in done: done.add(("again", j)); out.extend([Z("A", 9, j), Z("A", 11, j)])
        if "B" in done:
            for j in sorted((inside(LINES, C) | C) & set(S7)):
                if ("open", j) not in done:      # its lock opens, and it can be listed again on another challenge
                    done.add(("open", j)); out.extend([shut[j] if "early" in off and mode != "real" and j not in C else Z("B", 5, j), Z("B", 7, j)])
    for ev in plan:
        if ev == "key":
            if mode != "real": mark = next(U for U in LINES if C <= U)
            for s in LANES:
                if mode == "last":
                    out.extend(r[s, U] for U in sorted(set(LINES) - {mark}, key=sorted))      # read as known; their order is fixed below
                    r[s, mark] = lin((1, E[s]), (-1, key[s])); out.append(E[s])
                e[s] = lin((1, key[s]), *[(1, r[s, U]) for U in LINES]); out.append(e[s])
        elif ev in ("A", "B"):
            c = 3 if ev == "A" else 5; done.add(ev)
            for s in LANES:
                y = V("y", ev, s); out.append(lin((1, y), *[(-1, mu[ev, s, U]) for U in LINES], (-c if mode == "last" else 0, key[s])))
                if mode == "last": out.append(y)
            if ev == "A": out.extend(Z("A", 3, j) for j in S7)
            else: shut = {j: Z("B", 5, j) for j in S7}
        else:
            C = C | {ev}
            if mark and not C <= mark and "stay" not in off:
                new = next(U for U in LINES if C <= U)
                for s in LANES:
                    d = lin((1, r[s, new]), (-1, r[s, mark])); r[s, mark], r[s, new] = r[s, new], r[s, mark]
                    if "A" in done and "still" not in off: mu["A", s, mark], mu["A", s, new] = lin((1, mu["A", s, mark]), (3, d)), lin((1, mu["A", s, new]), (-3, d))
                mark = new
            if "dealt" in off: out.extend(lane(s, ev) for s in LANES)
        show()
    return out


def plans(pairs, steps):
    for a, b in pairs:
        for i, j in itertools.combinations_with_replacement(range(len(steps) + 1), 2):
            yield list(steps[:i]) + [a] + list(steps[i:j]) + [b] + list(steps[j:])


sym, zero, other = {s: V("s", s) for s in LANES}, {s: {} for s in LANES}, {s: {1: s} for s in LANES}
PAIRS = [(1, 4), (4, 5), (5, 1), (8, 2), (9, 8), (6, 7)]
PL = list(plans(PAIRS, ("key", "B", "A")))
count = lambda test: sum(map(test, PL))
marked = lambda off: lambda pl: same(one_family("real", pl, sym, off) + list(sym.values()), one_family("marked", pl, sym, off) + list(sym.values()))
free = lambda off: lambda pl: same(one_family("last", pl, zero, off), one_family("last", pl, other, off))
check("marks that move among hidden lines: %d of %d views equal the real ones" % (x := count(marked(())), len(PL)), x == len(PL))
check("control: with no move of mu, %d differ" % (x := len(PL) - count(marked(("still",)))), x > 0)
check("control: with the point of a newly enclosed signer from before the swap, %d differ" % (x := len(PL) - count(marked(("early",)))), x > 0)
check("control: if a holder that may be apart answers again, %d differ" % (x := len(PL) - count(marked(("apart",)))), x > 0)
check("the last game reads no dummy key in %d of %d, with short pieces and noise known" % (x := count(free(())), len(PL)), x == len(PL))
check("control: with no swap it does in %d" % (x := len(PL) - count(free(("stay",)))), x > 0)
PL = list(plans(PAIRS, ("B", "A")))
check("a dealt key at degree 3: no dummy key in %d of %d" % (x := count(free(("dealt",))), len(PL)), x == len(PL))
check("control: at degree 2 it shows in %d" % (x := len(PL) - count(free(("dealt", "low")))), x > 0)
own = lambda fam, l: lin(*[(1, V("k", U)) for U in fam if l not in U])
two = [(frozenset(C), l) for C in itertools.combinations(PTS, 2) for l in PTS if l not in C]
shown = lambda fam, C: [V("k", U) for U in fam if not C <= U]
check("a value known to an honest holder is known to the pair exactly if the holder is enclosed: %d of %d" % (sum(l in inside(LINES, C) for C, l in two), len(two)), all(known(shown(LINES, C), own(LINES, l)) == (l in inside(LINES, C)) for C, l in two))

print("\n4. The second family: five signers, four helpers, members of five holders")
S5, HELP, L3 = (1, 2, 3, 4, 5), (6, 7, 8, 9), (10, 11, 12)
OUT = {(1, 2): 6, (1, 3): 6, (1, 4): 6, (1, 5): 7, (2, 3): 8, (2, 4): 9, (2, 5): 8, (3, 4): 9, (3, 5): 7, (4, 5): 8}
FAM = {frozenset(A) | frozenset(HELP) - {h}: frozenset(A) for A, h in OUT.items()}
FAM[frozenset((3, 6, 7, 8, 9))] = frozenset((3, 4))      # signer 4 holds this seed, and its points in the signers' form do not read it
check("each pair lies in a member", all(any(set(C) <= U for U in FAM) for C in itertools.combinations(PTS, 2)))
closed = lambda C: frozenset.intersection(*[FAM[U] for U in FAM if C <= U]) - C


def second(plan, key, off=()):
    """A move gives s1 in the signers' form. Returns the view of the last game and the values at the lanes of the refused attempt."""
    out, C, seen, done = [], frozenset(), set(), set()
    fam, lanes = (LINES, L3[:2]) if "first" in off else (list(FAM), L3)
    form = lambda U, s, j: through(U if "first" in off else FAM[U], s, j)
    e = {s: lin((1, key[s]), *[(-1, V("m", s, U)) for U in fam]) for s in lanes}
    Z = lambda a, c, j: lin(*[(through([x for x in lanes if x != s], s, j), lin((c, e[s]), *[(form(U, s, j), lin((1, V("mu", a, s, U)), (c, V("m", s, U)))) for U in fam])) for s in lanes])
    out.extend(e.values())
    for ev in plan:
        if ev in ("A", "B"):
            c = 3 if ev == "A" else 5; done.add(ev)
            for s in lanes: out.extend([V("y", ev, s), lin((1, V("y", ev, s)), *[(-1, V("mu", ev, s, U)) for U in fam], (-c, key[s]))])
            if ev == "A": out.extend(Z("A", 3, j) for j in S5)
        else: C = C | {ev}
        for U in fam:
            if U not in seen and not C <= U:
                seen.add(U); out.extend(V(n, *a, s, U) for n, a in (("m", ()), ("mu", ("A",)), ("mu", ("B",))) for s in lanes)
        if "B" in done:
            for j in sorted((closed(C) | C) & set(S5)):
                if j not in done: done.add(j); out.extend([Z("B", 5, j), Z("B", 7, j)])
    return out


PL = list(plans([C for C in itertools.permutations(PTS, 2) if C[0] in (1, 3, 6)], ("B", "A")))
z3, o3 = {s: {} for s in L3}, {s: {1: s} for s in L3}
check("the last game reads no dummy key in %d of %d plans, %d of them with an enclosed signer" % (x := count(lambda pl: same(second(pl, z3), second(pl, o3))), len(PL), count(lambda pl: bool(closed(frozenset(v for v in pl if v not in ("A", "B")))))), x == len(PL))
check("control: with mu and the lanes on the lines it does in %d" % (x := len(PL) - count(lambda pl: same(second(pl, z3, ("first",)), second(pl, o3, ("first",))))), x > 0)

print("\n5. Lists in three rounds, where an enclosed signer frees items on a showing at any time")


def twice(M, T, fam, lists, f=1):
    start = (tuple((0, 0) for _ in range(M)), tuple(frozenset() for _ in lists), frozenset(), frozenset(), frozenset(), (0, 0))
    seen, todo = {start}, [start]
    while todo:
        mark, joined, C, shut, acc, live = todo.pop()
        nxt, weak = [], inside(fam, C)
        for i in range(M):
            if i in C: continue
            if len(C) < f: nxt.append((mark, joined, C | {i}))
            for x, (S, pos) in enumerate(lists):
                if i in S and i not in joined[x] and all(mark[i][a] == 0 for a in pos):
                    m = list(mark); m[i] = tuple(x + 1 if a in pos else mark[i][a] for a in range(2))
                    j = list(joined); j[x] = j[x] | {i}; nxt.append((tuple(m), tuple(j), C))
                if i in joined[x] and len(pos) == 2 and ((x, pos[0]) in acc or i in weak) and mark[i][pos[1]] == x + 1:
                    m = list(mark); m[i] = tuple(9 if a == pos[0] else 0 for a in range(2)); nxt.append((tuple(m), joined, C))
        for mark2, joined2, C2 in nxt:
            outs = [(shut, acc, live)]
            for x, (S, pos) in enumerate(lists):
                if x in shut or not joined2[x] or not set(S) - C2 <= joined2[x]: continue
                outs = [(cl | {x}, ac | ({(x, pos[k])} if k < len(pos) else set()), tuple(lv[a] + (a in pos[:k + 1]) for a in range(2))) for cl, ac, lv in outs for k in range(len(pos) + 1)]
            for cl, ac, lv in outs:
                if max(lv) > 1: return True
                st = (mark2, joined2, C2, frozenset(cl), frozenset(ac), lv)
                if st not in seen: seen.add(st); todo.append(st)
    return False


pairs = lambda M: [frozenset((i, (i + 1) % M)) for i in range(0, M, 2)]
lists = lambda M, T: [((A, (0, 1)), (B, (1,))) for A in itertools.combinations(range(M), T) for B in itertools.combinations(range(M), T) if len(set(A) & set(B)) == 2 * T - M]
fam = lists(7, 5)[::7]
check("5 of 7 on pairs, one fall, 2T - M = 3 > d: no attempt is live twice in %d families of lists" % len(fam), not any(twice(7, 5, pairs(7), L) for L in fam))
fam = [L for L in lists(8, 5) if set(L[0][0]) & set(L[1][0]) == {0, 1}][:2]
check("control: 5 of 8, where 2T - M = 2 > f only, has one", all(twice(8, 5, pairs(8), L) for L in fam))
check("control of the control: on all seeds it has none", not any(twice(8, 5, [frozenset((i,)) for i in range(8)], L) for L in fam))

print("\n6. A part that all honest senders of a later place miss")


def unseen(mode, Zi, l, err, early):
    """x = mu + e phi_Z is kept from a, then t = x + b opens from Z and a cheater l. Returns the view, with the value that the game names, and that of the sum on the reply."""
    pt = lambda n, j: lin(*[(through(U, 0, j), V(n, U)) for U in LINES])
    val = lambda n: lin(*[(1, V(n, U)) for U in LINES])
    true = lin((1, val("a")), (-1, val("mu"))); e = lin((1, true), (err, {1: 1}))
    P = sorted(Zi | {l}); L = {j: through([x for x in P if x != j], j, 0) for j in P}
    term = lambda j, rep: lin((L[j], pt("mu", j)), (L[j] * through(Zi, 0, j), rep), (L[j], pt("b", j)))
    tau = lambda rep: lin((1, val("mu")), (1, rep), (1, val("b")))
    named = tau(true) if mode == "real" else V("t")
    H = lin(*[(1, term(j, e)) for j in Zi], *([] if mode == "real" else [(1, named), (-1, tau(true if mode == "true" else {}))]))
    C = frozenset((l, early))
    return [true, H, named] + [V(n, U) for n in ("a", "mu", "b") for U in LINES if not C <= U], lin((1, H), (1, term(l, e)), (-1, named), (-err, {1: 1}))


cases = [(frozenset(Zi), l, err, k) for Zi in ((1, 2, 3), (1, 2, 4), (5, 7, 9)) for l in PTS if l not in Zi for err in (0, 4) for k in (min(Zi), l)]
check("filled with true replies: %d of %d views equal the real ones, and the sum gives the named value" % (x := sum(same(unseen("real", *k)[0], unseen("true", *k)[0]) and not any(unseen("true", *k)[1].values()) for k in cases), len(cases)), x == len(cases))
check("control: filled with zeros, all differ", not any(same(unseen("real", *k)[0], unseen("zero", *k)[0]) for k in cases))


def late(bits, runs=300, q=251):
    """A cheater hands out the hash of a part, sees the coin, and only then shows gaps (g, 1) with this hash. They pass if g + coin = 0."""
    h, wins = lambda r, g, x: hashlib.shake_256(repr((r, g, x)).encode()).digest(64)[:bits // 8], 0
    for r in range(runs):
        coin, d = int.from_bytes(hashlib.sha256(repr(r).encode()).digest(), "big") % q, h(r, 1, 0)
        wins += (1 + coin) % q == 0 or any(h(r, -coin % q, x) == d for x in range(1000))
    return wins


check("a coin behind a hash of 64 bytes: %d false ties pass in 300; control, a hash of one byte: %d" % (x := (late(512), late(8))), x[0] < 6 and x[1] > 280)

print("\n7. Gates of Yedoma: runs of three leaders among nine")
runs = [frozenset((j + i) % 9 + 1 for i in range(3)) for j in range(9)]
good = [U for U in LINES if U not in runs]
good += [next(U for x in PTS for U in [frozenset(C) | {x}] if len(U) == 3 and U not in runs) for C in itertools.combinations(PTS, 2) if not any(set(C) <= U for U in good)]
fam = list(dict.fromkeys(LINES + good))
order = [[(j + i) % 9 + 1 for i in range(3)] for j in range(9)]
whole = lambda G, R, i: [U for U in G if R[i] not in U]
group = lambda G, R, i: [U for U in whole(G, R, i) if all(x in U for x in R[:i])]      # disjoint families, as in the specification


def gate(G, of, C, R, i):
    """Is summand i free, given the seeds of C, the sum less mu and the other summands?"""
    s = [lin(*[(1, V("g", k, U)) for U in of(G, R, k)]) for k in range(3)]
    view = [V("mu", U) for U in G if not C <= U] + [V("g", k, U) for k in range(3) for U in of(G, R, k) if not C <= U] + [lin(*[(1, x) for x in s], *[(-1, V("mu", U)) for U in G])]
    return not known(view + [s[k] for k in range(3) if k != i], s[i])


pieces = lambda of, C, R: {i for i in range(3) if not any(C <= U and U in good for U in of(fam, R, i))}
owners = lambda of, C, R: {i for i in range(3) if all(R[i] in U for U in good if C <= U)}
sets = [frozenset(C) for k in (1, 2) for C in itertools.combinations(PTS, k)]
for name, of in (("all members without the leader", whole), ("disjoint families", group)):
    check("%s, %d good members among %d: the summands with no piece at a hidden good member grow with the falls and are never all" % (name, len(good), len(fam)), all(pieces(of, frozenset(C[:1]), R) <= pieces(of, frozenset(C), R) != {0, 1, 2} for C in itertools.permutations(PTS, 2) for R in order))
    check("   each other summand is free given the view and the rest", all(gate(fam, of, C, R, i) for C in sets for R in order for i in {0, 1, 2} - pieces(of, C, R)))
check("control: on disjoint families %d summands of leaders that are apart are known" % (x := sum(not gate(fam, group, C, R, i) for C in sets for R in order for i in {0, 1, 2} - owners(group, C, R))), x > 0)
check("control: on the lines alone a pair reads all summands of a run", any(not any(gate(LINES, whole, C, R, i) for i in range(3)) for C in sets for R in order))

print("\n8. Quantum terms, log2, at n = 2^100, 2^62 batches and one run for pair keys")
add, root = QT["add"], QT["root"]
LARGER = {tuple(x[:3]): x[3] for x in (list(map(int, line.split()[:4])) for line in (HERE / "_coverings_larger.txt").read_text().splitlines()[1:])}      # sizes of families (coverings_larger.py)


def chain(eps, m, nu, Q, D, n=100, h=512):      # the rule Closed chain, with hashes of h bits
    s = add(Q, n)
    return 2 * add((m + add(eps, s - h)) / 2, 1 + (D + Q + add(1 + s, 2 * nu + m) - h) / 2, n + (add(s, nu + m) - h) / 2)


for Q, D in ((96, 64), (128, 40), (128, 64), (128, 96)):
    plain = log2(1.02) + 62 + QT["LINK"]
    a, b = (QT["luck"]([QT["CALL"]["Yedoma"], QT["TREE"]], w, 2 ** 16, Q, D, 100, 67) for w in (2 ** 20, 2 ** 26))
    print(f"Q = 2^{Q}, D = 2^{D}: opened coins %.3f with all parts seen, %.3f behind hashes | luck %.3f, with parts in the witness %.3f" % (plain, add(*[chain(log2(1.02) + x, 62, 12, Q, D) for x in (add(-9 * QT["LQ"], -20 * QT["LP"]), log2(QT["q"] + 1) + 43 - 256)]), a, b))
extra = lambda e, Q=128, D=64: add(1 + (62 + e) / 2 + (x := add(1 + (D + Q + 1 + Q - 511.99) / 2, 100 + (Q - 511.99) / 2)), 2 * x, 62 + Q - 511.99)
cc = add(extra(add(-9 * QT["LQ"], -20 * QT["LP"]) + 0.1), extra(log2(QT["q"] + 1) + 43 - 256 + 0.1))
moved = [cc + add(0, -32 + log2(4 * (2 * N * (N - 1)) ** .5 + 5) - (log2(k) - 128) / 2) for N, k in ((25, 41841), (34, LARGER[34, 11, 15]))] + [cc + add(0, -30 - (log2(3) + 194 - 256) / 2) + log2(sum(comb(34, j) for j in range(12)))]      # the root in each cell
check("the closed chain adds under 2^%s to its term at 2^128 and 2^64, and under 2^%s, 2^%s and 2^%s to the bounds under falls among 25 and 34 and under the guess" % tuple(QT["up"](x) for x in (cc, *moved)), cc < -150 and max(moved) < -120)
check("parts in the witness add 2^%.1f to luck" % (x := 3 + 192 + add(QT["CALL"]["Yedoma"] / 2, QT["TREE"] / 2) + (42 + 128 - 512) / 2 + log2(7 / 8)), x < -100)      # luck at w = 2^20 holds an eighth of the cross term
lead = lambda N, m, named: add(-54.6, -60 if named else log2(N * (N - 1)) - 61, 2 * (-32 + log2((8 if named else 4 * (2 * N * (N - 1)) ** .5) + 2 * 2 ** .5 + 2 + 2 * m ** .5)))
check("control: the leading terms for Frazil in two rounds with turns give %s and %s, as the ledger prints (-49.1 and -53.8)" % (x := (QT["up"](lead(25, 18, 0)), QT["up"](lead(25, 18, 1)))), x == ("-49.1", "-53.8"))
print("d + 1 garblers for f + 1 move them by:", "; ".join("%d, d = %d: %.3f, named %.3f" % (N, d, *[lead(N, 2 * d + 2, k) - lead(N, 2 * f + 2, k) for k in (0, 1)]) for N, f, d in ROWS))
both = lambda h: add(*[chain(log2(1.02) + x, 62, 12, 128, 64, h=h) for x in (add(-9 * QT["LQ"], -20 * QT["LP"]), log2(QT["q"] + 1) + 43 - 256)])
check("control: with hashes of 32 bytes the closed chain is void at 2^128 and 2^64 (2^%.1f, and 2^%.1f with 64 bytes)" % (both(256), both(512)), both(256) > 0 > both(512))
src = (HERE / "engine_quantum_terms.py").read_text().split("def table_yedoma")[0]
part_b = "log2((N - f) * (N - f - 1) + 1) + adv)"      # part (b) also counts the keys of covers, M - f - kappa for each set-up on the fewest slots
assert src.count("seeds, th = R + sets,") == 1 and src.count(part_b) == 1
Y = {"__name__": "terms"}; exec(src.replace("seeds, th = R + sets,", "seeds, th = SEEDS,").replace(part_b, "log2((N - f) * (N - f - 1) + 1 + MORE) + adv)"), Y)
Y.update(SEEDS=log2(comb(25, 8)), MORE=0); r = Y["yedoma"](25, 8, 128, 64, False)
check("control: on all seeds the count returns -54.8, -37.4 and -49.3 for 8 of 25", [Y["up"](r[i]) for i in (1, 2, 3)] == ["-54.8", "-37.4", "-49.3"])
for N, f, n, kappa, more in ((25, 8, 41111 + 730, 5, 0), (28, 9, LARGER[28, 9, 11], 4, 0), (32, 10, LARGER[32, 10, 13], 4, 0), (34, 11, LARGER[34, 11, 14], 4, 0), (25, 8, 41111 + 2.0 ** 20 * 24313, 5, 2 ** 20)):
    Y.update(SEEDS=log2(n), MORE=N - f - kappa + more * (1 + N - f - kappa))      # each further set-up has a PRF term and its keys of covers
    for D in (40, 64):
        u, v = (Y["yedoma"](N, f, 128, D, x) for x in (False, True))
        print(f"{f} of {N}, 2^%.1f keys, D = 2^{D}: static %s (%s); the guess %s (%s); pads set late %s (%s); carriers, oracle %s (%s), PRF %s (%s)" % (log2(n), *[Y["up"](z[i]) for i in (1, 2, 3, 4, 6) for z in (u, v)]))
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
