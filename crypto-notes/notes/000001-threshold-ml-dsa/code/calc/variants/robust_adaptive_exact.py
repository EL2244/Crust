"""Exact tests of the new steps in proofs/robust-seeds-adaptive.md, each with controls that fail.

Run:  python3 robust_adaptive_exact.py          (about ten minutes)
A view is a list of linear forms in uniform values modulo 11, so two games give one distribution exactly if their lists span one space.
The values that the proof's system names stand in the list too. Seven holders bear two falls, at each place in the order of steps.
"""
import sys
from functools import reduce as fold
from itertools import combinations
from operator import xor

import numpy as np
from numba import njit

p, N, f, W = 11, 7, 2, 720
H, SLOT, bad = tuple(range(1, N + 1)), (0, 10, 9), []
SETS = list(combinations(H, f))
inv = lambda a: pow(int(a) % p, -1, p)


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


@njit
def reduce(M):
    r, piv, iv = 0, np.full(min(M.shape), -1), np.array([0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10])
    for c in range(M.shape[1]):
        k = r
        while k < M.shape[0] and M[k, c] == 0: k += 1
        if k == M.shape[0]: continue
        u = iv[M[k, c]]
        for x in range(c, M.shape[1]):
            t = M[k, x]; M[k, x] = M[r, x]; M[r, x] = t * u % 11
        for o in range(M.shape[0]):
            t = M[o, c]
            if o != r and t:
                for x in range(c, M.shape[1]): M[o, x] = (M[o, x] + (11 - t) * M[r, x]) % 11
        piv[r] = c; r += 1
        if r == M.shape[0]: break
    return r, piv


def echelon(M):
    M = np.ascontiguousarray(M % p).astype(np.int32); r, piv = reduce(M)
    return M[:r].astype(np.int64), list(piv[:r])


space = lambda forms: echelon(np.array(forms).T)[0]      # the span of the columns: the set of all values of the list
same = lambda a, b: (lambda x, y: x.shape == y.shape and (x == y).all())(space(a), space(b))
rank = lambda forms: len(echelon(np.array(forms))[0])


def solve(A, b, fresh):
    """A x = b for a matrix of numbers and forms b: one solution plus fresh values on the kernel, or None."""
    A = np.array(A).reshape(len(b), -1); m, n = A.shape
    E, piv = echelon(np.c_[A, np.eye(m, dtype=np.int64)])
    x = np.zeros((n, W), np.int64); B = np.array(b).reshape(m, W)
    free = [c for c in range(n) if c not in piv]
    for c in free: x[c] = fresh()
    for row, c in zip(E, piv):
        rhs = row[n:] @ B % p
        if c >= n:
            if rhs.any(): return None
        else: x[c] = (rhs - row[free] @ x[free]) % p
    return x


def zero(U, at): return int(np.prod([(at - u) % p for u in U])) % p
def phi(U, s, l): return zero(U, l) * inv(zero(U, SLOT[s])) % p
def lag(P, j, at): return zero([x for x in P if x != j], at) * inv(zero([x for x in P if x != j], j)) % p


class Game:
    def __init__(g): g.n, g.T, g.view, g.C = 0, {}, [], []
    def new(g):
        v = np.zeros(W, np.int64); v[g.n] = 1; g.n += 1; return v
    def get(g, *k):
        if k not in g.T: g.T[k] = g.new()
        return g.T[k]
    def pad(g, lab, j, P): return sum((1 if j < l else -1) * g.get("pad", lab, min(j, l), max(j, l)) for l in P if l != j) % p
    def over(g, *avoid, has=()): return [U for U in SETS if set(g.C) | set(has) <= set(U) and not set(avoid) & set(U)]
    def show(g, *x): g.view += [v % p for v in x]


# ---- 1. Bare points. Two groups of lines with seven dealers and three rows, three attempts in three slots, gates, and a key in all slots
E = [[pow(J, i, p) for J in H] for i in range(3)]
A_GOOD, A_BAD = [[1, 2], [3, 1], [1, 5]], [[1, 2], [2, 4], [1, 5]]
CH = (2, 3, 4)


def bare(mode, plan, A=A_GOOD, cell=None, drop=(), sl=(0, 1, 2)):
    """mode: real; late (dummy values, offsets and moves); cell (offsets at one set, no move). An attempt with 'free' takes a low part that no nonce gives."""
    g = Game(); real = mode == "real"
    src = {("xi", a, J): [U for U in SETS if J not in U] for a in range(2) for J in H}
    src |= {k: SETS for k in [("mu", i, w) for i in range(3) for w in range(3)] + [("k1", a) for a in range(2)] + [("k2", w) for w in range(3)] + [("n",)]}
    pt = lambda k, s, l: sum(phi(U, s, l) * g.get(k, U) for U in src[k]) % p
    val = lambda k: sum(g.get(k, U) for U in src[k]) % p
    key = {k: g.new() for k in src if k[0] in ("k1", "k2")}; rep = {k: (key[k] - val(k)) % p for k in key}
    num = {(i, w, d): g.new() for i in range(3) for w in range(3) for d in (1, 2, 3)}      # the numbers of a gate, one for each sender
    grep = {(i, w): (sum(num[i, w, d] for d in (1, 2, 3)) - val(("mu", i, w))) % p for i in range(3) for w in range(3)}
    def true(w, s, l=None):
        at = (lambda k: val(k)) if l is None else (lambda k: pt(k, s, l))
        if w[0] == "y": return sum(E[w[1]][J - 1] * at(("xi", w[2], J)) for J in H) % p
        if w[0] == "m": return (grep[w[1:]] + at(("mu",) + w[1:])) % p
        return (rep[w] + at(w)) % p
    shar = [(("y", i, a), sl[i]) for i in range(3) for a in range(2)] + [(("m", i, w), sl[i]) for i in range(3) for w in range(3)] + [(k, s) for k in key for s in range(3)]
    off = {x: {l: np.zeros(W, np.int64) for l in H + (None,)} for x in shar}
    held = lambda w, s, l=None: (true(w, s, l) + off[w, s][l]) % p
    def put(w, s, d):
        U = cell or g.over()[0]
        for l in H: off[w, s][l] = (off[w, s][l] + phi(U, s, l) * d) % p
        off[w, s][None] = (off[w, s][None] + d) % p
    # padded places of the batch: a masked sum on all lines in slot 1, and the sum of each gate
    terms = {"tie": (H, lambda j: lag(H, j, 0) * (sum((J + a) * pt(("xi", a, J), 0, j) for a in range(2) for J in H) - pt(("n",), 0, j)) % p)}
    for i in range(3):
        for w in range(3): terms["gate", i, w] = ((1, 2, 3), lambda j, i=i, w=w: (num[i, w, j] - lag((1, 2, 3), j, 0) * pt(("mu", i, w), 0, j)) % p)
    msg = {(lab, j): (t(j) + g.pad(lab, j, P)) % p for lab, (P, t) in terms.items() for j in P}
    own = dict(key) if real else {k: g.new() for k in key}      # the values that the system names
    Y = {(i, a): true(("y", i, a), i) if real else g.new() for i in range(3) for a in range(2)}
    M = {(i, w): true(("m", i, w), i) for i in range(3) for w in range(3)}
    t = [(sum(A[w][a] * own["k1", a] for a in range(2)) + own["k2", w]) % p for w in range(3)]
    low = lambda i, w, at: (-sum(A[w][a] * at(("y", i, a)) for a in range(2)) + CH[i] * at(("k2", w)) + at(("m", i, w))) % p
    U_ = {}
    def fall(j, quiet=False):
        if mode == "late" and "moves" not in drop and not (quiet and "rest" in drop):
            for ks in [[k for k in src if k[:2] == ("xi", a) and k[2] != j and k[2] not in g.C] for a in range(2)] + [[k] for k in src if k[0] in ("mu", "k2")]:
                C1 = tuple(g.C) if len(g.C) == f - 1 else ([h for h in H if h != j][-1],); V = tuple(sorted(C1 + (j,)))      # the move (b) as printed
                cols = [(k, U) for k in ks for U in g.over(j, has=C1) if U in src[k] and V in src[k]]
                rows = [x for x in shar if (x[0][0] == "y" and ks[0][0] == "xi" and x[0][2] == ks[0][1]) or (x[0][0] == "m" and ks[0] == ("mu",) + x[0][1:]) or x[0] == ks[0]]
                co = lambda x, k: E[x[0][1]][k[2] - 1] if k[0] == "xi" else 1
                slot = lambda x: 0 if "slots" in drop and x[0][0] in ("y", "m") else x[1]
                sol = solve([[co(x, k) * phi(U, slot(x), j) % p for k, U in cols] for x in rows], [off[x][j] for x in rows], lambda: np.zeros(W, np.int64))
                if sol is None: return False
                old = {x: {l: true(*x, l) for l in H} for x in rows}
                for (k, U), e in zip(cols, sol):
                    if not e.any(): continue
                    g.T[k, U] = (g.get(k, U) + e) % p; g.T[k, V] = (g.get(k, V) - e) % p
                for x in rows:
                    for l in H: off[x][l] = (off[x][l] - true(*x, l) + old[x][l]) % p
            for lab, (P, tm) in terms.items():      # pads of honest pairs keep the messages of the batch
                hon = [l for l in P if l not in g.C]
                if "pads" in drop or not hon: continue
                for l in hon[1:]:
                    d = (msg[lab, l] - tm(l) - g.pad(lab, l, P)) % p; k = ("pad", lab, hon[0], l)
                    g.T[k] = (g.T[k] - d) % p
        if quiet: g.C.append(j); return True      # the moves of a fall, with nothing shown
        g.show(*[g.get(k, U) for k in src for U in g.over(j) if U in src[k]])
        g.show(*[g.get("pad", lab, min(j, l), max(j, l)) for lab, (P, _) in terms.items() if j in P for l in P if l != j], *[num[k] for k in num if k[2] == j])
        g.C.append(j); return True
    send = lambda fm, s: g.show(*[fm(lambda w, l=l: held(w, s, l)) for l in H if l not in g.C])
    for step in plan:
        if isinstance(step, int):
            if not fall(step): return None
            continue
        if step[0] == "rest":
            if not fall(step[1], True): return None
            continue
        if step[0] == "all but":
            g.show(*[g.get(k, U) for k in src for U in src[k] if U != step[1]], *[num[k] for k in num if k[2] in step[1]]); continue
        what, i = step[0], step[1] if len(step) > 1 else 0; s_ = sl[i]
        if what == "key":
            g.show(*rep.values(), *t)
            if not real and "key" not in drop:
                for w in range(3):
                    d = (t[w] - sum(A[w][a] * key["k1", a] for a in range(2)) - key["k2", w]) % p
                    for s in range(3): put(("k2", w), s, d)
        if what == "batch": g.show(*msg.values(), *grep.values())
        if what == "low":
            for w in range(3):
                U_[i, w] = g.new() if step[2:] == ("free",) else (-sum(A[w][a] * Y[i, a] for a in range(2)) + CH[i] * own["k2", w]) % p
                if not real: put(("m", i, w), s_, (U_[i, w] + M[i, w] - low(i, w, lambda x: held(x, s_))) % p)
                send(lambda at: low(i, w, at), s_)
        if what in ("band", "z") and not real:
            if what == "band":
                d = solve([A[w] for w in step[2]], [(M[i, w] - held(("m", i, w), s_)) % p for w in step[2]], lambda: np.zeros(W, np.int64))
                if d is None:
                    if mode == "late": return None
                    for w in step[2]: put(("m", i, w), s_, (M[i, w] - held(("m", i, w), s_)) % p)
                    d = np.zeros((2, W), np.int64)
            else: d = [(Y[i, a] + CH[i] * own["k1", a] - held(("y", i, a), s_) - CH[i] * held(("k1", a), s_)) * ("raise" not in drop) % p for a in range(2)]
            for a in range(2): put(("y", i, a), s_, d[a])
            for w in range(3): put(("m", i, w), s_, sum(A[w][a] * d[a] for a in range(2)) * (what == "band" or "gate" not in drop) % p)
        if what == "band":
            for w in step[2]: send(lambda at: at(("m", i, w)), s_)
        if what == "z":
            for a in range(2): send(lambda at: at(("y", i, a)) + CH[i] * at(("k1", a)), s_)
        if what == "dead":      # a dead batch shows the points of a carried part, whose value is given away
            for a in range(2): send(lambda at: at(("y", i, a)), s_)
    read = {s[1] for s in plan if not isinstance(s, int) and s[0] == "low" and s[2:] != ("free",)}
    return g.view + list(own.values()) + [Y[k] for k in Y if k[0] in read]


def plans(steps, pairs):
    for a, b in pairs:
        for x in range(len(steps) + 1):
            for y in range(x, len(steps) + 1): yield steps[:x] + [a] + steps[x:y] + [b] + steps[y:]


def count(steps, pairs, X, Y):
    """Equal views, plans, and plans on which a game halts."""
    n = k = h = 0
    for pl in plans(steps, pairs):
        a, b = X(pl), Y(pl); n += 1; h += a is None or b is None; k += a is not None and b is not None and same(a, b)
    return k, n, h


print("1. Bare points of Low, Band and Release, on a dummy key and dummy nonces")
S1 = [("key",), ("batch",), ("low", 0), ("band", 0, (0, 1)), ("z", 0), ("low", 1), ("band", 1, (0, 2)), ("z", 1), ("dead", 2)]
for sl, prs in (((0, 1, 2), ((1, 2), (5, 1))), ((0, 0, 1), ((6, 7),))):
    k, n, _ = count(S1, prs, lambda pl: bare("real", pl, sl=sl), lambda pl: bare("late", pl, sl=sl))
    check(f"offsets and moves, attempts in the slots {sl}: {k} of {n} views equal the real ones, with a fresh key and fresh nonces beside them", k == n)
for name, text in (("moves", "no move at a fall"), ("key", "no offset on the key"), ("slots", "one slot for lines and gates"), ("pads", "pads of the batch left as they are")):
    k, n, h = count(S1, ((5, 1),), lambda pl: bare("real", pl), lambda pl: bare("late", pl, drop=(name,)))
    check(f"control, {text}: {n - k - h} of {n} views differ, and {h} games halt", k + h < n)
S3 = [("key",), ("batch",), ("low", 0), ("z", 0), ("low", 1), ("band", 1, (0,)), ("z", 1)]      # in S1 Band fixes both coordinates, so its raise at Release is zero
k = [count(S3, ((5, 1), (1, 2)), lambda pl: bare("real", pl), lambda pl: bare("late", pl, drop=d)) for d in ((), ("raise",), ("gate",))]
check(f"no Band, and Band on one row, where Release takes a raise: {k[0][0]} of {k[0][1]} views equal the real ones; controls: {k[1][0]} with no raise, {k[2][0]} with no raise of the gate", k[0][0] == k[0][1] > k[2][0] > k[1][0] and not any(x[2] for x in k))
cuts = [S1[:x] + [a] * one + S1[x:c] + [("rest", b) for b in ((a,) if not one else ()) + (b_,)] + [("all but", tuple(sorted((a, b_))))]
        for c in range(2, len(S1) + 1) for a, b_ in ((1, 2), (7, 5)) for one, x in ((0, 0), (1, 1), (1, c))]
k, c = (sum(same(bare("real", pl), bare("late", pl, drop=d)) for pl in cuts) for d in ((), ("rest",)))
check(f"views cut at any step, with the moves for the rest of a set and all other pieces shown: {k} of {len(cuts)} equal the real ones; control, no such move: {len(cuts) - c} differ", k == len(cuts) > c)
S2 = [("key",), ("batch",), ("low", 0, "free"), ("band", 0, (0, 1)), ("low", 1), ("band", 1, (0, 1)), ("z", 1)]
k, n, _ = count(S2, ((2, 6), (4, 3)), lambda pl: bare("late", pl, sl=(0, 0, 1)), lambda pl: bare("cell", pl, cell=tuple(sorted(x for x in pl if isinstance(x, int))), sl=(0, 0, 1)))
check(f"a low part that no nonce gives: {k} of {n} views equal those of the game that knows the last set", k == n)
one = [S2[:x] + [3] + S2[x:] for x in range(len(S2) + 1)]
two = lambda A: [same(bare("cell", pl, A, (3, 4), sl=(0, 0, 1)), bare("cell", pl, A, (3, 6), sl=(0, 0, 1))) for pl in one]
check("with one fall the games for two last sets agree; control: with dependent rows at Band they differ, so no one game serves both", all(two(A_GOOD)) and not any(two(A_BAD)))


# ---- 2. Words, masks of accounts and veils
def words(mode, plan, P, k, drop=(), outside=False):
    """A place under words from P on k slots, on two digests, an account of an honest sender and a summary of a cheater. Values are named by the system."""
    g = Game(); real, sig = mode == "real", SLOT[:k]
    z = lambda U, l: zero(list(sig) + [u for u in U if u in P or outside], l)
    deg = lambda U: len(P) - k - len([u for u in U if u in P or outside])
    co = lambda U, e, l: z(U, l) * pow(l, e, p) % p
    ent = lambda lab, Us: [(lab, U, e) for U in Us for e in range(deg(U))]
    word = lambda lab, j, l=None: sum(co(U, e, j) * (1 if l is None else phi(U, 0, l) * inv(phi(U, 0, j))) * g.get("w", lab, U, e) for _, U, e in ent(lab, [U for U in SETS if j not in U])) % p
    pt = lambda name, s, l, Us=SETS: sum(phi(U, s, l) * g.get(name, U) for U in Us) % p
    val = [sum(g.get(("x", s), U) for U in SETS) % p for s in range(k)]
    named = val if real else [g.new() for _ in range(k)]
    form = lambda j: sum(lag(sig, sig[s], j) * pt(("x", s), s, j) for s in range(k)) % p
    sent, acct, hidden = {}, {}, lambda: g.over()
    def late(lab, extra, more=None):      # hidden values of the words, uniform among those that give the messages on the shifted polynomial
        gone = [c for c in g.C + extra if c in P]; Us = hidden(); es = ent(lab, Us)
        shift = lambda l: sum(lag(list(sig) + gone, sig[s], l) * (named[s] - val[s]) for s in range(k)) % p
        who = [l for (lb, l) in sent if lb == lab and l not in g.C]
        known = lambda l: sum(co(U, e, l) * g.get("w", lab, U, e) for _, U, e in ent(lab, [U for U in SETS if U not in Us])) % p
        sol = solve([[co(U, e, l) for _, U, e in es] for l in who], [(sent[lab, l] - form(l) - shift(l) - known(l)) % p for l in who], g.new) if who else np.array([g.new() for _ in es])
        if sol is None: return None
        if more: return (form(more) + shift(more) + known(more) + sum(co(U, e, more) * x for (_, U, e), x in zip(es, sol))) % p
        return {("w",) + e: x for e, x in zip(es, sol) if extra[0] not in e[1]}
    def delta(a, l):
        j, lab, t, e = a
        if t is None: return (pt(("x", 0), 0, l) + word(lab, e, l)) % p      # a cheater reads a wire and the word of another party
        fm = sum(lag(sig, sig[s], j) * pt(("x", s), s, l) for s in range(k)); mu = pt(("m", j), 0, l, [U for U in SETS if j not in U])
        return (2 * (fm - mu - acct[a]["in"]) + 3 * (mu + acct[a]["in"] + word(lab, j, l) - sent[lab, j])) % p
    veil = lambda a, l: pt(("v", a), 0, l, [U for U in SETS if a[0] in U])
    def veils(j):
        for a in acct:
            Us = [U for U in hidden() if a[0] in U and j not in U]
            if a[0] == j or not Us: continue
            rest = pt(("v", a), 0, j, [U for U in SETS if a[0] in U and U not in hidden()])
            sol = solve([[phi(U, 0, j) for U in Us]], [(acct[a]["R"][j] - delta(a, j) - rest) % p], g.new)
            for U, x in zip(Us, sol): g.T[("v", a), U] = x
    for step in plan:
        if isinstance(step, int):
            j = step
            if not real:
                if "order" in drop:
                    keep = dict(g.T); veils(j); g.T = {x: y for x, y in g.T.items() if x in keep or x[0] != "w"}
                for lab in "AB":
                    got = late(lab, [j])
                    if got is None: return None
                    g.T |= got
                for a in acct:
                    if a[0] == j and a[2] and "mask" not in drop:
                        Us = g.over(j); rest = pt(("m", j), 0, j, [U for U in SETS if j not in U and U not in Us])
                        for U, x in zip(Us, solve([[phi(U, 0, j) for U in Us]], [(form(j) - acct[a]["in"] - rest) % p], g.new)): g.T[("m", j), U] = x
                if "order" not in drop: veils(j)
            Us = g.over(j)
            g.show(*[g.get(("x", s), U) for s in range(k) for U in Us], *[g.get("w", *e) for lab in "AB" for e in ent(lab, Us)])
            g.show(*[g.get(("m", l), U) for l in H for U in Us if l not in U])
            g.C.append(j)
            for a in acct: g.show(*[g.get(("v", a), U) for U in SETS if a[0] in U and j not in U and set(g.C[:-1]) <= set(U)])
            continue
        if step[0] == "send":
            for l in step[2]:
                if l in g.C: continue
                sent[step[1], l] = (form(l) + word(step[1], l)) % p if real else late(step[1], [], l)
                g.show(sent[step[1], l])
            continue
        if step[0] == "account":
            j = step[1]
            if j in g.C or ("A", j) not in sent: continue
            a = (j, "A", True, None); acct[a] = {"in": (form(j) - pt(("m", j), 0, j, [U for U in SETS if j not in U])) % p if real else g.new()}; g.show(acct[a]["in"])
        else:
            if not g.C: continue
            a = (g.C[0], "A", None, step[1]); acct[a] = {}
        g.show(*[g.get(("v", a), U) for U in SETS if a[0] in U and U not in hidden()])
        if real: R = {l: (delta(a, l) + veil(a, l)) % p for l in H}
        else:
            fix = {c: (delta(a, c) + veil(a, c)) % p for c in g.C} | ({} if a[0] in g.C else {a[0]: np.zeros(W, np.int64)})
            for l in H:
                if len(fix) <= f and l not in fix: fix[l] = g.new()
            R = {l: sum(lag(list(fix), c, l) * x for c, x in fix.items()) % p for l in H}
        acct[a]["R"] = R; g.show(*[R[l] for l in H if l not in g.C and l != a[0]])
    return g.view + list(named)


print("\n2. Words, masks of accounts and veils that are set late")
for P, k, steps in ((H, 3, [("send", "A", (1, 2, 3)), ("send", "B", (7,)), ("send", "A", (4, 5)), ("account", 1), ("summary", 2), ("send", "A", (6,))]),
                    ((1, 2, 3, 4, 5), 1, [("send", "A", (1, 2)), ("account", 1), ("send", "A", (3, 4)), ("summary", 3), ("send", "A", (5,)), ("account", 4)])):
    a, n, _ = count(steps, ((1, 2), (5, 1), (6, 7), (7, 4)), lambda pl: words("real", pl, P, k), lambda pl: words("late", pl, P, k))
    check(f"{len(P)} senders on {k} slots: {a} of {n} views equal the real ones, on dummy values", a == n)
    for name, text in (("order", "veils set before words"), ("mask", "the mask of the prover left as drawn")):
        a, n, h = count(steps, ((1, 2),), lambda pl: words("real", pl, P, k), lambda pl: words("late", pl, P, k, (name,)))
        check(f"control, {text}: {n - a - h} of {n} views differ, and {h} games halt", a + h < n)
hid = lambda v, k: rank(v) - rank(v[:-k]) == k
P5 = (1, 2, 3, 4, 5)
check("a value stays hidden while one honest sender lags, also after two falls outside the senders; control: not if the word is zero at a holder outside them",
      hid(words("real", [("send", "A", (1, 2, 3, 4)), 6, 7], P5, 1), 1) and not hid(words("real", [("send", "A", (1, 2, 3, 4)), 6, 7], P5, 1, outside=True), 1))


# ---- 3. A tally, read at the time at which party 1 takes its root
def tally(C, opened, committed, revealed, stand, d):
    g = Game(); g.C = list(C)
    D = lambda l: (d + 3 * l + 5 * l * l) % p      # the points of the tested wire, with the value d
    w = lambda l: sum(zero([0] + list(U), l) * pow(l, e, p) * g.get("w", U, e) for U in SETS for e in range(N - 1 - f)) % p
    b = lambda l: sum(phi(U, 0, l) * g.get("b", U) for U in SETS) % p
    m = lambda l: lag(H, l, 0) * (b(l) * D(l) + w(l)) % p
    view = [g.get("b", U) for U in SETS if U not in g.over()] + [g.get("w", U, e) for U in SETS if U not in g.over() for e in range(N - 1 - f)]
    view += [b(l) for l in opened] + [w(l) for l in opened if l in committed] + [m(l) for l in revealed] + [np.zeros(W, np.int64)]
    return rank(view + [sum(m(l) for l in stand) % p]) > rank(view)


rng, seen, good, over = np.random.default_rng(1), 0, 0, []
pick = lambda xs, c: [x for x in xs if rng.random() < c]
while seen < 300:
    C = pick(H[1:], .2)[:f]; hon = [l for l in H[1:] if l not in C]
    com = [1] + pick(hon, .9); op = pick(hon, .2); rev = pick(com[1:], .6); st = [1] + pick(com[1:], .8); d = int(rng.integers(2))
    no = d or len(com) <= len(hon) or any(l not in rev and l not in st and l not in op for l in com[1:])
    if not no: continue
    if len(C) + len(op) <= f: seen += 1; good += tally(C, op, com, rev, st, d)
    elif d and len(com) > len(hon): over.append(tally(C, op, com, com[1:], com, d))
print("\n3. Tallies")
check(f"where the party may not pass, the sum under its root is uniform given the view in {good} of {seen} settings with at most two parties fallen or opened", good == seen)
check(f"control: with three or more the sum on a false wire is known in {over.count(False)} of {len(over)}, so the lock must stop such a batch", over and not any(over))


# ---- 4. Claims in the clear after an echo, as in robust Serac
def claims(mode, plan):
    g = Game(); O, S = (1, 2, 3), (1, 2, 3, 4, 5)
    pt = lambda n, l: sum(phi(U, 0, l) * g.get(n, U) for U in SETS) % p
    val = lambda n: sum(g.get(n, U) for U in SETS) % p
    named = val("x") if mode in ("real", "swap") else g.new()
    off, mark, msg, said = {}, SETS[0], {}, False
    held = lambda l: (pt("x", l) + sum(phi(U, 0, l) * x for U, x in off.items())) % p
    def pads(j):      # pads of honest pairs, uniform among those that give the messages; a shift in a pad lies with a sender that stays
        hon = sorted((l for l in O if l not in g.C), key=lambda l: l != j); es = list(combinations(sorted(hon), 2))
        for e in es: g.T.pop(("pad", 0) + e, None)
        rhs = [(msg[l] - lag(O, l, 0) * (held(l) if mode == "offset" else pt("x", l)) - sum((1 if l < c else -1) * g.get("pad", 0, min(l, c), max(l, c)) for c in O if c in g.C)
                - (0 if mode == "offset" or l != hon[-1] else named - val("x"))) % p for l in hon]
        sol = solve([[(1 if l == e[0] else -1 if l == e[1] else 0) % p for e in es] for l in hon], rhs, g.new) if es else []
        for e, x in zip(es, sol): g.T[("pad", 0) + e] = x
    for step in plan:
        if isinstance(step, int):
            j = step; V = g.over(has=(j,))[0]
            if mode == "swap" and j not in mark: g.T["x", mark], g.T["x", V], mark = g.get("x", V), g.get("x", mark), V
            for U in [U for U in off if j not in U]:
                x = off.pop(U); g.T["x", U] = (g.get("x", U) + x) % p; g.T["x", V] = (g.get("x", V) - x) % p; off[V] = (off.get(V, 0) + x) % p
            if mode in ("offset", "pad", "swap") and msg and not said: pads(j)
            g.show(*[g.get("x", U) for U in g.over(j)], *[g.get("pad", 0, min(j, l), max(j, l)) for l in sorted(O) if j in O and l != j]); g.C.append(j)
        elif step == "open":
            if mode == "offset": off[g.over()[0]] = (named - val("x")) % p
            hon = [l for l in O if l not in g.C]
            for l in hon: msg[l] = (lag(O, l, 0) * (held(l) if mode == "offset" else pt("x", l)) + g.pad(0, l, O) + (named - val("x") if mode == "pad" and l == hon[-1] else 0)) % p
            g.show(*[msg[l] for l in sorted(msg)])
        else:
            said = True; g.show(*[held(l) for l in S if l not in g.C], *[g.get("pad", 0, *e) for e in combinations(sorted(O), 2)])
    return g.view + [named]


print("\n4. Pads and points of a row that all signers claim after an echo")
PAIRS = ((1, 2), (3, 6), (4, 1), (6, 7))
for mode, text, steps, want in (("offset", "an offset on the wire", ["open", "claim"], True), ("pad", "control, the shift in a pad", ["open", "claim"], False), ("pad", "with no claim the shift in a pad serves", ["open"], True),
                                ("swap", "control, a marked piece that moves by swaps", ["open", "claim"], False), ("swap", "with no claim a swap serves", ["open"], True)):
    a, n, _ = count(steps, PAIRS, lambda pl: claims("real", pl), lambda pl: claims(mode, pl))
    check(f"{text}: {a} of {n} views equal the real ones", (a == n) == want)



def by_fall(mode, first, other):
    """Two of three openers send, the third falls and closes the place, and all claim pads and points. Another party falls first or last."""
    g = Game(); O = (1, 2, 3)
    pt = lambda l: sum(phi(U, 0, l) * g.get("x", U) for U in SETS) % p
    val = sum(g.get("x", U) for U in SETS) % p; named = val if mode == "real" else g.new(); off = {}
    held = lambda l: (pt(l) + sum(phi(U, 0, l) * x for U, x in off.items())) % p
    def fall(j):
        V = g.over(has=(j,))[0]
        for U in [U for U in off if j not in U]:
            x = off.pop(U); g.T["x", U] = (g.get("x", U) + x) % p; g.T["x", V] = (g.get("x", V) - x) % p; off[V] = (off.get(V, 0) + x) % p
        if j == 3 and mode != "real":
            off[V if mode == "with" else g.over(3)[0]] = (named - val) % p; es = list(combinations(O, 2))
            for e, x in zip(es, solve([[(1 if l == e[0] else -1 if l == e[1] else 0) % p for e in es] for l in (1, 2)], [(msg[l] - lag(O, l, 0) * held(l)) % p for l in (1, 2)], g.new)): g.T[("pad", 0) + e] = x
        g.show(*[g.get("x", U) for U in g.over(j)], *[g.get("pad", 0, l, 3) for l in (1, 2) if j == 3]); g.C.append(j)
    if first: fall(other)
    msg = {l: (lag(O, l, 0) * pt(l) + g.pad(0, l, O)) % p if mode == "real" else g.new() for l in (1, 2)}; g.show(*msg.values())
    fall(3); g.show(*[held(l) for l in H if l not in g.C], g.get("pad", 0, 1, 2))
    if not first: fall(other)
    return g.view + [named]


got = {m: sum(same(by_fall("real", a, o), by_fall(m, a, o)) for a in (0, 1) for o in (4, 5, 6, 7)) for m in ("with", "without")}
check(f"a raise at a closing by a fall: {got['with']} of 8 views equal the real ones; control: {got['without']} if its set lacks the party that falls", got == {"with": 8, "without": 0})


# ---- 5. A bit under a mask with pieces in bits and points in GF(8)
def mul(a, b):
    o = 0
    for i in range(3):
        if b >> i & 1: o ^= a << i
    for i in (4, 3):
        if o >> i & 1: o ^= 0b1011 << (i - 3)
    return o


def bit(mode, plan):
    ph = lambda U, l: mul(mul(l ^ U[0], l ^ U[1]), next(x for x in range(1, 8) if mul(x, mul(*U)) == 1))
    T = {U: 1 << i for i, U in enumerate(SETS)}; b, named = 1 << 21, 1 << (21 if mode == "real" else 22)
    e, off, C, view = fold(xor, T.values(), b), {}, [], []
    over = lambda: [U for U in SETS if set(C) <= set(U)]
    view.append(e)
    for step in plan:
        if step == "bare":
            if mode != "real": off[over()[0]] = b ^ named
            for l in H:
                if l not in C: view += [fold(xor, [x for D in (T, off) for U, x in D.items() if ph(U, l) >> i & 1], e if i == 0 else 0) for i in range(3)]
        else:
            V = next(U for U in over() if step in U)
            for U in [U for U in off if step not in U and mode == "late"]:
                x = off.pop(U); T[U] ^= x; T[V] ^= x; off[V] = off.get(V, 0) ^ x
            view += [T[U] for U in over() if step not in U]; C.append(step)
    cols, base = [sum((x >> i & 1) << r for r, x in enumerate(view + [named])) for i in range(23)], []
    for c in cols:
        for x in base: c = min(c, c ^ x)
        if c: base = sorted([min(x, x ^ c) for x in base] + [c], reverse=True)
    return base


print("\n5. The bare points of a verdict bit")
pl5 = list(plans(["bare"], list(combinations(H, 2)) + [(b, a) for a, b in combinations(H, 2)]))
check(f"an offset that moves piece by piece: {sum(bit('real', x) == bit('late', x) for x in pl5)} of {len(pl5)} views equal the real ones", all(bit("real", x) == bit("late", x) for x in pl5))
check(f"control, no move: {sum(bit('real', x) != bit('stay', x) for x in pl5)} differ", any(bit("real", x) != bit("stay", x) for x in pl5))
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
