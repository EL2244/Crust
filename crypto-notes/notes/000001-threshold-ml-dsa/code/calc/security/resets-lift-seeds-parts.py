"""Unseen parts in the sealed engine: terms, and three small checks (section on parts of proofs/resets-lift-seeds-options.md).

Run: python3 resets-lift-seeds-parts.py
Letters and formulas are those of resets-lift-seeds-terms.py, which lies beside this file. All terms are base-2 logarithms.
"""
import random
from itertools import combinations
from math import comb, log2
from pathlib import Path

src = (Path(__file__).resolve().parent / "resets-lift-seeds-terms.py").read_text().split("\ncontrols()\n")[0]
T = {"__name__": "terms"}
exec(src, T)
add, up, Setting, CALL, TREE, STEP8, LQ, LP, q = (T[k] for k in "add up Setting CALL TREE STEP8 LQ LP q".split())
EPS1, EPS2 = add(-9 * LQ, -20 * LP), log2(q + 1) + 43 - 256
fails = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        fails.append(text)


def cc(eps, nb, parts, Q, D, n, delta=-512):
    """The rule Closed chain for nb names with 2^parts parts each."""
    s = add(Q, n)
    return 2 * add((nb + add(eps, s + delta)) / 2, 1 + (D + Q + add(1 + s, 2 * parts + nb) + delta) / 2, n + (add(s, parts + nb) + delta) / 2)


def coins(s, nr, delta=-512):
    return add(*[cc(log2(1.02 * nr) + e, s.nb, 12, s.Q, s.D, s.n, delta) for e in (EPS1, EPS2)])


def rows(parts):
    """Nunatak and Serac's first kind under falls and static, with or without parts."""
    T["W"] = 2**26 if parts else 2**20
    out = []
    for N, f in ((5, 2), (17, 8), (25, 12), (25, 8)):
        for D in (40, 64):
            s = Setting(N, f, D)
            s.falls()
            tag = 76 + add(-11 * LQ, -256)
            if parts:   # the closed chain takes the place of the term for opened coins
                s.circ = lambda nr=1, s=s: add(s.t + add(-256, -256, -11 * LQ), coins(s, nr), -256)
            nun = s.wf(s.luck([CALL["cores"], TREE], s.nr), add(s.circ(s.nr), tag))
            ser = s.wf(s.luck([CALL["Serac"], TREE, STEP8], s.nr), add(s.circ(s.nr), tag, s.n - 11 * LQ), 1 + (D + s.Q - 11 * LQ) / 2)
            sta = add(s.luck([CALL["cores"], TREE]), s.static(N, e=tag))
            sts = add(s.luck([CALL["Serac"], TREE, STEP8]), s.static(N, x=1 + (D + s.Q - 11 * LQ) / 2, e=add(tag, s.n - 11 * LQ)))
            out.append((N, f, D, sta, nun, ser, sts))
    T["W"] = 2**20
    return out


print("1. Terms at Q = 2^128, n = 2^100, 2^62 names, 2^12 parts in a batch")
s = Setting(25, 12, 64)
check("control: with one reading the coins give %.3f behind hashes, as the plain file prints (-127.971)" % (x := coins(s, 1)), abs(x + 127.971) < 0.001)
for N, f in ((5, 2), (17, 8), (25, 12), (25, 8)):
    s = Setting(N, f, 64)
    print("  %d of %d, %d readings: coins %.2f with all parts seen, %.2f behind hashes" % (f, N, s.nr, log2(1.02 * s.nr) + s.nb + add(EPS1, EPS2), coins(s, s.nr)))
check("control: with hashes of 32 bytes the coins are void (%s)" % up(x := coins(Setting(25, 12, 64), 13, -256)), x > 0)
moved = max(abs(a - b) for u, v in zip(rows(False), rows(True)) for a, b in zip(u[3:], v[3:]))
check("static and under falls, Nunatak and Serac's first kind move by 2^%.1f bit at most" % log2(max(moved, 1e-300)), moved < 2.0 ** -40)
check("control: the rows without parts are those of the sealed lift (%s, %s)" % (x := (up(rows(False)[5][4]), up(rows(False)[5][3]))), x == ("-51.1", "-54.9"))
print("  the plain form with carriers and parts in batches, classical, 2^128 calls: the second luck under the guess")
for N, f in ((5, 2), (17, 8), (25, 12), (25, 8)):
    lam, nr = log2(sum(comb(N, j) for j in range(f + 1))), T["readings"](N, f)
    print("    %d of %d: %s" % (f, N, up(lam + log2(nr) + add(128 + CALL["cores"], 62 + T["LINK"]))))

P = 101
inv = lambda a: pow(a, -1, P)


def lag(pts, j, x=0):
    r = 1
    for l in pts:
        if l != j:
            r = r * (x - l) * inv(j - l) % P
    return r


def phi(Z, x):
    r = 1
    for z in Z:
        r = r * (x - z) * inv(-z) % P
    return r


print("2. The sum of the standing senders on each filling (five holders, f = 2, a linear place on a kept wire)")
rnd = random.Random(1)
H, F = [1, 2, 3, 4, 5], 2
sets = list(combinations(H, F))
point = lambda pc, j: sum(v * phi(U, j) for U, v in pc.items() if j not in U) % P
good = bad = total = 0
for Z in sets:
    for panel in combinations(H, F + 1):
        for k in range(F + 1):
            for C in combinations(panel, k):
                mu, mask = ({U: rnd.randrange(P) for U in sets} for _ in range(2))
                e, fill, c = rnd.randrange(P), rnd.randrange(P), rnd.randrange(1, P)
                term = lambda j, r: lag(panel, j) * (c * (point(mu, j) + r * phi(Z, j)) - point(mask, j)) % P
                shown = sum(term(j, e) for j in panel if j not in C) % P
                tau = (c * (sum(mu.values()) + fill) - sum(mask.values())) % P
                same = shown == (tau - sum(term(j, fill) for j in C)) % P
                if all(j in Z for j in panel if j not in C):
                    total += 1
                    good += same
                elif fill != e:
                    bad += not same
check("all standing senders in Z: the sum fits each filling in %d of %d cases" % (good, total), good == total > 0)
check("control: with a standing sender outside Z a wrong filling missed in %d cases" % bad, bad > 0)

print("3. The shift of a carrier at Verdict, on values, with one fold")


def play(seed, default, lie):
    """Rows: a kept square in an unseen part, and an opened value that the game replaces. Returns the sum toward a target."""
    r = random.Random(seed)
    a, mu, x0, V, b1, b2 = (r.randrange(P) for _ in range(6))
    w1, w2, c = (r.randrange(1, P) for _ in range(3))
    true = (a * a - mu) % P
    e1 = (true + lie) % P
    tau = lambda e: (c * (mu + e) + a) % P
    X, Y, Z = [w1 * a % P, x0], [a, 0], (w1 * (mu + e1) - w2 * (tau(e1) - V)) % P
    at = lambda v, z: (v[0] + (v[1] - v[0]) * z) % P
    G = lambda z: at(X, z) * at(Y, z) % P
    zeta = r.randrange(3, P)
    Gp = {1: G(1), 2: G(2)}
    Gp[0] = (Z - Gp[1]) % P
    Zn = sum(lag([0, 1, 2], m, zeta) * Gp[m] for m in Gp) % P
    x = at(X, zeta)
    total = (b1 * (at(X, zeta) - x) + b2 * (x * at(Y, zeta) - Zn)) % P
    shift = b2 * lag([0, 1, 2], 0, zeta) * w2 * (V - tau(default(true))) % P
    return (total + shift) % P


n = 2000
check("true view, the default is the true reply: the sum is 0 in %d of %d" % (x := sum(play(i, lambda t: t, 0) == 0 for i in range(n)), n), x == n)
check("control: with 0 as the default it is 0 in %d of %d" % (x := sum(play(i, lambda t: 0, 0) == 0 for i in range(n)), n), x < n // 10)
check("control: with a false reply in the part it is 0 in %d of %d (about 2 in 101 are expected)" % (x := sum(play(i, lambda t: t, 1 + i % 100) == 0 for i in range(n)), n), x < n // 10)

print("4. The filling by defaults, on values: programs of four rounds with three kept places or inputs each, and parts that are seen or not")


def fills(seed, unseen_inputs=False, lie=False):
    """Does the filling give the view, at each time? A place reads two wires of earlier rounds. Parts are seen in any order."""
    r = random.Random(seed)
    start = [r.randrange(P) for _ in range(3)]
    plan = [(t, r.choice(("sum", "product", "input")), r.randrange(3 * t + 3), r.randrange(3 * t + 3), r.randrange(P), r.randrange(P))
            for t in range(4) for _ in range(3)]
    false, order = r.choice([k for k, x in enumerate(plan) if x[1] != "input"]) if lie else None, r.sample(range(12), 12)

    def walk(reply):
        w, out = list(start), []
        for k, (t, kind, a, b, mu, x) in enumerate(plan):
            out.append(reply(k, kind, ({"sum": w[a] + 2 * w[b], "product": w[a] * w[b], "input": x}[kind] - mu) % P))
            w.append((mu + out[-1]) % P)
        return out

    view = walk(lambda k, kind, true: (true + (k == false)) % P)
    return all(walk(lambda k, kind, true: view[k] if k in order[:seen] or kind == "input" and not unseen_inputs else 0 if kind == "input" else true) == view for seen in range(13))


check("true view, no input in a part: the filling is the view at each time in %d of %d programs" % (x := sum(map(fills, range(n))), n), x == n)
check("control: with inputs in parts in %d of %d" % (x := sum(fills(i, unseen_inputs=True) for i in range(n)), n), x < n // 10)
check("control: with a false reply in a part in %d of %d" % (x := sum(fills(i, lie=True) for i in range(n)), n), x == 0)
raise SystemExit(1 if fails else 0)
