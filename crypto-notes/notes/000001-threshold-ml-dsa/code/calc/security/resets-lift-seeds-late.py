"""Late approval for Frazil: losses, terms and two toys (section 4 of proofs/resets-lift-seeds-options.md).

Run: python3 resets-lift-seeds-late.py        (about a minute)
All terms are base-2 logarithms. Each test has a control that is seen to fail.
"""
import sys
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, e, exp, log2

bad_checks = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok:
        bad_checks.append(text)


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


print("1. Late approval: bits lost on key-only forgery at Q = 2^65 and alpha = 256")
q = 8380417
B = lambda n, k2, v2: 3140 / ((v2 / 3) ** 0.5 * 12 * k2 * q / 2 ** n)
ROWS = {"3": (9.13 * B(17, 43, 8), -42.4), "2": (9.12 * B(18, 86, 8), -39.4), "2s": (9.14 * B(17, 44, 6.8), -41.0)}


def loss(row, k, late):
    lam, et = ROWS[row]
    p0, a = exp(-lam), 256
    eps = 2 ** et + 2.0 ** -52 + 2 * 2 ** -68.1
    big = 1.01 * p0 * (2 * 2 ** -61.4 / a + 2 ** -68.1 + a * eps ** 2 * (1 + p0 / 2 / (1 - p0)))
    return 2.0 ** 65 * big * log2(e) + k / a + (-(1 - 1 / a) * log2(1 - p0) if late else 0)


check("the least chance of a hidden refusal is %.4f (printed: above 0.412)" % min(1 - exp(-r[0]) for r in ROWS.values()), min(1 - exp(-r[0]) for r in ROWS.values()) > 0.412)
w0 = {k: max(loss(r, k, False) for r in ROWS) for k in (128, 192)}
w1 = {k: max(loss(r, k, True) for r in ROWS) for k in (128, 192)}
check("control: with no late approval the loss is %.2f and %.2f (printed 0.71 and 0.96)" % (w0[128], w0[192]), 0.66 < w0[128] <= 0.71 and w0[192] <= 0.96)
check("static, late: %.2f and %.2f (printed 2.0 and 2.24)" % (w1[128], w1[192]), w1[128] <= 2.0 and w1[192] <= 2.24)
for N, f in ((4, 1), (13, 4), (25, 8), (25, 12)):
    x = log2(comb(N, f)) / 256 + log2(1.0018)
    print("  %d; %d under falls, no guess: %.2f and %.2f; the guess costs %.1f more than the static loss" % (N, f, ceil((w1[128] + x) * 100) / 100, ceil((w1[192] + x) * 100) / 100, log2(sum(comb(N, j) for j in range(f + 1)))))
slack = add(-380, -512, log2(16 + 2 ** 11) - 867)
check("classical stops on all positions: Q Q_h 2^%.3f fit Q Q_h 2^-379" % slack, slack <= -379)
check("control: at a mass of 2^-385 for a point they do not", add(-380, -512, log2(16 + 2 ** 11) - 385) > -379)
for Q in (96, 128):
    s = add(Q, 100)
    print("  Q = 2^%d: s omega+ = 2^%.1f (s omega = 2^%.1f with live positions only), s omega0 = 2^%.1f" % (Q, s + 65 + add(-512, -623), s + 65 + add(-512, -627), s + 65 - 623))

print("2. The hidden verdict against a reader of all tables: a list of three positions that never opens, values modulo 5")


def armed_at_best(mode, p0=Fraction(3, 5), m=5, n=3):
    """The largest chance that the position which the view names is armed. The view is the table after the closing (it was 0 before)."""
    mass = {}
    for bits in product((0, 1), repeat=n):
        pb = Fraction(1)
        for b in bits:
            pb *= p0 if b else 1 - p0
        live = [all(b == 0 for b in bits[:i]) for i in range(n)]
        for vals in product(range(m), repeat=n):
            table = tuple(v if (mode != "live only" or live[i]) else 0 for i, v in enumerate(vals))
            view = table + ((bits[0],) if mode == "verdict early" else ())
            cell = mass.setdefault(view, [Fraction(0)] * (n + 1))
            cell[n] += pb / m ** n
            for i in range(n):
                if live[i] and bits[i]:
                    cell[i] += pb / m ** n
    return sum(max(c[:n]) for c in mass.values()), max(max(c[:n]) / c[n] for c in mass.values())


mean, worst = armed_at_best("all")
check("all positions written: armed with chance %s on each view (p0 = 3/5)" % worst, worst == Fraction(3, 5))
mean, worst = armed_at_best("live only")
check("control: live positions only, up to %.3f on a view" % worst, worst > Fraction(3, 5))
mean, worst = armed_at_best("verdict early")
check("control: the verdict shows early, up to %s" % worst, worst == 1)

print("3. Items of a list that has closed and not opened, in two rounds; a bad party falls or is hit at any time")


def crossing(M, T, budget, lists, bits, forget=True):
    """Is there a schedule in which an attempt of a closed, unopened list is live in another closed list?"""
    A = len(bits)
    live = []
    for S, pos in lists:
        out = []
        for a in pos:
            out.append(a)
            if bits[a]:
                break
        live.append(out)
    start = (tuple((0,) * A for _ in range(M)), (frozenset(),) * len(lists), (frozenset(),) * len(lists), frozenset(), frozenset())
    seen, todo = {start}, [start]
    while todo:
        mark, joined, sent, bad, opened = todo.pop()
        closed = [x for x, (S, pos) in enumerate(lists) if joined[x] and set(S) - bad <= joined[x]]
        for x in closed:
            if x not in opened and any(set(live[y]) & set(lists[x][1]) for y in closed if y != x):
                return True
        acc = {live[x][-1] for x in opened if bits[live[x][-1]]}
        nxt = [(mark, joined, sent, bad, opened | {x}) for x in closed if x not in opened and set(lists[x][0]) - bad <= sent[x]]
        for i in range(M):
            if i in bad:
                continue
            if len(bad) < budget:
                nxt.append((mark, joined, sent, bad | {i}, opened))
            for x, (S, pos) in enumerate(lists):
                put = lambda t, v: t[:x] + (v,) + t[x + 1:]
                if i in S and i not in joined[x] and all(mark[i][a] == 0 for a in pos):
                    m = mark[:i] + (tuple(x + 1 if a in pos else mark[i][a] for a in range(A)),) + mark[i + 1:]
                    nxt.append((m, put(joined, joined[x] | {i}), sent, bad, opened))
                holds = i in joined[x] and all(mark[i][a] == x + 1 for a in pos)
                if holds and i not in sent[x]:
                    nxt.append((mark, joined, put(sent, sent[x] | {i}), bad, opened))
                if holds and i in sent[x]:
                    for k, a0 in enumerate(pos):
                        if a0 in acc:
                            free = pos[k + 1:] if forget else pos[k:]
                            m = mark[:i] + (tuple((0 if a in free else 9) if a in pos else mark[i][a] for a in range(A)),) + mark[i + 1:]
                            nxt.append((m, joined, sent, bad, opened))
        for st in nxt:
            if st not in seen:
                seen.add(st)
                todo.append(st)
    return False


def families(M, T, k, A, sets=None):
    pos = [w for r in (1, 2) for w in permutations(range(A), r)]
    one = [(S, w) for S in (sets or combinations(range(M), T)) for w in pos]
    first = [x for x in one if x[0] == tuple(range(T)) and x[1] == (0, 1)]
    return [(a,) + r for a in first for r in combinations_with_replacement(one, k - 1)]


def any_cross(M, T, budget, fam, A, forget=True):
    return any(crossing(M, T, budget, L, bits, forget) for L in fam for bits in product((0, 1), repeat=A))


fam2 = families(4, 3, 2, 3)
fam3 = [L for L in families(4, 3, 3, 3, [(0, 1, 2), (0, 1, 3), (1, 2, 3)]) if L[1][0] != L[2][0] and len(L[1][1]) + len(L[2][1]) == 4 and 2 in L[1][1] + L[2][1]]
check("3 of 4, one bad party: no crossing in %d families of two lists and %d of three, for all bits" % (len(fam2), len(fam3)), not any_cross(4, 3, 1, fam2, 3) and not any_cross(4, 3, 1, fam3, 3))
check("control: two bad parties", any_cross(4, 3, 2, fam2, 3))
check("control: 3 of 5, where 2T - M = 1", any_cross(5, 3, 1, families(5, 3, 2, 2), 2))
check("control: a showing frees its own position too", any_cross(4, 3, 1, fam2, 3, False))

print("%d checks failed" % len(bad_checks))
sys.exit(1 if bad_checks else 0)
