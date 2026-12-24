"""Inputs of the codes for many cheaters (proofs/large-lines.md, Tables A and B): holders that take messages, and one play for each row.

Run:  python3 code/calc/variants/large_lines_inputs.py              (under a minute)

Groups of 5 to 200 holders take the printed codes, with the true q and p. Honest runs keep 17 to 22 digits. Most plays on lifts keep 3 to 12 digits, so that a short range shows within a few hundred attempts.
On cores the keys of the plays have 1 to 24 places and challenges have 1 to 3 signs, so margins are 64 to 192. large_lines_full.py plays the rows on the key and on lifts at the sizes of ML-DSA-65.
Each play fails under all rules and works with the rule of its row dropped.
"""
import sys
from functools import partial

from _inputs_kit import controls
from _lines_inputs import *


def cores(code, f, widths, k=2, N=None, use="block", **more):
    N = N or max(dealers(code), 2 * f + 1)
    return dict(dict(N=N, f=f, S=list(range(N - f - 1, N)), use=use, code=code, m=Q, turns=[list(range(dealers(code)))], places=[(0, l) for l in range(k)], widths=list(widths),
                     r=max(5, min(11, widths[-1] + 4)), r2=min(11, widths[-1] + 4), eta=4, tau=min(3, k)), **more)


def exact(code, f, use, k=None, m=None, **more):
    m = m or (P if use == "digit" else Q)
    return dict(cores(code, f, [23], k or len(shape(code)[0]), use=use), **dict(dict(m=m, n=(m - 1).bit_length(), folds=1, private=False, widths=None), **more))


def readers(code, word, N=None):
    """The dealers that a sum of lines reads."""
    M, row = dealers(code), sum(a * shape(code)[0][l] for l, a in word.items())
    return sorted({c % M % (N or M) for c in np.flatnonzero(row)})


def heavy(code, f, k=2):
    """The f dealers with the most weight in the first k lines."""
    M = dealers(code); load = abs(shape(code)[0][:k]).sum(0).reshape(-1, M).sum(0)
    return sorted(np.argsort(-load, kind="stable")[:f].tolist())


def far(B, G, col):
    """All digits under the last width are ones, or zeros under a minus sign."""
    if min(G["widths"]) > 23: return 1023
    low = (1 << 23 - min(G["widths"])) - 1
    return B & ~low if G["E"][[l for _, l in G["places"]], col].min() < 0 else B | low


def key(n, P, corrupt, **more):
    g = Group(n, P, corrupt)
    if rid := g.batch(**more): g.sign(rid)
    return n.fixes() > 0


def lift(n, P, count=300, J=None, shift=None, **copy):
    g = Group(n, P, heavy(P["code"], P["f"], len(P["places"])), far); n.shift = shift or {}
    for _ in range(count):
        rid = g.batch(J=J)
        if not rid: return False
        g.sign(rid, **copy)
        if "false lift" in n.seen: return True


def signs(n, P, corrupt=True):
    g, done = Group(n, P, heavy(P["code"], P["f"]) if corrupt else (), far), 0
    for turn in range(40):
        rid = g.batch(turn % P["N"]); done += bool(rid) and g.sign(rid)
        if done == 2: return n.seen == {"released"} and n.fixes() == 0


def refused(n, P): return not signs(n, P, False) and any(r[1] == "take" for r in n.refused)


def values(n, P, corrupt=(), high=False, count=1, top=None):
    """Batches of exact lines. Gives (passed, some output is false, the view fixes a sum on the hidden values)."""
    g, m, false, passed = Group(n, P, corrupt, high=high), P["m"], False, 0
    for turn in range(count):
        n.key = n.secret(len(P["places"]))
        true = [int(v) for v in n.rng.integers(0, top or m, len(n.key))] if P["use"] != "key" else [sum(int(s) << 4 * i for i, s in enumerate(n.rng.integers(0, 9, 5))) for _ in n.key]
        for x, v in zip(n.key, true): n.num[next(iter(x.c))] = v
        rid = g.batch(secret=None if P["use"] == "digit" else [x + ((1 << 20) - 8191) * (P["use"] == "key") for x in n.key])
        if not rid: break
        passed += 1
        for (t, fold), x, row in zip(n.out[rid], true, n.rows(rid)):
            h = fold % 1024 >> 6
            false |= {"digit": h and (n.val(row) + 3 - 64 * h) % m != fold % 64, "key": fold % (1 << 20) != x, "round": t != x}[P["use"]]
    return passed == count, bool(false), n.fixes() > 0


false = lambda P, **a: lambda n: values(n, P, **a)[1]
shows = lambda P, **a: lambda n: values(n, P, **a)[2]
stalls = lambda P, at="verdict": lambda n: not values(n, P)[0] and any(r[1] == at for r in n.refused)
true = lambda P, **a: lambda n: values(n, P, **a) == (True, False, False)
TWO8, FOUR11, WEAK = times(ones(2), C8), times(FOUR, INNER), lines(25, [11], [1, 1, 17])
W8, ALL = [18] * 3, list(range(25))
nine = readers(C8, {0: 1})
twice = [nine[0] if j == nine[1] else j for j in ALL]
wrap = next(l for l in ALL if len(readers(C8, {l: 1}, 24)) == 8)
odd = sorted({c % 25 for c in np.flatnonzero(shape(C8)[0][:3].sum(0) % 2)})
full = lambda n: (1 << 9) - 1
named = [j for p, j in sorted(zip(nine + [p for p in ALL if p not in nine], [0] + list(range(8)) + list(range(8, 24))))]

HONEST = [partial(signs, P=x) for x in (cores(C8, 8, [19, 18, 17], 24), cores(C8, 5, W8, 24, N=30), cores(C11, 11, [20, 19, 18, 17], 24), cores(INNER, 11, [20, 19, 18, 17], 24), cores(C16, 16, [22, 21, 20, 19, 18], 48, N=50),
          cores(C23, 21, [20] * 5, 64), cores(C33, 33, [22, 21, 20, 19, 18], 96, N=100), cores(TWO8, 17, [20] * 4, 24), cores(FOUR11, 35, [21] * 5, 48), cores(ones(12), 11, [19], 1, N=25), cores(FOUR, 2, [17]),
          cores(C11, 11, [20, 19, 18, 17], 24, use="nonce"), cores(INNER, 11, [20, 19, 18, 17], 24, use="plain", b2=12), cores(C8, 8, W8, places=[(g, l) for g in range(2) for l in range(12)], turns=[ALL, ALL[::-1]]))]
HONEST += [true(exact(C11, 11, "digit"), corrupt=heavy(C11, 11), high=True, count=20), true(exact(C16, 16, "digit", folds=2), corrupt=heavy(C16, 16), high=True, count=10), true(exact(C33, 33, "round", folds=2, private=True), corrupt=heavy(C33, 33)),
           true(exact(INNER, 11, "round"), corrupt=heavy(INNER, 11)), true(exact(INNER, 11, "round", m=P, k=20), corrupt=heavy(INNER, 11)), true(exact(ones(127), 63, "key"), corrupt=range(63), high=True, count=8),
           true(exact(FOUR11, 35, "key"), corrupt=heavy(FOUR11, 35), high=True), true(exact(FOUR, 2, "key"), corrupt=(0, 3), high=True, count=20), true(exact(ones(9), 8, "round", private=True), corrupt=range(8))]

TABLE = [
    ("printed", "A2, a code of the family that is not printed: the key", [partial(key, P=cores(WEAK, 8, W8, 24), corrupt=readers(WEAK, {0: 1}))]),
    ("for f", "A2, the code for 8 beside 9: the key", [partial(key, P=cores(C8, 9, W8, 24), corrupt=nine)]),
    ("modulus", "A2, the code for 8 modulo 2: seven dealers read a sum of three hidden bits", [shows(exact(C8, 8, "round", m=2), corrupt=odd)]),
    ("ones past f", "A2, the code of ones on f dealers: the key", [partial(key, P=cores(ones(8), 8, [18], 1), corrupt=range(8))]),
    ("tested in key generation", "A2, no test in key generation: five coefficients show", [shows(exact(ones(8), 8, "key"), corrupt=range(8)), shows(exact(C8, 9, "key"), corrupt=nine)]),
    ("E formed", "A3, a matrix beside the chain: the key", [partial(key, P=cores(C8, 8, W8, 24, E=np.eye(25, 50, dtype=np.int64)), corrupt=range(8))]),
    ("inner words", "A3, one inner word and the weight 9 for the form with x1 inside: a false lift", [partial(lift, P=cores(INNER, 11, [7] * 4))]),
    ("nc on adders", "A3, no complement counted: a false lift", [partial(lift, P=cores(FOUR, 2, [4], places=[(0, 1)], tau=1)), partial(lift, P=cores(FOUR11, 35, [8] * 5, places=[(0, 25), (0, 26)]), count=60)]),
    ("off formed", "A3, no constant for the complement: false bits pass", [false(exact(FOUR, 2, "key"))]),
    ("size, distinct in the profile, distinct at the request", "A4 and B3, 25 positions among 24 holders: the key", [partial(key, P=cores(C8, 8, W8, 24, N=24, turns=[[j % 24 for j in ALL]], places=[(0, (wrap + i) % 25) for i in range(24)]), corrupt=readers(C8, {wrap: 1}, 24))]),
    ("distinct in the profile, distinct at the request", "A4 and B3, two positions at one holder: the key", [partial(key, P=cores(C8, 8, W8, 24, turns=[twice]), corrupt=[j for j in nine if j != nine[1]])]),
    ("one line", "A5, a place with no line: the key", [partial(key, P=cores(C8, 8, W8, places=[(0, 0), (0, 1), None], tau=3), corrupt=())]),
    ("one place", "A5, a line at two places: the key", [partial(key, P=cores(C8, 8, W8, places=[(0, 0), (0, 1), (0, 0)], tau=3), corrupt=())]),
    ("count of widths", "A6, two widths for three adders: a false lift", [partial(lift, P=cores(C8, 8, [6, 6]))]),
    ("equal widths", "A6, falling widths on a product: a false lift", [partial(lift, P=cores(TWO8, 17, [8, 7, 6, 5]), count=100)]),
    ("not rising", "A6, widths that rise: a false lift", [partial(lift, P=cores(C8, 8, [5, 7, 7]))]),
    ("last width", "A6, a last width under r2 - 4: a false lift", [partial(lift, P=cores(C8, 8, [12, 12, 3], 1, r=9, r2=9), J=full)]),
    ("r2 of cores", "A6, r2 read as the first shift: all refuse the rows for 64 and 100", [partial(refused, P=cores(C23, 21, [20] * 5, 8)), partial(refused, P=cores(C33, 33, [21] * 5, 8, N=100))]),
    ("b2 in the plain form", "A6, a last width under b2: a false lift", [partial(lift, P=cores(C8, 8, [12, 12, 3], 1, use="plain", b2=9), count=600)]),
    ("widths by adder", "A7, widths counted by factors: a false lift", [partial(lift, P=cores(C11, 11, [12, 11, 10, 4]))]),
    ("ranges formed", "A7, ranges from the profile: a false lift", [partial(lift, P=cores(C8, 8, [7] * 3, ranges=(0, 0))), partial(lift, P=cores(C8, 8, [7] * 3, use="nonce", ranges=(0, 0)))]),
    ("window formed", "A8, a window with no margin: a false lift", [partial(lift, P=cores(ones(3), 2, [6], 1, eta=30000, places=[(g, 0) for g in range(3)], tau=3))]),
    ("weight bound", "A9, the weight 33 on one fold, or 200 in key generation: a false digit or false bits pass",
     [false(exact(C16, 16, "digit"), corrupt=heavy(C16, 16, 8), high=True, count=20), false(exact(ones(200), 66, "key", places=[(g, 0) for g in range(12)]), corrupt=range(66), high=True, count=3)]),
    ("no inner x1", "A9, x1 inside under a private reply: an honest batch fails its ties", [stalls(exact(INNER, 11, "round", private=True))]),
    ("x1 absorbs", "A10, x2 absorbs in the code for 16, where its columns have no inverse: an honest batch ends", [stalls(exact(C16, 16, "round", folds=2), "enter")]),
    ("dealers formed, distinct at the request", "B3, the request names dealers: the key", [partial(key, P=cores(C8, 8, W8, 24), corrupt=range(8), dealers=named)]),
    ("position names the vector", "B4, one residue for the numbers of a dealer: the key", [partial(key, P=cores(C8, 8, W8, 24), corrupt=range(8))]),
    ("position names the group", "B4, one residue for two groups: the key", [partial(key, P=cores(C8, 8, W8, places=[(0, 0), (1, 0), (0, 1)], tau=3), corrupt=())]),
    ("a tie for each line", "B5, two shifts that cancel under one tie: a false lift", [partial(lift, P=cores(C8, 8, W8), shift={0: Q // 5, 1: Q - Q // 5}, count=40)]),
    ("u in the last adder", "B6, the bits of a nonce in the first adder: a false lift", [partial(lift, P=cores(C8, 8, W8, 24, use="nonce"), count=5)]),
    ("all digits", "B6, exact lines that drop digits: false values pass", [false(exact(C8, 8, "round", widths=[19, 18, 17]))]),
    ("inverse", "B7, the columns take the difference with no inverse: an honest batch fails its ties", [stalls(exact(INNER, 11, "round"))]),
    ("ranges from the profile", "B9, ranges from a message: a false lift", [partial(lift, P=cores(C8, 8, [7] * 3), ranges=(0, 0))]),
]
IDLE = [
    ("size", "M' <= M", [TABLE[9][2][0]]),
    ("distinct in the profile", "distinct dealers in the profile", [TABLE[10][2][0]]),
    ("distinct at the request", "distinct dealers at the request", [TABLE[10][2][0], TABLE[25][2][0]]),
    ("dealers formed", "formed dealers", [TABLE[25][2][0], partial(key, P=cores(C8, 8, W8, 24), corrupt=range(8), dealers=ALL[::-1])]),
    ("x2 absorbs", "x2 as the vector that absorbs where x1 stands inside",
     [lambda n, P=x: values(n, P, corrupt=heavy(P["code"], P["f"]), high=True, count=3) != (True, False, False) for x in (exact(INNER, 11, "round"), exact(INNER, 11, "round", m=P), exact(FOUR11, 35, "key"))]),
    ("at most 23", "the bound 23 on widths", [partial(lift, P=cores(ones(3), 2, [26], 1, r=11, r2=11), count=200)]),
]

if __name__ == "__main__":
    bad = []
    def check(text, ok): print("ok  " if ok else "FAIL", text, flush=True); ok or bad.append(text)
    controls(check, TABLE, IDLE, HONEST, World)
    B, b = [1023] * 16 + [(1 << 23) - 1 - 16 * 1023], 26      # 17 numbers with true ties and claims
    X, I = sum(Q * (-gamma(x) % 16) + gamma(x) for x in B), sum(index(x, -gamma(x) % 16, b) for x in B)
    up, at23 = lemma3(2, 17, b, [b] * 3)[1], lemma3(2, 17, 23, [23] * 3)[1]
    check("on values, at the width 26 a lift of weight 17 reaches q + %d, past the q + %d of Lemma 3 and under the q + %d of the width 23" % (X - Q * (I >> b) - Q, up, at23), up <= X - Q * (I >> b) - Q < at23)
    print("%d rows with %d plays, %d idle rows, %d honest runs; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(HONEST), len(bad)))
    sys.exit(bool(bad))
