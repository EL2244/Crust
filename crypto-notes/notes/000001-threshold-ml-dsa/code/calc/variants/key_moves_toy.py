"""A toy of the move by the difference (proofs/pingo-key-moves.md, section 3): 5 of 7 to 5 of 7, two corrupt in each, 32 coefficients.

Run: python3 key_moves_toy.py              (seconds)
     python3 key_moves_toy.py --controls   keeps the rule that each play named attack drops; each of these must then fail
Links and blinds are drawn from a generator in place of hashes, apart from the last play, which has hashes and an ideal KEM. The play on the cheaters' seats has no control.
"""
import hashlib
import sys
from itertools import combinations

import numpy as np

Q, N, T, F, D, KEEP = 8380417, 7, 5, 2, 32, "--controls" in sys.argv
rng, failed, inv = np.random.default_rng(7), [], lambda x: pow(int(x) % Q, -1, Q)
SETS = list(combinations(range(1, N + 1), F + 1))
field = lambda *shape: rng.integers(0, Q, (*shape, 8))


def mul(a, b):  # in F_q[X]/(X^8 - 10)
    out = [0] * 15
    for i in range(8):
        for j in range(8):
            out[i + j] += int(a[i]) * int(b[j])
    return np.array([(out[i] + 10 * (out[i + 8] if i < 7 else 0)) % Q for i in range(8)])


def phi(g, x):
    v = 1
    for u in range(1, N + 1):
        v = v if u in g else v * (u - x) * inv(u) % Q
    return v


def weight(s, i, at=0):
    v = 1
    for u in s:
        v = v if u == i else v * (at - u) * inv(i - u) % Q
    return v


dot = lambda gamma, x: np.array([sum(int(a) * int(b) for a, b in zip(gamma[:, k], x)) % Q for k in range(8)])
point = lambda pieces, i, x: sum(phi(g, x) * pieces[g] % Q for g in SETS if i in g and (x == 0 or x in g)) % Q
committee = lambda e: {g: np.rint(rng.normal(0, 7.2 * 1024 * (e / 10)**0.5, D)).astype(np.int64) * inv(1024) % Q for g in SETS}
row = lambda pieces, i, x: point({g: phi(g, i) * p % Q for g, p in pieces.items() if i in g}, i, x)


def move(old, new, s, lie=None, testers=range(1, N + 1), corrupt=(), split=False):
    """One run. Gives (difference, passed, the sum of the O, the two coins, the sum of the old messages). 'lie' is (member, shift of its message)."""
    members = [(0, i) for i in s] + [(1, i) for i in s]
    masks = {p: (rng.integers(0, Q, D), field()) for p in combinations(members, 2)}
    signed = lambda m, k: sum(v[k] if p[0] == m else Q - v[k] for p, v in masks.items() if m in p) % Q
    scale = lambda m: weight(s, m[1]) * (1 if m[0] == 0 else Q - 1) % Q
    u = {m: (scale(m) * row((old, new)[m[0]], m[1], 0) + signed(m, 0)) % Q for m in members}
    r = {m: {g: field() for g in SETS if m[1] in g} for m in members}
    n = {m: (signed(m, 1) - point(r[m], m[1], 0)) % Q for m in members}
    if lie:
        u[lie[0]] = (u[lie[0]] + lie[1]) % Q
    coins = [(field(D), field())] * 2 if not split else [(field(D), field()), (field(D), field())]
    o = {m: (mul(coins[m[0]][1], dot(coins[m[0]][0], signed(m, 0))) + signed(m, 1)) % Q for m in members}
    passed = not (sum(o.values()) % Q).any()
    for m in members:
        (gamma, theta), blind, chi = coins[m[0]], {g: field() for g in SETS if m[1] in g}, field()
        delta = lambda x: (mul(theta, dot(gamma, (u[m] - scale(m) * row((old, new)[m[0]], m[1], x)) % Q)) - o[m] + n[m] + point(r[m], m[1], x)) % Q
        true = lambda x: (mul(chi, delta(x)) + point(blind, m[1], x) - point(blind, m[1], 0)) % Q
        # The owner sends a polynomial of degree 2f with the value 0 at 0, through as many honest testers as it can.
        nodes = ([x for x in testers if x not in corrupt] + [x for x in range(1, N + 1) if x in corrupt or x not in testers])[:2 * F]
        shown = lambda x: sum(weight([0] + nodes, y, x) * true(y) % Q for y in nodes) % Q
        passed &= all((shown(x) == true(x)).all() for x in testers if x not in corrupt)
    return sum(u.values()) % Q, passed, sum(o.values()) % Q, coins, sum(u[m] for m in members if m[0] == 0) % Q


def solve(rows, right):
    m = [list(map(int, a)) + [int(b)] for a, b in zip(rows, right)]
    for c in range(D):
        p = next((k for k in range(c, len(m)) if m[k][c]), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        m[c] = [x * inv(m[c][c]) % Q for x in m[c]]
        m = [a if k == c else [(x - a[c] * y) % Q for x, y in zip(a, m[c])] for k, a in enumerate(m)]
    return np.array([a[D] for a in m[:D]])


def report(name, happened, attack=False):
    ok = happened != (KEEP and attack)
    print("ok  " if ok else "FAIL", name, "| happened" if happened else "| did not happen")
    failed.extend([] if ok else [name])


old, new, s, total = committee(2), committee(2), (1, 2, 3, 4, 5), lambda c: sum(c.values()) % Q
dif, passed, *_ = move(old, new, s)
report("an honest run passes and gives the difference", passed and (dif == (total(old) - total(new)) % Q).all())
report("another set gives the same difference", (move(old, new, (2, 3, 5, 6, 7))[0] == dif).all())
shift = np.eye(D, dtype=np.int64)[3]
report("a false message fails when all parties test", not move(old, new, s, ((0, 1), shift), corrupt=(1, 2))[1])
report("attack: it passes on T passes with two honest parties late", move(old, new, s, ((0, 1), shift), range(1, N + 1) if KEEP else s, (1, 2))[1], True)
rows, right = [], []
for _ in range(5):  # no echo: old and new members are shown other lists, with nobody corrupt
    _, _, shows, ((g0, t0), (g1, t1)), sent = move(old, new, s, split=not KEEP)
    gap = (np.array([mul(t0, x) for x in g0]) - np.array([mul(t1, x) for x in g1])) % Q
    rows += list(gap.T)
    right += list((dot(gap, sent) - shows) % Q)
found = solve(rows, right)
report("attack: with no echo five runs give the sum of all old pieces", found is not None and (found == total(old)).all(), True)
centred = lambda x: ((x * 1024 + Q // 2) % Q - Q // 2) / 1024
hidden = lambda c: sum(p for g, p in c.items() if not {1, 2} & set(g)) % Q
views = [centred((hidden(old) - hidden(c)) % Q) for c in [committee(2) for _ in range(1 if KEEP else 4000)]]
error = np.sqrt(np.mean((np.mean(views, axis=0) - centred(hidden(old)))**2))
report("attack: an average of 4,000 differences gives the hidden sum to under 1/4 (control: one difference)", error < 0.25, True)
dif, passed, *_ = move(old, new, (1, 2), corrupt=(1, 2))  # the cheaters of both sides use their own seats only
report("with no test of the sets, a run on the cheaters' seats passes a false difference", passed and (dif != (total(old) - total(new)) % Q).any())


def opens(s_new, read):
    """Step 4 on the old side only. The coordinator takes off the masks across to the new seats in 'read', whose links it knows."""
    members = [(0, i) for i in s] + [(1, i) for i in s_new]
    masks = {p: rng.integers(0, Q, D) for p in combinations(members, 2)}
    sent = sum(weight(s, i) * row(old, i, 0) + sum(v if p[0] == (0, i) else Q - v for p, v in masks.items() if (0, i) in p) for i in s) % Q
    return ((sent - sum(v for p, v in masks.items() if p[0][0] == 0 and p[1][0] == 1 and p[1][1] in read)) % Q == total(old)).all()


report("attack: swapped keys for links show the sum of all old pieces (control: keys of honest seats stand)", opens(s, (1, 2) if KEEP else s), True)
report("attack: a new set of exposed seats only shows it too (control: a set of T seats)", opens(s if KEEP else (1, 2), (1, 2)), True)
# A reflected echo. Honest new 5 sent seeds to honest new 3 at Birth. Corrupt old 3 signs a copy of that ciphertext for the move.
H = lambda *a: hashlib.shake_256(repr(a).encode()).digest(32)
seeds, ct = rng.bytes(32), rng.bytes(16)
box = bytes(a ^ b for a, b in zip(seeds, H("pad", H("kem", "birth key of 3", ct))))


def reflect(kid_in_names, link_key):
    name = (lambda kid, i: (kid, i)) if kid_in_names else (lambda kid, i: i)
    ss = H("kem", "link key of 3" if link_key else "birth key of 3", ct)
    link = H("link", "mv", ct, ss)
    echo = H("move echo", link, "dm", name("new", 3), name("old", 3)) == H("move echo", link, "dm", name("old", 3), name("new", 3))
    return echo and bytes(a ^ b for a, b in zip(box, H("pad", ss))) == seeds


report("attack: the echo reflects, and an opened ss gives the seeds of Birth (controls: names with kid; a key for links)",
       reflect(True, False) or reflect(False, True) if KEEP else reflect(False, False), True)
sys.exit(bool(failed))
