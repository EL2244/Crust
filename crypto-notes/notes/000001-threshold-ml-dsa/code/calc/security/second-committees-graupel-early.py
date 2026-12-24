#!/usr/bin/env python3
# Command: python3 calc/security/second-committees-graupel-early.py   (from code/)
# Early holdings in Graupel's resharing: the cells of the split, the handover, and the factors.
from itertools import permutations, product, combinations
from collections import Counter
from math import comb, log2

print("1. The split. Moves form a tree under the first holding, and several may lead into one list.")
print("   Each schedule that wins must have a cell whose game can play it.")
def play(parent, target, order, point, rule):
    n = len(parent); up = lambda m: [] if m is None else [m] + up(parent[m])
    below = lambda m: {k for k in range(n) if m in up(k)}
    site = lambda e, m: m if e == "close" else parent[m] if e == "deal" else None    # the holding that a step uses
    agreed, unfit, used = set(), set(), set()
    for e, m in order:                                   # the run itself
        if e == "deal" and m not in agreed: return None  # the gate
        if e == "agree": agreed.add(m)
        if e == "unfit": unfit.add(m)
        used |= {a for a in up(site(e, m)) if a not in agreed}
    hist = {m for m in range(n) if all(a in agreed for a in up(m))}
    if any(target[m] in unfit for m in hist) or point in hist: return None           # no win
    nearest = lambda m: [a for a in up(m) if a not in agreed][0]
    exposed = {nearest(m) for m in range(n) if target[m] in unfit} & used
    U = set(exposed)
    if point is not None and rule != "no point": U.add(nearest(point))
    agreed, used, real, closed, dealt = set(), set(), set(), set(), set()
    for e, m in order:                                   # the game of the cell U
        for a in up(site(e, m)):
            if a not in agreed and a not in used:
                used.add(a)
                if a in U and rule != "late handover":
                    if (closed | dealt) & below(a) - real: return False, 0
                    real |= below(a)
        if e == "agree": agreed.add(m)
        if e == "unfit":
            for k in range(n):
                if target[k] == m and k not in real:
                    if rule == "no free handover" or (closed | dealt) & below(k) - real: return False, 0
                    real |= below(k)
        if e == "deal":
            if m in real and parent[m] not in real: return False, 0     # a dealer with no key cannot meet real shares
            if m not in real: dealt.add(m)
        if e == "close" and m not in real: closed.add(m)
    return point not in closed, len(exposed) - len(unfit)
for parent, target in (([None], [0]), ([None, None], [0, 1]), ([None, None], [0, 0]), ([None, 0], [0, 1]),
                       ([None, 0, 1], [0, 1, 2]), ([None, 0, 0], [0, 1, 1]), ([None, None, 0, 1], [0, 1, 2, 2])):
    ev = [(e, m) for m in range(len(parent)) for e in ("close", "agree", "deal")] + [("unfit", l) for l in set(target)]
    res = Counter(); wins = over = 0
    for k in range(6):
        for order in permutations(ev, k):
            for point in [None] + [m for e, m in order if e == "close"]:
                r = play(parent, target, order, point, "the rule")
                if r is None: continue
                wins += 1; res["the rule"] += not r[0]; over += r[1] > 0
                for rule in ("no point", "no free handover", "late handover"): res[rule] += not play(parent, target, order, point, rule)[0]
    assert res["the rule"] == 0 and all(res[r] > 0 for r in ("no point", "no free handover", "late handover"))
    assert (over > 0) == (len(set(target)) < len(target))
    print(f"   parents {parent}, targets {target}: {wins} wins of up to 5 events; not played: rule {res['the rule']}, controls {res['no point']}, {res['no free handover']}, {res['late handover']}; more exposed moves than unfit lists (control for a count by lists): {over}")

print("2. The handover over F_5, T' = 2, new parties 1 (stream), 2 and 3 (pads). All three fall. Distance of uniform points from the real view, over secrets")
P = 5
def view(secret, dealt, real):
    c = Counter()
    for s1, p2, p3, u1, u2, u3 in product(range(P), repeat=6):
        h = lambda x: (secret + (s1 - secret) * x) % P
        pts = (s1, -p2 % P, -p3 % P) if real else (u1, u2, u3)
        sent = ((h(2) + p2) % P,) if dealt else ()
        c[pts + sent] += 1
    return c
for dealt in (False, True):
    d = max(sum(abs(a[k] - b[k]) for k in set(a) | set(b)) / (2 * P ** 6) for a, b in ((view(s, dealt, True), view(s, dealt, False)) for s in range(P)))
    print(f"   {'control, after a dealing' if dealt else 'no dealing'}: {d:.3f}")

print("3. log2 of the factors")
print(f"   e = u = 17: {log2(sum(comb(17, j) for j in range(18))):.1f}")
for e in (1, 16, 2 ** 10, 2 ** 22):
    print(f"   e = {e}: u = 0, 1, 2:", [round(log2(sum(comb(e, j) for j in range(u + 2))), 1) for u in (0, 1, 2)])
for T, N in ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100)):
    print(f"   one source, {T} of {N}: {log2(sum(comb(N, j) for j in range(T))):.1f}")
