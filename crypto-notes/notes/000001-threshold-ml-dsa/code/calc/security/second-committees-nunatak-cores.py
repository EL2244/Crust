#!/usr/bin/env python3
"""Nunatak on cores beside second committees: toys and terms of proofs/second-committees-seeds.md.

Command: python3 calc/security/second-committees-nunatak-cores.py   (from code/; exit code 0 if each case ends as wanted)

Part 1: a linear model of tags on a later set-up that has a foreign key at the number of an honest holder.
Part 2: a search over all schedules of admissions, under four rules. It takes as given what an admission shows.
Part 3: the terms that many lists change, as base-2 logarithms.
"""
import random, re, sys
from collections import deque
from math import comb, log2
from pathlib import Path

q, ok = 8380417, True
def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")

def solve(rows):
    """The unknowns that the rows fix, with their values."""
    n, top = len(rows[0]) - 1, 0
    for c in range(n):
        p = next((r for r in range(top, len(rows)) if rows[r][c]), None)
        if p is None: continue
        rows[top], rows[p] = rows[p], rows[top]
        i = pow(rows[top][c], -1, q)
        rows[top] = [x * i % q for x in rows[top]]
        for r in range(len(rows)):
            if r != top and rows[r][c]:
                k = rows[r][c]
                rows[r] = [(x - k * y) % q for x, y in zip(rows[r], rows[top])]
        top += 1
    return {x.index(1): x[n] for x in rows if sum(map(bool, x[:n])) == 1}
def weight(panel, j):
    w = 1
    for l in panel:
        if l != j: w = w * (l + 1) * pow(l - j, -1, q) % q
    return w

def tags(attempts, unpadded, slots=12):
    """f = 1. Holders 0 and 2 hold true points. The party at number 1 holds no share and sends zero terms."""
    rnd = random.Random(7)
    line = lambda v: (lambda a: [(v + a * (j + 1)) % q for j in range(3)])(rnd.randrange(q))
    s, key = [rnd.randint(-4, 4) for _ in range(slots)], [rnd.randrange(q) for _ in range(slots)]
    sp, kp, sigma = [line(x) for x in s], [line(x) for x in key], [line(k * x) for k, x in zip(key, s)]
    rows = []
    for _ in range(attempts):
        xi, zeta, c = [line(rnd.randrange(q)) for _ in range(slots)], line(rnd.randrange(q)), [rnd.randrange(q) for _ in range(slots)]
        reply = sum(weight((0, 1, 2), h) * (sum(kp[i][h] * xi[i][h] for i in range(slots)) * (h != 1) - zeta[h]) for h in range(3))
        toward = weight((1, 2), 2) * (zeta[2] + sum(c[i] * sigma[i][2] for i in range(slots))) + (0 if unpadded else rnd.randrange(q))
        opened = [(weight((1, 2), 2) * (xi[i][2] + c[i] * sp[i][2]) + weight((1, 2), 1) * xi[i][1]) % q for i in range(slots)]
        rows.append(opened + [xi[i][1] for i in range(slots)] + c + [(reply + toward + weight((1, 2), 1) * zeta[1]) % q])
    got = solve(rows)
    return sum(got.get(i) == x for i, x in enumerate(key))
print("1. elements of the tag key of holder 1 that show, of 12")
want("36 attempts, a foreign key at number 1", tags(36, True), 12)
want("control, 35 attempts", tags(35, True), 0)
want("control, the true holder's key at number 1, so its pad stays", tags(36, False), 0)

def search(n, f, rule, targets):
    """Each honest holder serves its share on one set-up at a time: the true one, X_j with all lines but j foreign, or Y_m,c
    with a foreign key at number m and, if c is given, a new honest machine with no share at number c. A fall shows a share.
    X_j shows the point of j, and Y_m,c the tag key of m once 2f other holders have admitted it. The adversary wins with f + 1
    points, with a tag key of an honest signer beside f points, or with tag keys and falls of f + 1 signers. A move is
    agreed once its approving holders and the fallen ones number T = f + 1, and it ends the claim if its list is unfit."""
    out = lambda j, t: j in t[1:] if t[0] == 'Y' else t[1] != j
    def allowed(s, j, t):
        fallen, asked = s[0], s[1]
        if rule in ('none', 'digest'): return rule == 'none'
        others = {l for l in range(n) if l != j and (l in fallen or (l, t) in asked)}
        return len(others) >= (f if rule == 'gate from T - 1' else n - 1)
    start = (frozenset(), frozenset(), frozenset())
    seen, todo = {start}, deque([(start, ())])
    while todo:
        s, path = todo.popleft()
        fallen, asked, done = s
        unfit = lambda t: t[0] == 'X' or len({t[1]} | (fallen - {t[2]})) > f
        if any(unfit(t) and len({l for l, u in asked if u == t} | fallen) > f for _, t in asked): continue
        points = fallen | {j for j, t in done if t[0] == 'X'}
        keys = {t[1] for t in targets if t[0] == 'Y' and t[1] not in fallen and sum((j, t) in done for j in range(n) if j not in fallen) >= 2 * f}
        if len(points) > f or keys - points and len(points) >= f or keys and len(keys | fallen) > f: return ' '.join(path)
        for j in range(n):
            if j in fallen: continue
            steps = [(f'fall-{j}', (fallen | {j}, asked, done))] * (len(fallen) < f)
            for t in targets:
                name = f'{t[0]}{t[1]}' + ('' if t[2] is None else f'(new at {t[2]})')
                if out(j, t): continue
                if (j, t) not in asked: steps.append((f'approve-{name}-{j}', (fallen, asked | {(j, t)}, done)))
                elif (j, t) not in done and allowed(s, j, t): steps.append((f'admit-{name}-{j}', (fallen, asked, done | {(j, t)})))
            for name, u in steps:
                if u not in seen: seen.add(u); todo.append((u, path + (name,)))
    return None
print("2. schedules that show f + 1 points, or the tag keys of all honest signers of a set, 2 of 4")
X = [('X', j, None) for j in range(4)]
two, new = X + [('Y', 2, None), ('Y', 3, None)], X + [('Y', 2, None), ('Y', 2, 0)]
for rule, targets, name, wanted in (('digest', two, '', False), ('gate from all', two, ', two second lists', False), ('gate from all', new, ', a new machine', False),
        ('none', two, '', True), ('gate from T - 1', X + [('Y', 2, None)], ', one second list', False),
        ('gate from T - 1', two, ', two second lists', True), ('gate from T - 1', new, ', a new machine', True)):
    path = search(4, 1, rule, targets)
    want('rule: ' + rule + name, path is not None, wanted)
    if path: print('    ' + path)

def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))
root = lambda x, e: 2 * add(x, e / 2)
DEL, LQ, n = -512, log2(q), 100
def hc(eps, Q, D, w=2**20, nu=2**16):
    s = add(Q, n)
    g, lam = add(eps / 2, (log2(w * nu + 2) + s + DEL) / 2), (log2(nu + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, n + lam)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)
def static_quantum(a, enc, Q, D, drawn=False):
    s, th = add(Q, n), 2 * add(1 + (D + Q) / 2, n / 2)
    sw, col = s + 67 + DEL, 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + s + DEL
    luck = root(sw / 2, add(hc(log2(14) + add(-256, -11 * LQ), Q, D), hc(-255, Q, D), n + 67 + DEL, sw))
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    x = add(1.5 + u + enc / 2, 0.5 + v + enc / 2) if drawn else add(2 + u, 1.5 + enc + v)
    rest = add(col, col, 76 - 251.9, 62 - 189.9, a + th - 256, log2(25) + 67 + th - 384, add(log2(5) + n, 2 * enc, 1 + s + enc if drawn else -1e9) - 256)
    return add(luck, root(x, rest))
up = lambda x: -(-x * 10 // 1) / 10

print("3. terms")
spec = (Path(__file__).resolve().parents[3] / "specs" / "nunatak-cores.md").read_text()
rows = [tuple(map(int, x)) for x in re.findall(r"\| (\d+), (\d+), (\d+), (\d+) \| \d+, \d+, \d+ \| (\d+)", spec)]      # W, I, W', I' and r, in sections 1 and 8 of the specification
exact, coarse = {(W * I, V * J) for W, I, V, J, _ in rows}, {x[4] for x in rows}
want("rows in the two tables of the specification; problems of Mask that they pose, exact and coarse", (len(rows), len(exact), len(coarse)), (10, 3, 2))
want("control, coarse form, one key among 25, Q = 2^128, D = 2^64, as printed", up(static_quantum(log2(5), log2(600), 128, 64)), -54.7)
want("control, plain form, the same, as printed", up(static_quantum(log2(30), log2(600), 128, 64)), -54.4)
want("control, bits to spare on Mask of the coarse form, as printed", round(133 - log2(3 * 2**67), 1), 64.4)
N, f = 25, 8
lam, guess, pairs = log2(comb(N, f)), log2(sum(comb(N, j) for j in range(f + 1))), comb(N - f, 2)
want("control, the two factors at 8 of 25, as printed", (round(lam, 1), round(guess, 1)), (20.0, 20.8))
for lists, r, keys in ((0, 1, 1), (10, 4, 4), (20, 4, 4)):
    nk = lists + log2(keys)
    hidden = log2(r * (2 * pairs + 1) + keys * pairs + keys * (N - f))
    print(f"  2^{lists} lists of 25 with f = 8, {r} set-ups and {keys} keys on each, n_key = 2^{nk:.0f}")
    print(f"    bits left on Mask, coarse form: static or oracle {64.4 - nk:.1f}, PRF {64.4 - nk - lam:.1f}, guess {64.4 - nk - guess:.1f}")
    print(f"    a PRF under falls, 2^128 calls: keys priced as a search {up(lists + lam + log2(1 + keys) + hidden - 128)}, opened coins {up(lists + lam + add(-128, 62 - 189.9))}")
    for D in (40, 64):
        one = lambda a, drawn=False: up(static_quantum(log2(a), lists + log2(600 * r), 128, D, drawn))
        print(f"    D = 2^{D}, no outer set-up: coarse {one(5)}, plain {one(5 + N * 2**nk)}, with kid and owner in the label {one(6)}; beside any number: coarse {one(5, True)}, plain {one(5 + N * 2**nk, True)}; search {D + 128 - 225}")
sys.exit(0 if ok else 1)
