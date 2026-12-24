#!/usr/bin/env python3
# layer counts at sizes where they are not void (N = 256..512, up to 7 edges), sampled records biased to links, repeats
# and shared edges. usage: layer_counts.py seed draws
# ../README.md explains the labels R1, R2, C1, C2, IC and RC.
import random, sys

random.seed(int(sys.argv[1]))


def paths(D, mask, root, l):
    out = []
    fr = [((), root)]
    for _ in range(l):
        nf = [(p + (e,), e[1] & mask) for p, n in fr for e in D if e[0] & mask == n]
        out += [p for p, _ in nf]
        fr = nf
    return out


viol = 0
mx = {}
ctl = 0
hit = {}


def rec(k, v, b):
    global viol
    mx[k] = max(mx.get(k, 0), v / b)
    viol += v > b
    hit[k] = hit.get(k, 0) + (v > 0)


for it in range(int(sys.argv[2])):
    r, c, s = random.choice(((2, 6, 6), (3, 6, 6), (3, 5, 7), (2, 7, 5)))
    N = 1 << r + c
    mask = (1 << c) - 1
    cut = lambda y: y >> (r + c - s)
    l = random.randint(1, 4)
    root = random.randrange(1 << c)
    pool = [root] + random.sample(range(1 << c), random.randint(1, 5))
    n = random.randint(1, 7)
    D = []
    for _ in range(60):
        if len(D) == n:
            break
        x = random.randrange(1 << r) << c | random.choice(pool)
        y = random.randrange(1 << r) << c | random.choice(pool[1:]) if random.random() < 0.55 else random.randrange(N)
        if D and random.random() < 0.25:
            y = (cut(random.choice(D)[1]) << (r + c - s)) | random.randrange(1 << r + c - s)
        if all(x != a and y != b for a, b in D):
            D.append((x, y))
    cells = list(
        {(d, e[d]) for e in D for d in (0, 1) if random.random() < 0.5}
        | {
            (0, random.randrange(1 << r) << c | random.choice(pool + [e[1] & mask for e in D]))
            for _ in range(random.randint(0, 2))
        }
        | {(1, random.randrange(1 << r) << c | random.choice(pool)) for _ in range(random.randint(0, 2))}
    )
    if len(cells) < 2:
        continue
    X = {z & mask for d, z in cells if d == 0}
    ds = {cut(random.choice(D)[1]) for _ in range(random.randint(1, 3))}
    k = len(ds)
    p = N >> s
    g = 1 << r

    def bad(E):
        P = paths(E, mask, root, l)
        a = [cut(q[-1][1]) for q in P]
        b = [root] + [q[-1][1] & mask for q in P if len(q) < l]
        return len(set(a)) < len(a) or len(set(b)) < len(b)

    ty = lambda E: frozenset(q for q in paths(E, mask, root, l) if cut(q[-1][1]) in ds)
    inI = lambda T: sorted(cut(q[-1][1]) for q in T) == sorted(ds)

    def RR(E, ce, useX=True):
        e = next((e for e in E if e[ce[0]] == ce[1]), None)
        if e is None or not bad(E) or bad([u for u in E if u != e]):
            return 0
        return 1 if ce[0] == 0 and e[1] & mask not in {a & mask for a, _ in E} | (X if useX else set()) else 2

    def CC(T, ce):
        on = [i == len(q) - 1 for q in T for i, e in enumerate(q) if e[ce[0]] == ce[1]]
        return 0 if not on else 1 if ce[0] == 0 and all(on) else 2

    v = [RR(D, ce) for ce in cells]
    rec('sum R1', v.count(1), 2)
    rec('sum R2', v.count(2), 4 * l)
    T = ty(D)
    u = [CC(T, ce) for ce in cells]
    if inI(T):
        rec('sum IC1', u.count(1), k)
        rec('sum IC2', u.count(2), 2 * k * l)
    else:
        u = [a if inI([q for q in T if all(e[ce[0]] != ce[1] for e in q)]) else 0 for a, ce in zip(u, cells)]
        rec('sum RC1', u.count(1), 2)
        rec('sum RC2', u.count(2), 4 * l)
    i2, i = random.sample(cells, 2)
    J = [e for e in D if e[i2[0]] != i2[1]]
    us = {e[1 - i2[0]] for e in J}
    E = [J + [(i2[1], z) if i2[0] == 0 else (z, i2[1])] for z in range(N) if z not in us]
    j = len(J) + 1
    b0 = RR(J, i)
    w = [RR(F, i) for F in E]
    for kd in (1, 2):
        rec('shape', sum((a == kd) != (b0 == kd) for a in w), (j - 1) * p + (j + 1) * g)
    b1 = RR(J, i, False)
    ctl += sum((RR(F, i, False) == 1) != (b1 == 1) for F in E) > (j - 1) * p + (j + 1) * g
    w = [RR(F, i2) for F in E]
    rec('dens R1', w.count(1), (j - 1) * p + j * g)
    rec('dens R2', w.count(2), (j - 1 + len(cells)) * g)
    Ts = [ty(F) for F in E]
    w = [CC(t, i2) for t in Ts]
    rec('dens C1', w.count(1), k * p)
    rec('dens C2', w.count(2), j * g)
    rec('dens IC1', sum(a == 1 and inI(t) for a, t in zip(w, Ts)), p)
print(
    'violations', viol, {k: round(v, 2) for k, v in mx.items()}, 'nonzero', hit, 'control (leaf without X) fails', ctl
)
