# Theorem 6 on small fields: the locator bounds the relations, and B answers from H on R(Q) alone; with controls
from linear import *

rng = random.Random(2)
F = Fp(11)
m = 3
C = cube(m)


def pts(T, deg):
    out = []
    while len(out) < T:
        b = list(rng.choice(C))
        k = rng.random()
        if k < 0.15:
            out.append(b)
            continue
        e = [0] * m
        for i in rng.sample(range(m), rng.choice([1, 1, 2])):
            e[i] = (1 - 2 * b[i]) % 11
        for t in rng.sample(range(2, 11), rng.randrange(1, min(deg, 8) + 2)):
            out.append([(x + t * y) % 11 for x, y in zip(b, e)])
    return out[:T]


for name, mons, monsR, T, deg in (
    ("ind d=2", mons_ind(m, 2), mons_ind(m, 1), 5, 2),
    ("tot D=5 dl=2 T=6", mons_tot(m, 5), mons_tot(m, 2), 6, 5),
    ("tot D=4 dl=1 T=2", mons_tot(m, 4), mons_tot(m, 1), 2, 4),
    ("control size: dl=1 T=5", mons_tot(m, 4), mons_tot(m, 1), 5, 4),
    ("one degree short: D=4, R on dl=2", mons_tot(m, 4), mons_tot(m, 2), 6, 4),
    ("control D=3, R on dl=2", mons_tot(m, 3), mons_tot(m, 2), 6, 3),
    ("control d=1, R=Det", mons_ind(m, 1), mons_ind(m, 1), 4, 1),
):
    E = [ev(F, mons, w) for w in C]
    ER = [ev(F, monsR, w) for w in C]
    App = [i for i, w in enumerate(C) if w[0] == 1 or w[1] == 1]
    size = supp = sim = lag = rel = steps = 0
    for it in range(250):
        Q = pts(T, deg)
        f = [rng.randrange(11) for _ in mons]
        val = lambda v: [sum(a * b for a, b in zip(v, f)) % 11]
        SR = Span(F)
        U = []
        asked = set()
        R = set()
        noff = 0
        for z in Q:
            v = ev(F, mons, z)
            Rprev = set(R)
            if tuple(z) in C:
                asked.add(C.index(tuple(z)))
            else:
                SR.add(ev(F, monsR, z))
                noff += 1
            R = {i for i in range(len(C)) if SR.has(ER[i])}
            size += len(R) > noff

            def world(A, extra=()):
                s = Span(F)
                for x in list(U) + list(extra) + [E[i] for i in A]:
                    s.add(x, val(x))
                return s

            full = world(App)
            b = world([i for i in App if i in R or i in asked])
            bl = world([i for i in App if i in Rprev or i in asked])
            steps += 1
            sim += full.value(v, 1) != b.value(v, 1)
            lag += full.value(v, 1) != bl.value(v, 1)
            full.add(v, val(v))
            b.add(v, val(v))
            sim += any(full.value(E[i], 1) != b.value(E[i], 1) for i in range(len(C)) if i not in App)
            U.append(v)
            cp = cube_part(F, U, E)
            for x in cp:
                sp = {i for i, c in enumerate(x) if c}
                rel += not sp <= asked
                supp += not sp <= (R | asked)
    print(
        "bare",
        name,
        "steps",
        steps,
        "|R|>T_off",
        size,
        "relations",
        rel,
        "support outside R",
        supp,
        "B mismatch",
        sim,
        "control R_(j-1)",
        lag,
    )
