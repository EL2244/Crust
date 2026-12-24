# Lemma 1 on small fields: supports of relations, and listing by prefixes; with controls
from linear import *

rng = random.Random(3)
# exhaustive pairs of off-cube points, m=2, dl=1, T=2
F = Fp(7)
m = 2
C = cube(m)
off = [z for z in itertools.product(range(7), repeat=2) if z not in C]
mR = mons_tot(m, 1)
ER = [ev(F, mR, w) for w in C]
for D in (3, 2):
    mons = mons_tot(m, D)
    E = [ev(F, mons, w) for w in C]
    n = rel = bad = size = 0
    for S in itertools.combinations(off, 2):
        SR = Span(F)
        [SR.add(ev(F, mR, z)) for z in S]
        R = {i for i in range(4) if SR.has(ER[i])}
        size += len(R) > 2
        n += 1
        for x in cube_part(F, [ev(F, mons, z) for z in S], E):
            rel += 1
            bad += not {i for i, c in enumerate(x) if c} <= R
    print("pairs D", D, "(m+dl=3) pairs", n, "relations", rel, "outside R", bad, "size", size)
# triples at D=3 (relations exist; size condition 4>T+1 fails, support claim must hold)
mons = mons_tot(m, 3)
E = [ev(F, mons, w) for w in C]
rel = bad = size = n = 0
for S in itertools.combinations(off, 3):
    SR = Span(F)
    [SR.add(ev(F, mR, z)) for z in S]
    R = {i for i in range(4) if SR.has(ER[i])}
    size += len(R) > 3
    n += 1
    for x in cube_part(F, [ev(F, mons, z) for z in S], E):
        rel += 1
        bad += not {i for i, c in enumerate(x) if c} <= R
print("triples", n, "relations", rel, "outside R", bad, "|R|>T (control: T+1=2^(dl+1))", size)
# d=1, two copies H(x)=f(x,x): supports of relations only (independence from probes takes three copies, see locator.py)
F = Fp(5)
m = 2
C = cube(m)
mons = mons_ind(4, 1)
mR = mons_ind(2, 1)
E = [ev(F, mons, w + w) for w in C]
ER = [ev(F, mR, w) for w in C]
rel = bad = size = 0
for it in range(3000):
    S = []
    for _ in range(rng.randrange(2, 4)):
        w = rng.choice(C)
        z = list(w + w)
        for i in rng.sample(range(4), rng.choice([1, 1, 2])):
            z[i] = rng.randrange(5)
        if not (tuple(z[:2]) == tuple(z[2:]) and tuple(z[:2]) in C):
            S.append(z)
    SR = Span(F)
    [SR.add(ev(F, mR, z[:2])) for z in S]
    R = {i for i in range(4) if SR.has(ER[i])}
    size += len(R) > len(S)
    for x in cube_part(F, [ev(F, mons, z) for z in S], E):
        rel += 1
        bad += not {i for i, c in enumerate(x) if c} <= R
print("diagonal d=1 relations", rel, "outside R", bad, "size", size)
# listing the determined cube points by prefixes with random products of affine forms, total degree
p = 10007
F = Fp(p)
m = 4
C = cube(m)
for D, T in ((4, 7), (2, 6)):
    mons = mons_tot(m, D)
    bad = nt = wide = 0
    for it in range(150):
        S = []
        while len(S) < T:
            b = rng.choice(C)
            e = [0] * m
            for i in rng.sample(range(m), rng.choice([1, 2])):
                e[i] = (1 - 2 * b[i]) % p
            S += [[(x + t * y) % p for x, y in zip(b, e)] for t in rng.sample(range(2, p), rng.randrange(1, D + 2))]
        S = S[:T]
        sp = Span(F)
        [sp.add(ev(F, mons, z)) for z in S]
        truth = {w for w in C if sp.has(ev(F, mons, w))}
        lvl = [()]
        for k in range(1, m + 1):
            prods = [[[rng.randrange(p) for _ in range(k + 1)] for _ in range(D)] for _ in range(T + 1)]

            def vec(z):
                o = []
                for pr in prods:
                    r = 1
                    for l in pr:
                        r = r * (l[0] + sum(a * b for a, b in zip(l[1:], z))) % p
                    o.append(r)
                return o

            s = Span(F)
            [s.add(vec(z[:k])) for z in S]
            lvl = [w + (b,) for w in lvl for b in (0, 1) if s.has(vec(w + (b,)))]
            wide += len(lvl) > T
        bad += set(lvl) != truth
        nt += bool(truth)
    print("listing D", D, "T", T, "runs 150 mismatch", bad, "nonempty", nt, "level > T", wide)
