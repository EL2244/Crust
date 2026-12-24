# the locator: size, independence and graded bases, exact, with controls
import itertools, random, sys


def rank(rows, p):
    rows = [r[:] for r in rows]
    rk = 0
    if not rows:
        return 0
    for c in range(len(rows[0])):
        pv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if pv is None:
            continue
        rows[rk], rows[pv] = rows[pv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(rk + 1, len(rows)):
            f = rows[i][c]
            if f:
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows):
            break
    return rk


def mons(m, ind=None, tot=None):
    if ind is not None:
        return list(itertools.product(range(ind + 1), repeat=m))
    return [e for e in itertools.product(range(tot + 1), repeat=m) if sum(e) <= tot]


def ev(z, M, p):
    out = []
    for e in M:
        v = 1
        for a, b in zip(z, e):
            v = v * pow(a, b, p) % p
        out.append(v)
    return out


def R(Q, C, emb, proj, M1, p):
    Cs = set(map(emb, C))
    off = [ev(proj(z), M1, p) for z in Q if z not in Cs]
    r = rank(off, p)
    return {w for w in C if emb(w) in Q or rank(off + [ev(w, M1, p)], p) == r}


def pts(n, mm, p, C, emb, rnd):
    Q = []
    while len(Q) < n:
        k = rnd.random()
        a = emb(rnd.choice(C))
        b = emb(rnd.choice(C))
        if k < 0.25:
            z = a
        elif k < 0.6:
            i = rnd.randrange(mm)
            z = tuple(rnd.randrange(p) if j == i else a[j] for j in range(mm))
        elif k < 0.9:
            t = rnd.randrange(p)
            z = tuple((x + t * (y - x)) % p for x, y in zip(a, b))
        else:
            z = tuple(rnd.randrange(p) for _ in range(mm))
        Q.append(z)
    return Q


def graded(Q, m, D, p):  # basis of monomial-value vectors, variable by variable, degree by degree
    def basis(vs):
        B = []
        for v in vs:
            if rank(B + [v], p) > len(B):
                B.append(v)
        return B

    W = [[[1] * len(Q)]] + [[] for _ in range(D)]
    for i in range(m):
        for j in range(1, D + 1):
            W[j] = basis(W[j] + [[v[t] * Q[t][i] % p for t in range(len(Q))] for v in W[j - 1]])
    return len(basis([v for l in W for v in l]))


def run(name, m, p, MV, M1, M2, nq, nj, trials, blocks=1):
    rnd = random.Random(1)
    C = list(itertools.product((0, 1), repeat=m))
    emb = lambda w: tuple(w) * blocks
    p1 = lambda z: z[:m]
    p2 = (lambda z: z[m : 2 * m]) if blocks > 1 else p1
    big = bad = tot = 0
    for _ in range(trials):
        Q = pts(rnd.randint(1, nq), m * blocks, p, C, emb, rnd)
        J = pts(rnd.randint(1, nj), m * blocks, p, C, emb, rnd)
        R1 = R(Q, C, emb, p1, M1, p)
        R2 = R(J, C, emb, p2, M2, p)
        big += len(R1) > len(set(Q)) or len(R2) > len(set(J))
        free = [w for w in C if w not in R1 | R2]
        if not free:
            continue
        base = [ev(z, MV, p) for z in Q + J] + [ev(emb(w), MV, p) for w in C if w not in free]
        tot += 1
        bad += rank(base + [ev(emb(w), MV, p) for w in free], p) != rank(base, p) + len(free)
    print(name, "size violations", big, "dependent", bad, "of", tot)
    sys.stdout.flush()


ml = lambda m: mons(m, ind=1)
run("ind d=3", 3, 7, mons(3, ind=3), ml(3), ml(3), 5, 5, 400)
run("ind d=2 control", 3, 7, mons(3, ind=2), ml(3), ml(3), 5, 5, 400)
run("tot D=m+1+1", 3, 11, mons(3, tot=5), mons(3, tot=1), mons(3, tot=1), 2, 2, 400)
run("tot m=2 D=4", 2, 11, mons(2, tot=4), mons(2, tot=1), mons(2, tot=1), 2, 2, 1500)
run("tot m=2 D=2 control", 2, 11, mons(2, tot=2), mons(2, tot=1), mons(2, tot=1), 2, 2, 1500)
run("tot size control (up to 4 points, delta=1)", 3, 11, mons(3, tot=5), mons(3, tot=1), mons(3, tot=1), 4, 4, 300)
run("three blocks d=1", 2, 5, mons(6, ind=1), ml(2), ml(2), 3, 3, 300, 3)
run("two blocks d=1 control", 2, 5, mons(4, ind=1), ml(2), ml(2), 3, 3, 600, 2)
rnd = random.Random(2)
C = list(itertools.product((0, 1), repeat=3))
e = 0
lo = 0
for _ in range(200):
    Q = pts(rnd.randint(2, 14), 3, 7, C, tuple, rnd)
    D = rnd.randint(1, 3)
    r = rank([ev(z, mons(3, tot=D), 7) for z in Q], 7)
    e += graded(Q, 3, D, 7) != r
    lo += graded(Q, 3, D - 1, 7) != r
print("graded rank mismatches", e, "control D-1", lo, "of 200")
