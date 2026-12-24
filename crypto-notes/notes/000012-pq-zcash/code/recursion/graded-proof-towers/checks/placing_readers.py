# exhaustive tests: placing on random abstract layouts; frame property, density of L_1 and the pinched operator
# identities on random readers
import random, itertools, numpy as np

random.seed(7)
np.random.seed(7)


def genP(n, M, drop=None):
    NC = random.randint(1, 3)
    places = [(c, i) for c in range(NC) for i in range(2)]
    cl = [random.randrange(NC) for _ in range(n)]
    fx = [random.choice([None, (cl[x], random.randrange(2))]) for x in range(n)]
    lk = [
        random.choice([None, (random.randrange(NC), random.randrange(M)), (random.randrange(NC), random.randrange(M))])
        for x in range(n)
    ]
    nx = {(x, P): random.choice([None, (cl[x], 0), (cl[x], 1), (cl[x], 1)]) for x in range(n) for P in places}
    tn = {}
    for x in range(n):
        for P in places:
            c = [Q for Q in places if Q[0] != cl[x] or drop == 'own']
            tn[x, P] = {Q: random.randrange(M) for Q in c if random.random() < 0.6}
    return cl, fx, lk, nx, tn


def checkP(n, M, drop=None):
    cl, fx, lk, nx, tn = genP(n, M, drop)
    tg = {lk[x] for x in range(n) if fx[x] and lk[x]}
    if drop == 'target':
        tg = set()
    tau = max([sum(1 for t in tg if t[0] == c) for c in range(3)])
    bad = 0
    runs = 0

    def walk(x, H, pl, par):
        seen = []
        st = [x]
        out = []
        while st:
            u = st.pop()
            if u in seen:
                continue
            seen.append(u)
            if par.get(u) is not None:
                out.append((u, 'p', par[u]))
                st.append(par[u])
            for Q, v in sorted(tn[u, pl[u]].items()):
                m = [w for w in H if pl[w] == Q and H[w] == v]
                out.append((u, Q, tuple(m)))
                st += m
        return out

    def rec(H, pl, par, W):
        nonlocal bad, runs
        runs += 1
        P = [x for x in H if pl[x]]
        if len({(cl[x], H[x]) for x in P}) < len(P):
            bad += 1
        for x in P:
            if walk(x, H, pl, par) != W[x]:
                bad += 1
        st = [(x, fx[x], 0) for x in H if fx[x]]
        while st:
            a, Pa, d = st.pop()
            if d > n:
                bad += 1
                break
            for b in H:
                if lk[b] == (cl[a], H[a]) and nx[b, Pa]:
                    if pl[b] != nx[b, Pa] or par.get(b) != a:
                        bad += 1
                    else:
                        st.append((b, pl[b], d + 1))
        for x in range(n):
            if x in H:
                continue
            pa = None
            if fx[x]:
                px = fx[x]
            else:
                m = [w for w in H if pl[w] and lk[x] == (cl[w], H[w])]
                px = nx[x, pl[m[0]]] if m else None
                pa = m[0] if m and px else None
            bar = set()
            if px:
                bar = (
                    {v for c, v in tg if c == cl[x]}
                    | {H[w] for w in H if pl[w] and cl[w] == cl[x]}
                    | {tn[w, pl[w]][px] for w in H if pl[w] and px in tn[w, pl[w]]}
                )
                if drop != 'link':
                    bar |= {lk[w][1] for w in H if not pl[w] and lk[w] and lk[w][0] == cl[x]}
                if len(bar) > len(H) + tau:
                    bad += 1
            pl2 = dict(pl)
            pl2[x] = px
            par2 = dict(par)
            par2[x] = pa
            W2 = dict(W)
            if px:
                W2[x] = walk(x, H, pl2, par2)
            for v in range(M):
                if v not in bar:
                    rec({**H, x: v}, pl2, par2, W2)

    rec({}, {}, {}, {})
    return runs, bad


for drop in (None, 'own', 'target', 'link'):
    R = [checkP(4, 4, drop) for _ in range(150 if drop is None else 40)]
    print('placing, rule off', drop, 'states', sum(r[0] for r in R), 'violations', sum(r[1] for r in R))


# readers
def testF(n, M, root_ok):
    NC = 2
    cl = [random.randrange(NC) for _ in range(n)]
    N = [{(random.randrange(NC), random.randrange(M)) for _ in range(random.randint(0, 2))} for _ in range(n)]
    k = max((cl[x] == c) + sum(1 for a in N[x] if a[0] == c) for x in range(n) for c in range(NC))
    seed = random.random()
    extra = (random.randrange(NC), random.randrange(M))
    V = 2 * M  # value = (digest, coin bit); index V = bottom

    def walk(x, Z):
        av = sorted(N[x] | ({extra} if root_ok else set()))
        w = []
        for _ in range(3):
            if not av:
                break
            nm = random.Random(str((seed, x, w))).choice(av)
            m = [u for u in range(n) if Z[u] < V and (cl[u], Z[u] % M) == nm]
            w.append((nm, (m[0], Z[m[0]]) if m else None))
            if m:
                av = sorted(set(av) | N[m[0]])
        return w

    B = list(itertools.product(range(V + 1), repeat=n))
    ix = {z: i for i, z in enumerate(B)}
    xi = np.array(
        [[Z[z] < V and random.Random(str((seed, z, walk(z, Z)))).randrange(V) == Z[z] for Z in B] for z in range(n)],
        float,
    )
    clean = np.array(
        [len({(cl[u], Z[u] % M) for u in range(n) if Z[u] < V}) == sum(v < V for v in Z) for Z in B], float
    )
    phi = np.ones(V + 1) / np.sqrt(V)
    phi[V] = 0
    a = phi.copy()
    a[V] = -1
    S = np.eye(V + 1) - np.outer(a, a)
    err = 0
    dens = 0
    for x in range(n):
        O = np.diag(np.append(np.exp(2j * np.pi * np.random.rand(V)), 1))
        U = S @ O @ S
        for Z in B:
            if Z[x] != V:
                continue
            bar = {Z[u] % M for u in range(n) if Z[u] < V and cl[u] == cl[x]} | {
                v for u in range(n) if u == x or Z[u] < V for c, v in N[u] if c == cl[x]
            }
            if len(bar) > k * (sum(v < V for v in Z) + 1) - 1:
                dens += 1
            L = np.diag([float(y < V and y % M in bar) for y in range(V + 1)])
            I = np.eye(V + 1)
            Pq = L @ O + (I - L) @ U @ (I - L)
            Pc = L + (I - L) @ S @ (I - L)
            rows = [ix[Z[:x] + (y,) + Z[x + 1 :]] for y in range(V + 1)]
            for d in [clean] + [xi[z] for z in range(n) if z != x]:
                D = np.diag(d[rows])
                err = max(err, abs(D @ Pq - Pq @ D).max(), abs(D @ Pc - Pc @ D).max())
            Y = np.diag(xi[x][rows])
            Yp = Y @ (I - L)
            err = max(
                err, abs(Y @ Pq - O @ Y - Yp @ (U - O) @ (I - L)).max(), abs(Y @ Pc - Y - Yp @ (S - I) @ (I - L)).max()
            )
            if np.trace(Yp).real > 1.01:
                dens += 1
    return err, dens


for ro in (False, True):
    R = [testF(3, 3, ro) for _ in range(60)]
    print(
        'readers; free root from a cell:',
        ro,
        'max err',
        round(float(max(r[0] for r in R)), 3),
        'density faults',
        sum(r[1] for r in R),
    )
