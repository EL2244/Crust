import random, itertools


# The canceling table of Section 4, built from N views, on 250 random distributions of views.
# Each printed ratio is the largest sampled probability divided by its bound:
#   table: the table does not contain a fresh view; bound l/(N+1) + 2D.
#   not ended: the index is not good and at most beta(N+1) views are dropped; bound beta + l/(N+1).
#   abort: the index is not good and at least j pairs are dropped; bound (N+1) N D^2 / (j(j-1)).
# Here beta counts dropped views, so it is twice the beta of Theorem 2(b). The theorem aborts only if
# the index itself is dropped, and has a smaller bound. A deletion mismatch would contradict property (i).
def law(rng):
    l = rng.randint(1, 5)
    nv = rng.randint(2, 8)
    A = rng.choice([2, 3, 9])
    kind = rng.random()
    V = []
    if kind < 0.3:  # star
        V = [{p: 0 for p in range(l)}] + [{p: 1} for p in range(l)]
    else:
        for _ in range(nv):
            ps = rng.sample(range(l), rng.randint(1, l))
            V.append({p: (0 if rng.random() < 0.6 else rng.randrange(A)) for p in ps})
    w = [rng.random() ** rng.choice([1, 3]) for _ in V]
    s = sum(w)
    w = [x / s for x in w]
    return l, V, w


def cl(a, b):
    return any(p in b and b[p] != c for p, c in a.items())


def dev(V, w):
    n = len(V)
    best = 0
    for S in range(1 << n):
        I = [i for i in range(n) if S >> i & 1]
        if all(not cl(V[i], V[j]) for i, j in itertools.combinations(I, 2)):
            best = max(best, sum(w[i] for i in I))
    return 1 - best


def cancel(seq, X):
    U = []
    for t, i in enumerate(seq):
        for k, (tt, j) in enumerate(U):
            if X[i][j]:
                U.pop(k)
                break
        else:
            U.append((t, i))
    return U


rng = random.Random(5)
worst = 0
wend = 0
wab = 0
bad = 0
for it in range(250):
    l, V, w = law(rng)
    D = dev(V, w)
    X = [[cl(a, b) for b in V] for a in V]
    N = rng.choice([2, 5, 20, 60])
    R = 1500
    f = 0
    ne = 0
    ab = 0
    beta = rng.choice([0.2, 0.4])
    for r in range(R):
        seq = rng.choices(range(len(V)), w, k=N)
        U = cancel(seq, X)
        T = {}
        for _, j in U:
            T.update(V[j])
        f += sum(w[i] for i in range(len(V)) if any(T.get(p) != c for p, c in V[i].items()))
        seq = rng.choices(range(len(V)), w, k=N + 1)
        U = cancel(seq, X)
        i = rng.randrange(N + 1)
        inU = any(t == i for t, _ in U)
        T = {}
        for t, j in U:
            if t != i:
                T.update(V[j])
        if inU:
            U2 = cancel(seq[:i] + seq[i + 1 :], X)
            if [j for t, j in U if t != i] != [j for _, j in U2]:
                bad += 1
        suc = inU and all(p in T for p in V[seq[i]])
        m = N + 1 - len(U)
        if not suc:
            if m > beta * (N + 1):
                ab += 1
            else:
                ne += 1
    worst = max(worst, (f / R) / (l / (N + 1) + 2 * D))
    wend = max(wend, (ne / R) / (beta + l / (N + 1)))
    j = int(beta * (N + 1) / 2) + 1
    if j >= 2 and D > 0.02:
        wab = max(wab, (ab / R) / min(1, (N + 1) * N * D * D / (j * (j - 1))))
print('table %.4f, not ended %.4f, abort %.4f, deletion mismatches %d' % (worst, wend, wab, bad))
