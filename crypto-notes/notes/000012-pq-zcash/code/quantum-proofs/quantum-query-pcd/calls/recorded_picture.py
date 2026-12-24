# Change of picture when the called set grows, S -> S': individual degree, F_7, m = 2, r outputs; phi = combinations of
# evaluations.
# usage: trials d r; d = 5 is the claim, d = 4, 3 are controls
import random, itertools, sys

p = 7
m = 2


def rref(M):
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(len(M[0]) if M else 0):
        k = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        iv = pow(M[r][c], -1, p)
        M[r] = [x * iv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def ker(M, n):
    R, piv = rref(M) if M else ([], [])
    out = []
    for f in range(n):
        if f in piv:
            continue
        v = [0] * n
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-R[i][f]) % p
        out.append(v)
    return out


C = list(itertools.product((0, 1), repeat=m))
pts = list(itertools.product(range(p), repeat=m))
off = [z for z in pts if z not in C]
eq = lambda w, z: ((z[0] if w[0] else 1 - z[0]) * (z[1] if w[1] else 1 - z[1])) % p


def mon(z, e):
    return [pow(z[0], i, p) * pow(z[1], j, p) % p for i in range(e + 1) for j in range(e + 1)]


def one(K, i):  # member of span K with coordinate i = 1, random
    c = [v for v in K if v[i]]
    if not c:
        return None
    while 1:
        v = [0] * 4
        for k in K:
            a = random.randrange(p)
            v = [(x + a * y) % p for x, y in zip(v, k)]
        if v[i]:
            iv = pow(v[i], -1, p)
            return [x * iv % p for x in v]


ev = lambda q, z: sum(a * eq(w, z) for a, w in zip(q, C)) % p


def pic(phi, S, d, qS):
    K = ker([mon(z, d - 1) for z in C + S], d * d)
    rows = []
    for ph in phi:
        for k in K:
            rows.append(
                [sum(a * eq(w, z) * sum(x * y for x, y in zip(k, mon(z, d - 1))) for z, a in ph) % p for w in C]
            )
    U, B = rref(rows) if rows else ([], [])
    I = ker(U, 4)
    psi = {}
    for i, w in enumerate(C):
        if qS[i] is None:
            continue
        q = [1] * 4 if i in B else one(I, i)
        psi[i] = tuple(sum(a * ev(q, z) * ev(qS[i], z) * eq(w, z) for z, a in ph) % p for ph in phi)
    return set(B), psi, len(U)


def qs(S):
    K = ker([[eq(w, z) for w in C] for z in S], 4)
    return [one(K, i) for i in range(4)]


random.seed(5)
for d, r in ((int(sys.argv[2]), int(sys.argv[3])),):
    st = dict(n=0, same=0, bad_same=0, mono=0, ka_over=0, ka_eq_r=0, inv=0, bad_inv=0, ctlB=0, ctlBn=0, freeB=0)
    for _ in range(int(sys.argv[1])):
        line = random.random() < 0.6
        pool = [(random.randrange(2, p), 0)]
        a0 = pool[0][0]
        pool = [(a0, t) for t in range(p)] if line else off
        Z = random.sample(pool, random.randint(1, 3))
        S = random.sample(pool, random.randint(0, 4 if line else 2))
        z = random.choice(pool)
        phi = [[(x, random.randrange(p)) for x in Z + S + C] for _ in range(r)]
        q0, q1 = qs(S), qs(S + [z])
        B0, p0, u0 = pic(phi, S, d, q0)
        B1, p1, u1 = pic(phi, S + [z], d, q1)
        st['n'] += 1
        st['mono'] += not B1 <= B0
        ka = len(B0 - B1)
        st['ka_over'] += ka > r
        st['ka_eq_r'] += ka == r
        for i in p1:
            if i not in B0:
                st['same'] += 1
                st['bad_same'] += p0[i] != p1[i]
        ph2 = [ph + [(x, random.randrange(p)) for x in S] for ph in phi]
        B2, p2, _u = pic(ph2, S, d, q0)
        st['inv'] += len(p0)
        st['bad_inv'] += (B2 != B0) + sum(p0[i] != p2[i] for i in p0)
        for i in p0:
            if i in B0 and S:
                st['ctlBn'] += 1
                f = lambda P: tuple(sum(a * eq(C[i], x) for x, a in ph) % p for ph in P)
                st['ctlB'] += f(phi) != f(ph2)
        Bo, po, _u = pic(phi, [], d, qs([]))
        st['freeB'] += any(i in Bo and i not in B0 for i in p0)
    print(d, r, st)
