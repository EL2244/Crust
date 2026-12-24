# One address a key, no oracle: the tested value against its shadow form, and its form at the wallet's own label, on
# random small instances.
import random

random.seed(3)


def mul(a, b, nu):
    r = [0] * nu
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                k = i + j
                if k < nu:
                    r[k] += x * y
                else:
                    r[k - nu] -= x * y
    return r


def add(a, b, s=1):
    return [x + s * y for x, y in zip(a, b)]


def dot(a, b, nu):
    r = [0] * nu
    for x, y in zip(a, b):
        r = add(r, mul(x, y, nu))
    return r


def xinv(j, nu):
    r = [0] * nu
    if j == 0:
        r[0] = 1
    else:
        r[nu - j] = -1
    return r


bad = 0
tot = 0
blk = 0
own = 0
for nu, k, ka, L, q, D in [
    (8, 2, 2, 5, 256, 4),
    (8, 4, 1, 3, 64, 2),
    (16, 2, 2, 9, 1024, 8),
    (4, 2, 3, 1, 128, 128),
    (16, 8, 1, 7, 512, 16),
]:
    t = nu // k
    n0 = -(-L // t)
    U = lambda: [random.randrange(q) for _ in range(nu)]
    S = lambda: [random.randint(-1, 1) for _ in range(nu)]
    for it in range(400):
        A = [[U() for _ in range(ka)] for _ in range(ka)]
        rows = [[U() for _ in range(ka)] for _ in range(n0)]
        tau = [[random.randrange(D) for _ in range(nu)] for _ in range(ka)]
        s = [S() for _ in range(ka)]
        e = [S() for _ in range(ka)]
        E = [S() for _ in range(n0)]
        w = [add(dot(A[i], s, nu), e[i]) for i in range(ka)]
        b = [[((w[i][c] + tau[i][c]) % q) // D for c in range(nu)] for i in range(ka)]
        y = [add(dot(rows[i], s, nu), E[i]) for i in range(n0)]
        lam = [random.randint(0, 1) for _ in range(L)] if it % 4 else [0] * L
        same = it % 3 == 0
        lam2 = lam[:] if same else [random.randint(0, 1) for _ in range(L)]
        b2 = b if same else [[random.randrange(q // D) for _ in range(nu)] for _ in range(ka)]

        def a0(l):
            r = [[0] * nu for _ in range(ka)]
            for p, bit in enumerate(l):
                if bit:
                    r = [add(r[c], mul(xinv(p % t, nu), rows[p // t][c], nu)) for c in range(ka)]
            return r

        def Sg(l, v):
            r = [0] * k
            for p, bit in enumerate(l):
                if bit:
                    r = add(r, v[p // t][p % t :: t])
            return r

        r = [S() for _ in range(ka)]
        fu = [S() for _ in range(ka)]
        fv = [random.randint(-3, 3) for _ in range(k)]
        Lb = [[D * b2[i][c] + D // 2 - tau[i][c] for c in range(nu)] for i in range(ka)]
        u = [add(add(a0(lam2)[c], dot(r, [A[i][c] for i in range(ka)], nu)), fu[c]) for c in range(ka)]
        v = add(dot(r, Lb, nu)[::t], fv)
        x = add(add(v, dot(u, s, nu)[::t], -1), dot(a0(lam), s, nu)[::t])
        rhs = add(add(add(v, dot(r, w, nu)[::t], -1), Sg(lam2, y), -1), Sg(lam, y))
        rhs = add(add(rhs, dot(r, e, nu)[::t]), dot(fu, s, nu)[::t], -1)
        rhs = add(add(rhs, Sg(lam2, E)), Sg(lam, E), -1)
        tot += 1
        bad += any((a - c) % q for a, c in zip(x, rhs))
        if same:
            fb = [[((Lb[i][c] - w[i][c] + q // 2 - 1) % q) - q // 2 + 1 for c in range(nu)] for i in range(ka)]
            z = add(add(add(fv, dot(r, fb, nu)[::t]), dot(r, e, nu)[::t]), dot(fu, s, nu)[::t], -1)
            own += 1
            blk += any((a - c) % q for a, c in zip(x, z)) or any(not (-D // 2 < c <= D // 2) for f in fb for c in f)
print("draws", tot, "identity fails", bad, "own", own, "own-form fails", blk)
