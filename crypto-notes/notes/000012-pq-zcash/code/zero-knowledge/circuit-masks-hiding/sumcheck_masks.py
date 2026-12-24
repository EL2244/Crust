# Ranks of the sumcheck round messages under corner-selector mask columns, by brute force over F_101.
import random, itertools

random.seed(1)
p = 101


def inv(a):
    return pow(a, p - 2, p)


def rank(M):
    M = [r[:] for r in M]
    rk = 0
    for c in range(len(M[0])):
        pv = next((i for i in range(rk, len(M)) if M[i][c] % p), None)
        if pv is None:
            continue
        M[rk], M[pv] = M[pv], M[rk]
        iv = inv(M[rk][c])
        M[rk] = [x * iv % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


def eq(pt, x):
    v = 1
    for a, b in zip(pt, x):
        v = v * ((a * b + (1 - a) * (1 - b)) % p) % p
    return v


def rounds(v, D, r, z, cell, sel, e, al):
    # column = indicator of cell; constraint sel^e * col; brute force evaluation at X=0..D
    out = []
    for i in range(v):
        for X in range(D + 1):
            s = 0
            for x in itertools.product((0, 1), repeat=v - i - 1):
                pt = list(r[:i]) + [X] + list(x)
                s += eq(z[i + 1 :], x) * pow(sel(pt), e, p) * eq(pt, cell)
            out.append(s * al % p)
    return out


bad = 0
tot = 0
exc = 0
for trial in range(400):
    v = random.choice((2, 3, 4))
    D = random.choice((2, 3, 4, 5))
    r = [random.randrange(2, p) for _ in range(v)]
    z = [random.randrange(2, p) for _ in range(v)]
    if trial % 3 == 0 and D > 2:
        j = random.randrange(1, D - 1)
        A = (1 - r[1]) * pow(1 - r[0], j, p) % p
        B = r[1] * pow(r[0], j, p) % p
        if (A + B) % p:
            zz = B * inv(A + B) % p
            if zz > 1:
                z[1] = zz
    ok = all(
        (z[1] * (1 - r[1]) * pow(1 - r[0], j, p) - r[1] * (1 - z[1]) * pow(r[0], j, p)) % p for j in range(1, D - 1)
    )
    rows = []
    nc = 2 * (D - 1)
    ci = 0
    for e in range(1, D):
        for side in (0, 1):
            al = random.randrange(1, p)
            corner = (side,) * v
            for cell in itertools.product((0, 1), repeat=v):
                if cell == corner:
                    continue
                val = [0] * nc
                val[ci] = eq(r, cell)
                rows.append(val + rounds(v, D, r, z, cell, lambda pt: eq(pt, corner), e, al))
            ci += 1
    rk = rank(rows) - nc
    tot += 1
    if ok and rk != v * D - 2:
        bad += 1
    if not ok:
        exc += 1
print('with column values: trials', tot, 'bad', bad, 'excluded', exc)
bad = 0
for trial in range(200):
    v = random.choice((1, 2, 3, 4))
    D = random.choice((2, 3, 4, 5))
    r = [random.randrange(2, p) for _ in range(v)]
    z = [random.randrange(2, p) for _ in range(v)]
    rows = []
    for e, side in [(e, 0) for e in range(1, D)] + [(1, 1)]:
        al = random.randrange(1, p)
        corner = (side,) * v
        for cell in itertools.product((0, 1), repeat=v):
            if cell == corner:
                continue
            rows.append(rounds(v, D, r, z, cell, lambda pt: eq(pt, corner), e, al))
    if rank(rows) != v * D - 1:
        bad += 1
print('rounds alone: bad', bad)
