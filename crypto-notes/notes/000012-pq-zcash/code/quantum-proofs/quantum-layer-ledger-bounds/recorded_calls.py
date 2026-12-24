# numeric checks: (1) one cell, (2) recorded-call step inequalities, (3) a sorted-list circuit, (4) algebra of the step
# bounds
import numpy as np, itertools, random

rng = np.random.default_rng(1)
random.seed(1)


def rv(*s):
    return rng.normal(size=s) + 1j * rng.normal(size=s)


# (1) compressed measurement = support test in Fourier basis, then H and read
M = 8
phi = np.ones(M) / M**0.5
a = np.append(phi, -1)
S = np.eye(M + 1) - np.outer(a, a)
w = 0
for _ in range(200):
    p = rv(M, 3)
    p /= np.linalg.norm(p)
    c = S @ np.vstack([p, np.zeros((1, 3))])
    u = phi @ p
    v = p - np.outer(phi, u)
    w = max(w, abs(c[:M] - v).max(), abs(c[M] - u).max())
print("one cell: deviation below 1e-12", bool(w < 1e-12))
# (2) cells 0,1 tweak A (child), 2,3 tweak B (parent, window value win[z]); g_z reads the child found
BOT = M


def run():
    win = {2: random.randrange(M), 3: random.randrange(M)}
    ne = random.choice([1, 2])
    bad = {(z, ch): set(random.sample(range(M), ne)) for z in (2, 3) for ch in (None, 0, 1)}
    col = lambda D: (D[0] == D[1] != BOT) or (D[2] == D[3] != BOT)

    def g(z, D):
        if z < 2 or D[z] == BOT:
            return False
        ch = 0 if D[0] == win[z] else 1 if D[1] == win[z] else None
        return D[z] in bad[z, ch]

    B = lambda D, Z: col(D) or any(g(z, D) for z in Z)
    H = random.sample(range(4), random.randrange(0, 3))
    x = random.choice([i for i in range(4) if i not in H])
    hv = {i: random.randrange(M) for i in H}
    oth = [i for i in range(4) if i != x]
    eps = ne / M
    pb = 3 / M
    be = be2 = et = et2 = ga = tot = nu = 0
    for vals in itertools.product(*[[hv[i]] if i in H else range(M + 1) for i in oth]):
        if random.random() < 0.9:
            continue
        D = dict(zip(oth, vals))
        u = rng.normal() * random.choice([0.1, 1, 3])
        v = rng.normal(size=M) * (rng.random(M) < random.choice([0.2, 1]))
        if random.random() < 0.5:
            v = np.array([float(B({**D, x: y}, range(4))) for y in range(M)]) * random.choice([1, -1])
        v = v - phi * (phi @ v)
        af = phi * u + v
        tot += u * u + v @ v
        nu += v @ v
        D0 = {**D, x: BOT}
        L1 = {D[i] for i in oth if i // 2 == x // 2} | ({win[z] for z in (2, 3) if D[z] != BOT} if x < 2 else set())
        be += u * u * B(D0, range(4))
        et += u * u * B(D0, H)
        for y in range(M):
            E = {**D, x: y}
            b = B(E, range(4))
            be += v[y] ** 2 * b
            be2 += af[y] ** 2 * b
            et += v[y] ** 2 * B(E, H)
            et2 += af[y] ** 2 * B(E, H + [x])
            if not B(D0, range(4)) and b and y not in L1:
                ga += v[y] ** 2
    if tot == 0:
        return -9, -9
    be, be2, et, et2, ga = [t / tot for t in (be, be2, et, et2, ga)]
    m = min(be, nu / tot)
    return be2 - be - (eps + pb + 2 * (eps * ga) ** 0.5 + 2 * (pb * m) ** 0.5), (
        ga - 2 * (eps * ga) ** 0.5 - 2 * (pb * m) ** 0.5 - pb * be
    ) - (et2 - et)


r = [run() for _ in range(4000)]
print("recorded-call slacks (<=0)", max(x for x, _ in r), max(y for _, y in r))


# (3) reversible update of a compressed oracle's database, kept as a sorted list of B slots and a work slot (Lemma 6 of
#     tower-quantum-theorem); every line below is its own inverse given its controls
def upd(L, k, eta, B):
    L = [list(s) for s in L] + [[0, 0, 0]]
    lt = [0] * B
    f = 0

    def LT():
        for i in range(B):
            lt[i] ^= int(L[i][0] == 1 and L[i][1] < k)

    def EQ(f):
        for i in range(B):
            f ^= int(L[i][0] == 1 and L[i][1] == k)
        return f

    def SW(o):
        for i in o:
            if f and not lt[i]:
                L[i], L[i + 1] = L[i + 1], L[i]

    LT()
    f = EQ(f)
    SW(range(B))
    if f:
        L[B][0] ^= 1
        L[B][1] ^= k
    f ^= int(L[B][2] != 0)
    assert f == 0
    L[B][2] ^= eta
    f ^= int(L[B][2] != 0)
    if f:
        L[B][0] ^= 1
        L[B][1] ^= k
    SW(reversed(range(B)))
    f = EQ(f)
    LT()
    return L, lt, f


B = 3
n = 0
enc = lambda m: [[1, k, m[k]] for k in sorted(m)] + [[0, 0, 0]] * (B - len(m))
for vals in itertools.product(range(4), repeat=5):
    m = {k: v for k, v in enumerate(vals) if v}
    for k in range(5):
        if len(m) > B or len(set(m) - {k}) >= B:
            continue
        for eta in range(4):
            m2 = dict(m)
            m2[k] = m.get(k, 0) ^ eta
            m2 = {a: b for a, b in m2.items() if b}
            L, lt, f = upd(enc(m), k, eta, B)
            assert L == enc(m2) + [[0, 0, 0]] and not any(lt) and f == 0
            n += 1
print("list circuit ok on", n, "cases")
# (4) largest b solving the two inequalities vs the closed form: first form (a) of Lemma 3 of tower-quantum-theorem,
#     then Lemma 5
w = -9
for _ in range(20000):
    u, e, c = 10 ** rng.uniform(-6, 0, 3)
    b = 10.0
    for _ in range(300):
        R = b * b + 2 * u * b + 3 * c * b
        G = e + (R + e * e) ** 0.5
        b = u + (e * e + 2 * e * G + 2 * c * b + c * c) ** 0.5
    w = max(w, b / (u + ((4 * e + 2 * c) * u) ** 0.5 + 3.45 * (e + c)))
print("algebra ratio (<=1)", w)
w = -9
for _ in range(20000):
    u, e, o = 10 ** rng.uniform(-6, 0, 3)
    b = 10.0
    for _ in range(300):
        G = e + (b * b + 2 * u * b + o * o + e * e) ** 0.5
        b = u + (e * e + 2 * e * G + o * o) ** 0.5
    w = max(w, b / (u + 2 * (e * u) ** 0.5 + 4.24 * e + o))
print("algebra ratio, second form (<=1)", w)
