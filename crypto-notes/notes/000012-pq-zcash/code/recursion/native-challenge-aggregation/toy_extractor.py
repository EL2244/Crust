# Executable model of rewinding extraction: toy 2-round one-oracle IOP, native-challenge compiler, rewinding extractor,
# malicious provers.
import hashlib, random, itertools, sys

P = 65537
K0 = 4
N = 32
TQ = 6  # message len, code length, queries
H = [1, 2, 3, 4]
D = list(range(10, 10 + N))


def ev(f, x):
    r = 0
    for c in reversed(f):
        r = (r * x + c) % P
    return r


def mul(f, g):
    r = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            r[i + j] = (r[i + j] + a * b) % P
    return r


def interp(xs, ys):
    r = [0] * len(xs)
    for i, x in enumerate(xs):
        n = [1]
        d = 1
        for j, y in enumerate(xs):
            if i != j:
                n = mul(n, [-y % P, 1])
                d = d * (x - y) % P
        s = ys[i] * pow(d, -1, P) % P
        r = [(a + s * b) % P for a, b in zip(r, n)]
    return r


def divz(f, z):
    f = f[:]
    q = [0] * max(1, len(f) - len(z) + 1)
    for i in range(len(f) - len(z), -1, -1):
        c = f[i + len(z) - 1]
        q[i] = c
        for j, b in enumerate(z):
            f[i + j] = (f[i + j] - c * b) % P
    return q


Z = [1]
for h in H:
    Z = mul(Z, [-h % P, 1])
# relation: x in F^4, w in F^4 with w_i^2 = x_i
rel = lambda x, w: all(a * a % P == b for a, b in zip(w, x))


class Par:
    nb = 128
    sb = 128


def hw(*a):
    return int.from_bytes(hashlib.sha256(repr(('w',) + a).encode()).digest(), 'big') >> (256 - Par.nb)


def hs(*a):
    return int.from_bytes(hashlib.sha256(repr(('s',) + a).encode()).digest(), 'big') >> (256 - Par.sb)


def tree(leaves):
    L = [[hw(0, i, v) for i, v in enumerate(leaves)]]
    while len(L[-1]) > 1:
        c = L[-1]
        L.append([hw(len(L), i // 2, c[i], c[i + 1]) for i in range(0, len(c), 2)])
    return L


def path(L, p):
    return [L[j][(p >> j) ^ 1] for j in range(len(L) - 1)]


def chk(rt, p, v, pa):
    c = hw(0, p, v)
    for j, s in enumerate(pa):
        c = hw(j + 1, p >> (j + 1), *((s, c) if (p >> j) & 1 else (c, s)))
    return c == rt


qs = lambda r2: random.Random(r2).sample(range(N), TQ)


def check(rec, body):  # oracle-free
    x, d1, d2, r1, r2 = rec
    rt, (u, q), op = body
    if hs(rt) != d1 or hs(rt, u, q) != d2 or len(u) != K0 or len(q) != K0 - 1 or sorted(op) != sorted(qs(r2)):
        return False
    X = interp(H, x)
    al = r1 % P
    for p, (v, pa) in op.items():
        a, m, _ = v
        if (
            len(pa) != 5
            or not chk(rt, p, v, pa)
            or (m + al * a) % P != ev(u, D[p])
            or (a * a - ev(X, D[p]) - ev(q, D[p]) * ev(Z, D[p])) % P
        ):
            return False
    return True


def E(x, part):  # list decoding by brute force on filled positions
    ps = sorted(part)
    for S in itertools.islice(itertools.combinations(ps, K0), 400):
        f = interp([D[p] for p in S], [part[p][0][0] for p in S])
        w = [ev(f, h) for h in H]
        if len(ps) >= Par.need and rel(x, w):
            return w


Par.need = 14  # mimic a decoder that needs 14 of 32 positions


# all randomness (G answers and coins) in order; rewinding = keep a prefix
class Tape:
    def __init__(s, prefix, rng):
        s.t = list(prefix)
        s.i = 0
        s.rng = rng
        s.G = {}
        s.at = {}

    def coin(s):
        if s.i == len(s.t):
            s.t.append(s.rng.getrandbits(64))
        s.i += 1
        return s.t[s.i - 1]

    def q(s, *a):
        if a not in s.G:
            s.at[a] = s.i
            s.G[a] = s.coin()
        return s.G[a]


def commit(T, w):
    r = random.Random(T.coin())
    a = interp(H, w)
    m = [r.randrange(P) for _ in range(K0)]
    lv = [(ev(a, d), ev(m, d), r.getrandbits(32)) for d in D]
    return a, m, lv, tree(lv)


def finish(T, x, c, refuse=()):
    a, m, lv, L = c
    rt = L[-1][0]
    d1 = hs(rt)
    r1 = T.q(x, d1)
    al = r1 % P
    u = tuple((mm + al * aa) % P for mm, aa in zip(m, a))
    X = interp(H, x)
    s = mul(a, a)
    q = tuple(divz([(c1 - (X[i] if i < K0 else 0)) % P for i, c1 in enumerate(s)], Z))
    d2 = hs(rt, u, q)
    r2 = T.q(x, d1, d2)
    if any(p in refuse for p in qs(r2)):
        return None
    return (x, d1, d2), (rt, (u, q), {p: (lv[p], path(L, p)) for p in qs(r2)})


def inst(seed):
    r = random.Random(seed)
    w = [r.randrange(1, P) for _ in H]
    return tuple(a * a % P for a in w), w


# nested order: statement i depends on all earlier answers, finished in reverse
def A_nested(n):
    def A(T):
        st = []
        s = T.coin()
        for i in range(n):
            x, w = inst(s)
            c = commit(T, w)
            s = T.q(x, hs(c[3][-1][0])) ^ i
            st.append((x, c))
        return [finish(T, x, c) for x, c in reversed(st)]

    return A


def A_select(Q):  # Q commitments, uses the one with the smallest answer
    def A(T):
        st = []
        s = T.coin()
        for i in range(Q):
            x, w = inst(s)
            c = commit(T, w)
            s = T.q(x, hs(c[3][-1][0]))
            st.append((s, x, c))
        _, x, c = min(st, key=lambda t: t[0])
        return [finish(T, x, c)]

    return A


def A_refuse(k):
    def A(T):
        x, w = inst(T.coin())
        return [finish(T, x, commit(T, w), refuse=range(k))]

    return A


def A_equiv(T):  # false statement; tiny short digest lets it pick the root after rho_2
    x = (3, 3, 3, 3)
    d1, d2 = 1, 2
    r1 = T.q(x, d1)
    r2 = T.q(x, d1, d2)
    r = random.Random(T.coin())
    S = qs(r2)
    X = interp(H, x)
    sq = {a * a % P: a for a in range(1, P // 2 + 1)} if not hasattr(A_equiv, 'sq') else A_equiv.sq
    A_equiv.sq = sq
    while True:
        q = tuple(r.randrange(P) for _ in range(K0 - 1))
        t = [(ev(X, D[p]) + ev(q, D[p]) * ev(Z, D[p])) % P for p in S]
        if all(v in sq for v in t):
            break
    while True:
        u = tuple(r.randrange(P) for _ in range(K0))
        lv = [(0, 0, 0)] * N
        for p, v in zip(S, t):
            lv[p] = (sq[v], (ev(u, D[p]) - r1 % P * sq[v]) % P, 0)
        L = tree(lv)
        rt = L[-1][0]
        if hs(rt) == d1 and hs(rt, u, q) == d2:
            return [((x, d1, d2), (rt, (u, q), {p: (lv[p], path(L, p)) for p in S}))]


def run(A, prefix, rng):
    T = Tape(prefix, rng)
    out = {}
    for o in A(T):
        if o:
            (x, d1, d2), b = o
            if check((x, d1, d2, T.q(x, d1), T.q(x, d1, d2)), b):
                out.setdefault((x, d1), b)
    return T, out


def ext(A, rng, k=4):
    T, out = run(A, [], rng)
    runs = 1
    res = []
    M = 4 * ((k - 1) * N + 1)
    for key in out:
        pre = T.t[: T.at[key]]
        tab = {}
        r = 'cap'
        for _ in range(M):
            while True:
                runs += 1
                _, o = run(A, pre, rng)
                if key in o:
                    break
            rt, _, op = o[key]
            part = tab.setdefault(rt, {})
            if any(p in part and part[p][0] != v[0] for p, v in op.items()):
                r = 'coll'
                break
            part.update(op)
            if len(tab) >= k:
                r = 'kcoll'
                break
            w = E(key[0], part)
            if w:
                assert rel(key[0], w)
                r = 'wit'
                break
        res.append(r)
    return res, runs, len(T.G)


if __name__ == '__main__':
    rng = random.Random(1)
    from collections import Counter

    def go(name, A, t):
        c = Counter()
        R = 0
        for _ in range(t):
            res, runs, Q = ext(A, rng)
            c.update(res)
            R += runs
        print(name, dict(c), 'avg runs', round(R / t, 1), 'Q', Q)
        sys.stdout.flush()
        return c, R / t

    for n in (1, 4, 16, 32):
        c, r = go('nested n=%d' % n, A_nested(n), 3)
        assert set(c) == {'wit'} and r < 8 * n + 2
    for Q in (4, 16, 48):
        c, r = go('select Q=%d' % Q, A_select(Q), 12)
        assert set(c) == {'wit'}
    c, r = go('refuse 10 of 32', A_refuse(10), 150)
    assert set(c) <= {'wit'}
    Par.sb = 3
    c, r = go('equivocator, 3-bit digests', A_equiv, 5)
    assert set(c) == {'kcoll'}
    Par.sb = 128
    T, out = run(A_nested(1), [], rng)
    (x, d1), b = next(iter(out.items()))
    d2 = hs(b[0], *b[1])
    rec = (x, d1, d2, T.q(x, d1), T.q(x, d1, d2))
    assert check(rec, b)
    x2 = inst(5)[0]
    assert not check((x2, d1, d2, T.q(x2, d1), T.q(x2, d1, d2)), b) and not check((x, d1, d2, rec[3] + 1, rec[4]), b)
    print('negative tests ok')
