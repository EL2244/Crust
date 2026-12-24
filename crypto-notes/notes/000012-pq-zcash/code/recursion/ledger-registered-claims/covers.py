# Toy model: call counts and finite checks. Proofs are idealized (relations are evaluated directly).
# h and F are built from hashlib; only their call counts and determinism matter.
import hashlib, itertools, random

random.seed(1)
from math import log2, ceil

N = [0]


def h(tag, a, b, c):
    N[0] += 1
    return hashlib.blake2s(repr(tag).encode() + a + b + c).digest()


def F(k, m):
    N[0] += 1
    d = hashlib.blake2b(repr(m).encode(), key=k).digest()
    return d[:32], d[32:]


Z = bytes(32)
bit = lambda u, l, D: (u >> (D - l)) & 1  # l=1..D, most significant first


def walk(mk, c, u, D, bind=True):
    ch = []
    k = mk
    for l in range(1, D + 1):
        p = F(k, ('root', c if bind else 0) if l == 1 else 'node')
        ch.append(p)
        k = p[bit(u, l, D)]
    return ch


def cover(ch, a, u, D):
    return [ch[l - 1][0] if bit(u, l, D) and (u >> (D - l)) << (D - l) > a else Z for l in range(1, D + 1)]


def desc(k, l, i, D):
    for j in range(l + 1, D + 1):
        k = F(k, 'node')[bit(i, j, D)]
    return k


split = lambda i, u, D: next(l for l in range(1, D + 1) if bit(i, l, D) != bit(u, l, D))


def val(K, u, i, D):
    l = split(i, u, D)
    return desc(K[l - 1], l, i, D)


def restrict(K, a, u, v, D):
    s = split(v, u, D)
    out = list(K[: s - 1]) + [Z]
    k = K[s - 1]
    for l in range(s + 1, D + 1):
        p = F(k, 'node')
        out.append(p[0] if bit(v, l, D) and (v >> (D - l)) << (D - l) > a else Z)
        k = p[bit(v, l, D)]
    return out


def nulls(ch, u, nu, D):  # nu<=3 consecutive leaves, one extra descent
    o = u | 1
    out = {u & ~1: ch[D - 1][0], o: ch[D - 1][1]}
    if u + nu - 1 > o:
        l = split(o, o + 1, D)
        k = ch[l - 1][1]
        for j in range(l + 1, D + 1):
            p = F(k, 'node')
            k = p[0]
        out[o + 1], out[o + 2] = p
    return [out[u + j] for j in range(nu)]


def leaf(words):
    w = list(words) + [Z] * ((len(words) + 1) % 2)
    w += [Z] * max(0, 3 - len(w))
    y = h(('leaf', 1), *w[:3])
    for j in range(3, len(w), 2):
        y = h(('leaf', j // 2 + 1), y, w[j], w[j + 1])
    return y


def path(y, d):
    for l in range(1, d + 1):
        y = h(('node', l), y, Z, Z)
    return y


nf = lambda mk, c, i, D, b=True: (lambda ch: ch[-1][i & 1])(walk(mk, c, i, D, b))
# 1. finite checks of the cover, restriction and consecutive-leaf lemmas
D = 5
mk = random.randbytes(32)
c = 3
T = [nf(mk, c, i, D) for i in range(2**D)]
n = 0
for u in range(1, 2**D):
    ch = walk(mk, c, u, D)
    for nu in (1, 2, 3):
        if u + nu <= 2**D:
            assert nulls(ch, u, nu, D) == T[u : u + nu]
    for a in range(u):
        K = cover(ch, a, u, D)
        assert all(val(K, u, i, D) == T[i] for i in range(a, u))
        R = [random.randbytes(32) for _ in range(D)]
        for v in range(a + 1, u):
            assert restrict(K, a, u, v, D) == cover(walk(mk, c, v, D), a, v, D)
            Rv = restrict(R, a, u, v, D)
            assert all(val(Rv, v, i, D) == val(R, u, i, D) for i in range(a, v))
            n += 1
print('cover/restrict/consecutive checks passed, depth 5, triples', n)


# wiring for the oldest range (u-age,u) serves every later start a: it finds the values of the epochs from a on, with as
# many calls
def expand(K, u, age, D):
    keys = {}

    # key of the node at depth l with prefix p, below the cover key at depth s
    def key(l, p, s):
        if l == s:
            return K[s - 1]
        if (l - 1, p >> 1) not in keys:
            keys[l - 1, p >> 1] = F(key(l - 1, p >> 1, s), 'node')
        return keys[l - 1, p >> 1][p & 1]

    return {i: key(D, i, split(i, u, D)) for i in range(max(0, u - age), u)}, len(keys)


n = 0
for age in (5, 11):
    for u in range(1, 2**D):
        ch = walk(mk, c, u, D)
        full = expand(cover(ch, max(0, u - age), u, D), u, age, D)[1]
        for a in range(max(0, u - age), u):
            vals, calls = expand(cover(ch, a, u, D), u, age, D)
            assert calls == full and all(vals[i] == T[i] for i in range(a, u))
            n += 1
print('padded wiring checks passed, depth 5, ranges', n)
# 2. window argument: a second release is always caught, and not always if the window is one shorter
for nu in (1, 2, 3):
    for win in (nu, nu - 1):
        miss = tot = 0
        for c, u, m, u2, m2 in itertools.product(range(9), repeat=5):
            if u <= m <= u + nu - 1 and u2 <= m2 <= u2 + nu - 1 and c <= m <= m2:
                tot += 1
                pub = set(range(u, u + nu))
                pub2 = set(range(u2, u2 + nu))
                claim = c < u2 and c <= m < u2 and m in pub
                dup = bool(pub & pub2) and m >= m2 - win + 1
                miss += not (claim or dup)
        print('nu', nu, 'window', win, 'pairs', tot, 'missed', miss)
# 3. control for the creation epoch in the root call: two occurrences of one key, with and without it
D = 13
for bind in (False, True):
    w = 0
    for _ in range(200):
        mk = random.randbytes(32)
        u = random.randrange(1, 32) * 256
        c2 = u - 1
        u1 = u - random.randrange(3, 200)
        c1 = u1 - 1
        K = cover(walk(mk, c2, u, D, bind), c2, u, D)
        w += val(K, u, u1, D) == nf(mk, c1, u1, D, bind)
    print('creation epoch in root call', bind, ': linked', w, '/200')
# 4. the wallet's hash calls
W = Z
dp = 21  # path length
for nu in (1, 2, 3):
    fx = []
    for u in range(1, 2**D - 2):
        N[0] = 0
        ch = walk(mk, 0, u, D)
        K = cover(ch, 0, u, D)
        nulls(ch, u, nu, D)
        g = N[0]
        N[0] = 0
        path(leaf([W, W] + K), dp)
        fx.append(g + N[0])
    print('path', dp, 'nu', nu, 'calls min/mean/max', min(fx), round(sum(fx) / len(fx), 2), max(fx))
print('receipt bytes', 64 * dp + 32 + ceil(dp * log2(3) / 8) + 3)
print('years', 8192 * 4096 * 75 / 31557600, 'epoch days', 4096 * 75 / 86400, 'epochs/yr', 31557600 / (4096 * 75))
# service
for tps in (100, 50000):
    n = tps * 4096 * 75 * 9
    d = ceil(log2(n + 1) / log2(3))
    print('tps', tps, 'set', n, 'depth', d, 'lookup', d + 1, 'native calls', 1.5 * n, 'per s', 1.5 * n / (4096 * 75))
    mx = 0
    sm = 0
    for u in range(103, 8190):
        a = u - 103
        nodes = set()
        for i in range(a, u):
            l = split(i, u, D)
            for j in range(l, D):
                nodes.add((j, i >> (D - j)))
        mx = max(mx, len(nodes))
        sm += len(nodes)
    yr = 103 * (d + 1) + mx + 8
    print(
        ' expansion calls for 103 epochs mean/max',
        round(sm / (8190 - 103), 1),
        mx,
        'year claim',
        yr,
        'claims per 2^20',
        2**20 // yr,
        'B per claim at 200/400KB',
        round(200e3 * yr / 2**20),
        round(400e3 * yr / 2**20),
    )
    e = (7 + dp + 7 + 1 + d + 1, 7 + dp + 7 + 1 + d + 1 + 12)
    print(' extension', e, 'B', round(200e3 * e[0] / 2**20), round(400e3 * e[1] / 2**20))
    print(' inputs per block', tps * 75 * 2, 'entries per block if all one year old', tps * 150 * yr / 2**20)


def solve(f):
    lo, hi = 0, 300
    for _ in range(80):
        m = (lo + hi) / 2
        if f(m) < 1:
            lo = m
        else:
            hi = m
    return round(lo, 2)


for e, s in ((128, 256), (256, 384)):
    print(
        e,
        s,
        'classical =1 at',
        solve(lambda q: 2 ** (q - e) + 1.5 * 2 ** (2 * q - s)),
        'quantum',
        solve(lambda q: 8 * 2 ** (2 * q) * (2**-e + 3 * 2 ** (q - s))),
    )
