# Tip client, sampled or full, on real hashes (BLAKE2s) with an ideal work oracle. Fixed unit, slack 16 where L<24, length cap.
# Controls switch one rule off. Usage: client.py RUNS SEED sampled|full
import hashlib, random, sys
from bounds import cover, LB, fS, fC


def H(tag, *x):
    return hashlib.blake2s(repr((tag,) + x).encode()).digest()


Z = b"\0" * 32
SOLVED = set()  # ideal oracle: headers on which a query at their own d succeeded


class Hd:
    def __init__(s, prev, mu, d, tm, anc, nonce):
        s.prev, s.mu, s.d, s.tm, s.anc, s.nonce = prev, mu, d, tm, anc, nonce
        s.h = H("hd", prev, mu, d, tm, anc, nonce)


def leaf(h):
    return (h.h, h.d, h.d, h.tm)  # (hash,sum,max,min time)


def join(l, r):
    return (H("n", l, r), l[1] + r[1], max(l[2], r[2]), min(l[3], r[3]))


def push(fr, p, s, n):  # frontier: list of (start,size,node)
    fr = fr + [(p, s, n)]
    while len(fr) > 1 and fr[-1][1] == fr[-2][1] and fr[-2][0] % (2 * fr[-2][1]) == 0:
        a, b = fr[-2:]
        fr = fr[:-2] + [(a[0], 2 * a[1], join(a[2], b[2]))]
    return fr


def word(fr):
    return H("mu", sum(x[1] for x in fr), tuple(x[2] for x in fr))


class Chain:
    def __init__(s, o=None, n=0):
        s.h = o.h[:n] if o else []
        s.fr = o.fr[: n + 1] if o else [[]]
        s.nd = {}
        s.lie = {}

    def add(s, d, tm, anc, solve, R, hd=None):
        p = len(s.h)
        hd = hd or Hd(s.h[-1].h if s.h else Z, word(s.fr[-1]), d, tm, anc, R.getrandbits(64))
        if solve:
            SOLVED.add(hd.h)
        s.h.append(hd)
        fr = s.fr[-1] + [(p, 1, leaf(hd))]
        while len(fr) > 1 and fr[-1][1] == fr[-2][1]:
            a, b = fr[-2:]
            fr = fr[:-2] + [(a[0], 2 * a[1], s.fix(a[0], 2 * a[1], join(a[2], b[2])))]
        s.fr.append(fr)

    def fix(s, p, z, n):
        return s.lie[(p, z)](n) if (p, z) in s.lie else n

    def node(s, p, z):
        if (p, z) not in s.nd:
            s.nd[(p, z)] = leaf(s.h[p]) if z == 1 else s.fix(p, z, join(s.node(p, z // 2), s.node(p + z // 2, z // 2)))
        return s.nd[(p, z)]


def point(ch, a, c=32):
    n = ch.node(a - c, c)
    return (a, ch.fr[a], n[1] / c, n[3], ch.h[a - 1].h)


def client(pt, ch, clock, K, R, off="", lam=32, f=fS, full=False):
    a, fr, D0, T0, ha = pt
    t = len(ch.h)
    if off == "point":
        _, fr, D0, T0, ha = point(ch, a)
    if t - a > 2 * (clock - T0) + 16:
        return None
    cv = cover(a, t) if MODE == "sampled" else [(p, 1) for p in range(a, t)]
    nd = [ch.node(p, z) for p, z in cv]  # cover; then clock, then coin
    left = fr
    if MODE == "full":  # all headers, own nodes
        lam = 0
        f = fC
        for j in range(a, t):
            if off != "word" and ch.h[j].prev != ha:
                return None
            if ch.h[j].h not in SOLVED and off != "sample":
                return None
            ha = ch.h[j].h
        nd = [
            (
                0,
                sum(x.d for x in ch.h[p : p + z]),
                max(x.d for x in ch.h[p : p + z]),
                min(x.tm for x in ch.h[p : p + z]),
            )
            for p, z in cv
        ]
    for (p, z), n in (zip(cv, nd) if MODE == "sampled" else ()):  # one point a node
        if z > 1 and off == "sample":
            left = push(left, p, z, n)
            continue
        x = R.random() * n[1]
        q, w, cur, l2 = p, z, n, left
        while w > 1:
            w //= 2
            L, Rr = ch.node(q, w), ch.node(q + w, w)
            j = join(L, Rr)
            if j[0] != cur[0] or (off != "agg" and j != cur):
                return None
            if x < L[1]:
                cur = L
            else:
                x -= L[1]
                l2 = push(l2, q, w, L)
                q += w
                cur = Rr
        hd = ch.h[q]
        if leaf(hd) != cur or hd.h not in SOLVED:
            return None
        if off != "word" and hd.mu != word(l2):
            return None
        left = push(left, p, z, n)
    W = [n[1] / (n[2] if off == "scale" else D0 if off == "cap" else max(D0, n[2])) for n in nd]

    def L(i):
        return LB(
            [w for (p, z), w in list(zip(cv, W))[i:] if z > 1],
            sum(w for (p, z), w in list(zip(cv, W))[i:] if z == 1),
            0 if off == "LB" else lam,
        )

    if MODE == "full":
        sf = [0]
        for w in W[::-1]:
            sf.append(sf[-1] + w)
        L = lambda i: sf[len(W) - i]
    b = None
    ok = True
    for i, (end, T) in enumerate([(a, T0)] + [(p + z, n[3]) for (p, z), n in zip(cv, nd)]):  # floor at every node
        l = L(i)
        if off != "floor" and l < f(clock - T - (16 if l < 24 and off != "slack" else 0)):
            ok = False
        if l >= K:
            b = end
    if full:
        return (
            ok,
            b,
            lambda q: L(min([i for i, (p, z) in enumerate(cv) if p >= q] + [len(cv)])),
            lambda q: sum(w for (p, z), w in zip(cv, W) if p + z > q),
        )
    return b if ok else None


# several sources: an accepted list that outweighs, above each fork point under its b, every other list whose headers pass
def multi(pt, chs, ck, K=24, off=""):
    o = [(client(pt, x, ck, K, R, full=True), x) for x in chs]
    o = [y for y in o if y[0] and (off != "dissent" or y[0][0])]

    def forkat(x, y):
        q = 0
        while q < min(len(x.h), len(y.h)) and x.h[q].h == y.h[q].h:
            q += 1
        return q

    k = [
        (r[1], x)
        for r, x in o
        if r[0]
        and r[1]
        and (
            off == "first"
            or all(
                y is x or forkat(x, y) >= r[1] or r[2](forkat(x, y)) > r2[3 if off == "declared" else 2](forkat(x, y))
                for r2, y in o
            )
        )
    ]
    return (k[0] if off == "first" else max(k, key=lambda y: y[0])) if k else None


R = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
N = int(sys.argv[1])
K = 24
A0 = 256
MODE = sys.argv[3] if len(sys.argv) > 3 else "sampled"
if MODE not in ("sampled", "full"):
    sys.exit("usage: client.py RUNS SEED sampled|full")


def honest(n):
    c = Chain()
    T = 0
    for h in range(n):
        T += R.expovariate(1)
        c.add(1000, T, H("true", h), True, R)
    return c, T


def fork(hc, g, l, t0, t1, d, share, top=35):
    c = Chain(hc, g)
    cost = 0
    for i in range(l):
        dd = d(i)
        s = (i >= l - top) or R.random() < share
        cost += dd * s
        c.add(dd, t0 + (t1 - t0) * (i + 1) / l, H("false", g + i), s, R)
    return c, cost / 1000


def bad(hc, c, b):
    return b is not None and (b > len(hc.h) or c.h[b - 1].h != hc.h[b - 1].h)


res = {}
sw = lambda o: " | off " + o if o else ""


def rec(k, v):
    res.setdefault(k, [0, 0])
    res[k][0] += bool(v)
    res[k][1] += 1


for it in range(N):
    hc, T = honest(A0 + R.randrange(500, 800))
    n = len(hc.h)
    pt = point(hc, A0)
    ck = T + R.expovariate(1)
    b = client(pt, hc, ck, K, R)
    rec("honest accepted, b = t-24", b == n - 24)

    def both(name, c, off, clock=ck):
        rec(name, bad(hc, c, client(pt, c, clock, K, R)))
        rec(name + " | off " + off, bad(hc, c, client(pt, c, clock, K, R, off)))

    g = n - 400
    tg = hc.h[g - 1].tm
    both("only top 35 solved", fork(hc, g, 400, tg, T, lambda i: 1000, 0)[0], "sample")
    both("light rows (d/1000), all solved", fork(hc, g, 400, tg, T, lambda i: 1, 1)[0], "scale")
    both("one heavy row + light", fork(hc, g, 12, tg, T, lambda i: 10**6 if i == 11 else 1000, 1)[0], "cap")
    both("slow fork, 40 rows in 400", fork(hc, g, 40, tg, T, lambda i: 1000, 1)[0], "floor")
    both("slow fork, late dates", fork(hc, g, 40, T - 40, T, lambda i: 1000, 1)[0], "floor")
    both("130 rows in 400, deep 95 solved 19/20", fork(hc, g, 130, tg, T, lambda i: 1000, 0.95)[0], "LB")
    # light rows under cover nodes that declare false sums and maxima
    c = Chain(hc, g)
    l = 400
    t = g + l
    for p, z in cover(A0, t):
        if z > 1 and p >= g:
            c.lie[(p, z)] = lambda x, z=z: (x[0], 1000 * z, 1000, x[3])
    for i in range(l):
        c.add(1000 if i >= l - 35 else 20, tg + (T - tg) * (i + 1) / l, H("false", g + i), True, R)
    both("false sums in cover nodes", c, "agg")
    g2 = A0 + 1
    c, _ = fork(hc, g2, n - g2, hc.h[g2 - 1].tm, T, lambda i: max(1, int(1000 * 0.97**i)), 1)
    both("rows get lighter 3% each, all solved", c, "scale")
    # one false row under true headers (no work but that row)
    c = Chain(hc, n - 25)
    c.add(1000, hc.h[n - 25].tm, H("false"), True, R)
    for h in hc.h[n - 24 :]:
        c.add(0, 0, 0, False, R, hd=h)
    both("false row at b under true headers", c, "word")
    c, _ = fork(hc, 0, n, 0, T, lambda i: 1, 1)
    both("own list from genesis, light", c, "point")
    # held tip
    for z in (24, 48):
        c = Chain(hc, n - z)
        rec("true list held %d accepted" % z, client(pt, c, ck, K, R) is not None)
    c = Chain(hc, n - 48)
    rec("true list held 48 accepted | off floor", client(pt, c, ck, K, R, "floor") is not None)
    # product law: full length, share .97 of deep rows
    c, _ = fork(hc, g, 400, tg, T, lambda i: 1000, 0.97)
    pr = 1
    for p, z in cover(A0, n):
        pr *= sum(c.h[j].h in SOLVED for j in range(p, p + z)) / z
    rec("97% solved", bad(hc, c, client(pt, c, ck, K, R)))
    if MODE == "sampled":
        res.setdefault("97% solved, expected", [0, 0])
        res["97% solved, expected"][0] += pr
        res["97% solved, expected"][1] += 1
    c, _ = fork(hc, n - 40, 26, hc.h[n - 41].tm, T, lambda i: 1000, 1)  # 26 rows in 40 units, granted
    rec("paid fork, one source (allowed: costs 26)", bad(hc, c, client(pt, c, ck, K, R)))
    for o in ("", "first"):
        r = multi(pt, [c, hc], ck, off=o)
        rec("paid fork + true source" + sw(o), r and bad(hc, r[1], r[0]))
    r = multi(pt, [c, hc], ck)
    rec("paid fork + true source: true list taken", r and r[1] is hc)
    h3 = Chain(hc, n - 1)
    h3.add(1000, T - 80, H("true", n), True, R)
    for o in ("", "dissent"):
        r = multi(pt, [c, h3], ck, off=o)
        rec("paid fork + true source, true tip back-dated 80" + sw(o), r and bad(h3, r[1], r[0]))
    rec(
        "liar holds tip beside true source: b moves",
        len({multi(pt, [Chain(hc, n - z), hc], ck)[0] for z in (0, 5, 12, 20)}) > 1,
    )
    j, _ = fork(hc, g, 400, tg, T, lambda i: 1000, 0)
    r = multi(pt, [j, hc], ck)
    rec("junk source beside true: true taken", r and r[1] is hc)
    q = (n - 26) // 64 * 64 + 32
    q -= 64 * (q > n - 26)
    c2 = Chain(hc, q)  # no work; unsolved rows share a node with true ones
    for i in range(600):
        c2.add(3000 if i < 32 else 1, T, H("false", i), i >= 32, R)
    for o in ("", "declared"):
        rec("free dissent voids" + sw(o), multi(pt, [c2, hc], ck, off=o) is None)
    h3 = Chain(hc, n - 1)
    h3.add(1000, T - 24, H("true", n), True, R)
    for o in ("", "slack"):
        rec("true tip back-dated 24: void" + sw(o), client(pt, h3, ck, K, R, o) is None)
    c, _ = fork(hc, n, 26, T, T, lambda i: 1000, 1)  # reply delayed 400, 26 rows mined meanwhile
    rec("delayed reply", bad(hc, c, client(pt, c, ck + 400, K, R)))
    rec("delayed reply | clock read first", bad(hc, c, client(pt, c, ck, K, R)))
    if MODE == "sampled":  # coin known: solve only the drawn rows
        c, _ = fork(hc, g, 400, tg, T, lambda i: 1000, 0)
        R2 = random.Random(it)
        for p, z in cover(A0, n):
            SOLVED.add(c.h[p + int(R2.random() * z)].h)
        rec("solve one row a node", bad(hc, c, client(pt, c, ck, K, R)))
        rec("solve one row a node | coin known first", bad(hc, c, client(pt, c, ck, K, random.Random(it))))
    rec("rollback to older point accepted", client(point(hc, 64), hc, ck, K, R) == n - 24)
    c, _ = fork(hc, A0 - 40, n - A0 + 40, hc.h[A0 - 41].tm, T, lambda i: 1000, 1)
    rec("fully worked fork below the point", client(pt, c, ck, K, R) is not None)
    # point rule (grid 32 here): paid 34-row fork padded with light rows; then the true list
    c, _ = fork(hc, n - 12, 334, hc.h[n - 13].tm, T, lambda i: 1000 if i >= 300 else 1, 1)
    for nm, KK in (
        ("point after a paid, padded fork: true list then void", 100),
        ("point after a paid, padded fork | point moved at K = 24", 24),
    ):
        b = client(pt, c, ck, KK, R)
        a2 = max(A0, min(b or 0, len(c.h) - 256) // 32 * 32)
        h2 = Chain(hc, n)
        TT = T
        for h in range(n, n + 700):
            TT += R.expovariate(1)
            h2.add(1000, TT, H("true", h), True, R)
        rec(nm, client(point(c, a2), h2, TT, K, R) is None)
    rec("false point, then a release point: true list accepted", client(point(hc, A0 + 128), h2, TT, K, R) is not None)
    SOLVED.clear()
for k, v in res.items():
    print(k, round(v[0], 1), "of", v[1])
