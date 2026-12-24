# Toy of the hash format: n-bit digests; steps 0,1 statement+mask, step 2 roots (coin), step 3 message (coin, squeeze);
# tree d=4 (one pair, two roots), columns of 2 blocks; two constants
import random

DEF = [0]


def game(n, c, seed, mut):
    R = random.Random(seed)
    rec = {}
    cls = {}
    first = {}
    D = lambda: R.randrange(1 << n)
    FD = {0: 1, 1: 1 if mut == 'samefd' else 2}

    def par(t):  # parent class, slot
        C, k, b, x = t
        if k == 1:
            return ((C, 1, 0, x + 1), 0) if x < 3 else None
        if k == 4 and b == 0:
            return (C, 4, 1, x), 0
        if k == 4:
            e = x >> 1
            return (C, 5, 0, x & 1 | (5 if e % 4 == 3 else e // 4) << 1), (e // 4 if e % 4 == 3 else e % 4)
        if b == 0:
            return (C, 5, 1, x & 1), (0, 1, None, None, None, 2)[x >> 1]
        return (C, 1, 0, 2), 1 + x

    cl = lambda t: (0,) + t[1:] if mut == 'oneC' else t[:3] + (0,) if mut == 'noindex' and t[1] == 4 else t

    def look(t, v):
        m = [w for w in cls.get(cl(t), []) if rec[w][0] == v]
        return m[0] if m else None

    def read(z):
        t, w = z
        C = t[0]
        ch = [z]
        while ch[0][0][3]:
            y = look((C, 1, 0, ch[0][0][3] - 1), ch[0][1][0])
            if not y:
                return None
            ch.insert(0, y)
        if ch[0][1][0] != FD[C] or len(ch) < 3:
            return None
        mu = ch[1][1][1] & 3
        col = []
        for x in range(16):
            p = x & (mu | 12)
            e = p >> 1
            y = look((C, 5, 1, p & 1), ch[2][1][1 + (p & 1)])
            y = y and look((C, 5, 0, p & 1 | (5 if e % 4 == 3 else e // 4) << 1), y[1][2 if e % 4 == 3 else e // 4])
            y = y and look((C, 4, 1, p), y[1][e // 4 if e % 4 == 3 else e % 4])
            u = y and look((C, 4, 0, p), y[1][0])
            col.append((u[1], y[1][1]) if u else 0)
        return tuple(y[1][1] for y in ch), ch[0][1][2], tuple(col), tuple(rec[y][1] for y in ch[2:-1])

    viol = 0
    for j in range(c):
        C = R.randrange(2)
        k = R.choice((1, 1, 2, 4, 4, 5, 5))
        b = R.randrange(2)
        t = (
            (C, 1, 0, R.randrange(4))
            if k == 1
            else (
                (C, 1, 0, 3)
                if k == 2
                else (
                    (C, 4, b, R.randrange(2) * R.randrange(16))
                    if k == 4
                    else (C, 5, b, R.randrange(2) + (0 if b else 2 * R.choice((0, 0, 1, 5))))
                )
            )
        )
        kids = lambda s: [rec[w][0] for w in rec if par(w[0]) == (t, s)]
        w = tuple(
            (
                R.choice(kids(s))
                if kids(s) and R.random() < 0.8
                else FD[C] if t[1:] == (1, 0, 0) and s == 0 and R.random() < 0.8 else D()
            )
            for s in range(3)
        )
        z = (t, w)
        if z in rec:
            continue
        r = read(z) if t[1] == 1 else None
        d = D()
        p = par(t)
        bar = {rec[y][0] for y in cls.get(cl(t), [])} if mut != 'nosame' else set()
        if p and mut != 'noparent':
            bar |= {y[1][p[1]] for y in cls.get(cl(p[0]), [])}
        assert len(bar) <= len(rec)
        if d in bar:
            return 1, viol
        rec[z] = d, D()
        cls.setdefault(cl(t), []).insert(R.randrange(2) * 99999, z)
        if t[1] == 1:
            first[z] = r
        if j % 8 == 7 or j == c - 1:
            viol += any(read(y) != first[y] for y in first) or any(
                len({rec[w][0] for w in L}) < len(L) for L in cls.values()
            )
            DEF[0] += (j == c - 1) * sum(v is not None and any(v[2]) for v in first.values())
    return 0, viol


for n, c, T in ((6, 8, 4000), (8, 16, 4000), (10, 40, 3000), (10, 120, 600), (14, 400, 150)):
    o = [game(n, c, s, '') for s in range(T)]
    print(
        n,
        c,
        'hit rate',
        sum(a for a, _ in o) / T,
        'bound',
        c * c / 2 ** (n + 1),
        'readings changed',
        sum(b for _, b in o),
        'readings with columns so far',
        DEF,
    )
print(
    {
        m: sum(game(7, 150, s, m)[1] > 0 for s in range(500))
        for m in ('', 'samefd', 'nosame', 'noparent', 'noindex', 'oneC')
    }
)
