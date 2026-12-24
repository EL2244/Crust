# (1) dated columns against chunked record trees, real hashes; (2) fork rules under withheld hints
import hashlib, random

H = lambda t, b: hashlib.blake2s(b, key=bytes([t + 1])).digest()
DEP = 6
CH = 16
Z = [H(2, b'')]
for i in range(DEP):
    Z.append(H(1, Z[-1] * 2))
enc = lambda c: b''.join(bytes(r) for r in c)


def levels(recs):
    l = [H(0, enc(recs[i : i + CH])) for i in range(0, len(recs), CH)]
    o = []
    for d in range(DEP):
        o.append(l)
        l = l + [Z[d]] * (len(l) % 2)
        l = [H(1, l[i] + l[i + 1]) for i in range(0, len(l), 2)]
    return o, (l[0] if l else Z[DEP])


class Inc:  # running tree: one partial chunk and one node per level
    def __init__(s):
        s.c = []
        s.st = [None] * (DEP + 1)

    def push(s, x, d=0):
        while s.st[d] is not None:
            x = H(1, s.st[d] + x)
            s.st[d] = None
            d += 1
        s.st[d] = x

    def add(s, r):
        s.c.append(r)
        if len(s.c) == CH:
            s.push(H(0, enc(s.c)))
            s.c = []

    def root(s):
        if s.c:
            s.push(H(0, enc(s.c)))
            s.c = []
        if s.st[DEP] is not None:
            return s.st[DEP]
        x = None
        for d in range(DEP):
            if s.st[d] is not None:
                x = H(1, s.st[d] + (x or Z[d]))
            elif x is not None:
                x = H(1, x + Z[d])
        return x or Z[DEP]


R = random.Random(1)
col = {}
J = []
tops = []
B = 40
for t in range(B):
    rs = []
    for _ in range(R.choice((0, 3, 200, 700, 1024))):
        while 1:
            k = (R.random() < 0.1, R.randrange(256))
            x = R.randrange(256)
            if x not in col.setdefault(k, {}):
                break
        u = R.randrange(256)
        col[k][x] = (u, t)
        rs.append((int(k[0]), k[1], x, u))
    rs.sort()
    lv, r = levels(rs)
    J.append(r)
    tops.append((lv[2:], [q[:3] for q in rs[:: 4 * CH]]))


def stream(col):
    I = [Inc() for _ in range(B)]
    for k in sorted(col):
        for x in sorted(col[k]):
            I[col[k][x][1]].add((int(k[0]), k[1], x, col[k][x][0]))
    return [i.root() for i in I] == J


print('column-order stream matches all roots', stream(col))
bad = 0
for m in range(60):
    c = {k: dict(v) for k, v in col.items()}
    k = R.choice([k for k in c if c[k]])
    x = R.choice(list(c[k]))
    u, t = c[k][x]
    if m % 3 == 0:
        del c[k][x]
    elif m % 3 == 1:
        c[k][x] = (u ^ 1, t)
    else:
        c[k][x] = (u, (t + 1) % B)
    bad += stream(c)
print('altered streams accepted', bad, 'of 60')
ok = 0
for _ in range(300):
    k = R.choice([k for k in col if col[k]])
    x = R.choice(list(col[k]))
    u, t = col[k][x]
    key = (int(k[0]), k[1], x)
    up, ks = tops[t]
    j = max(i for i, q in enumerate(ks) if q <= key)
    hi = ks[j + 1] if j + 1 < len(ks) else (9,)
    run = [
        (int(a[0]), a[1], y, col[a][y][0])
        for a in sorted(col)
        if ks[j][:2] <= (int(a[0]), a[1]) <= hi[:2]
        for y in sorted(col[a])
        if col[a][y][1] == t and ks[j] <= (int(a[0]), a[1], y) < hi
    ]
    lo = levels(run)[0][:2]
    i = run.index(key + (u,)) // CH
    y = H(0, enc(run[i * CH : i * CH + CH]))
    idx = 4 * j + i
    for d in range(DEP):
        l, q = (lo[d], (i >> d) ^ 1) if d < 2 else (up[d - 2], (idx >> d) ^ 1)
        s = l[q] if q < len(l) else Z[d]
        y = H(1, s + y) if idx >> d & 1 else H(1, y + s)
    ok += y == J[t]
print('openings rebuilt from dated columns and tree tops', ok, 'of 300')


# two chains fork above block 0: h (all miners but one, first hint withheld until step rel), a (share al, hinted)
def sim(rule, al, rel, phi, k, seed, T=4000):
    R = random.Random(seed)
    n = {'h': 1, 'a': 0}
    acc = {'h': 0, 'a': 0}
    fin = None
    false = False

    def free(c):  # may a block of c above the fork be reported or made final
        o = 'a' if c == 'h' else 'h'
        return rule == 0 or n[o] < n[c]

    for s in range(T):
        n['a' if R.random() < al else 'h'] += 1
        for c in 'ha':
            while acc[c] < n[c] and fin in (None, c) and (c == 'a' or s >= rel):
                if acc[c] + 1 > phi and fin is None:
                    if not free(c):
                        break
                    fin = c
                acc[c] += 1
        tip = fin or max('ha', key=acc.get)
        if tip == 'a' and acc['a'] >= k and free('a'):
            false = True
    return false, fin == 'a', acc['h'] == n['h']


for al in (0.05, 0.2):
    for rel in (200, 3000):
        for rule, nm in enumerate(('best accepted chain', 'on every heaviest open chain')):
            r = [sim(rule, al, rel, 128, 10, s) for s in range(200)]
            print(
                'share',
                al,
                'hint at step',
                rel,
                nm,
                ': reports the fork %d, final on it %d, catches up %d of 200' % tuple(map(sum, zip(*r))),
            )
