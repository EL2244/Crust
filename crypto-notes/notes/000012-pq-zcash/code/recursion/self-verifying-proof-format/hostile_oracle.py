# hostile_oracle.py GAMES : one-step extraction from recorded calls on a toy format (blocks of two digests, chunks of
# two blocks, roots of 5 chunks, header, fold, pads).
# The ORACLE is hostile: it answers with any value the adversary wants unless the proof bars it.
# On every record: a digest has one placed call a class (unique), a reading does not change after its last call
# (stable), every accepted run is the reading (chain, header, column, fold). Mutants drop one bar.
import random, sys, collections

N = 1 << 20
S, E, P, R = 1, 2, 4, 8
T = 9
KEY = dict(s1=1, s2=2, s3=3, lf=4, nd=5, rt=6, hd=7, f1=8, f2=9, fc=10, fp=11)
NAME = {v: k for k, v in KEY.items()}
REG = 12


def cls(c, pl):
    return 'in' if not c[3] & (E | P) else (pl[0], 'R' if c[3] & R else 'P' if c[3] & P else 'C')


class Rec:
    def __init__(s, mut):
        s.d = {}
        s.pl = {}
        s.win = {}
        s.mut = mut
        s.pre = {}
        s.by = collections.defaultdict(list)
        s.val = collections.defaultdict(list)
        s.mx = 0

    def place(s, c):
        cv, b, ct, fl = c
        if fl & (S | P):
            k = NAME.get(cv)
            if k is None:
                return None
            if fl & S and k in ('s2', 's3', 'f2'):
                m = s.by[((k[0] + str(int(k[1]) - 1), 'R'), b[0])]
                return (k, 0, m[0]) if m else None
            return (k, 0, None)
        m = [e for e in s.by[('in', cv)] if e[2] == ct]
        return (s.pl[m[0]][0], 1, m[0]) if m and fl & E else None

    def windows(s, c, pl):
        k, i, _ = pl
        b = c[1]
        w = []
        if c[3] & P:
            w = [('par', (k, t), v) for v in b for t in 'C'] + [('par2', (k, 'P'), v) for v in b if k == 'rt']
        elif k == 'nd':
            w = [('node', ('lf', 'R'), v) for v in b]
        elif k == 'rt':
            w = [('top', ('nd', 'R'), v) for v in b]
        elif k == 's1':
            w = [('hd', ('hd', 'R'), b[1])]
        elif k == 's2' and i == 0:
            w = [('root', ('rt', 'R'), b[1])]
        elif k == 'f1' and i == 0:
            w = [('kid', ('s3', 'R'), b[1])]
        elif k == 'f2' and i == 1:
            w = [('d', ('fc', 'R'), b[0])]
            m = s.by[(('fc', 'R'), b[0])]
            if m:
                w.append(('pad', ('fp', 'R'), (m[0][1][0] + pl[2][1][1] + b[1] * m[0][1][1]) % N))
        return [x for x in w if x[0] not in s.mut]

    def barred(s, c, pl):
        K = cls(c, pl)
        o = set()
        for e, y in s.d.items():
            q = s.pl[e]
            if q is None:
                z = set() if 'unplaced' in s.mut else {e[1][0] if e[3] & S else e[0]}
            else:
                z = {v for _, k, v in s.win[e] if k == K} | ({y} if cls(e, q) == K and 'digest' not in s.mut else set())
            s.mx = max(s.mx, len(z))
            o |= z
        return o | (set() if 'own' in s.mut else {v for _, k, v in s.windows(c, pl) if k == K})

    def call(s, c, want):
        if c in s.d:
            return s.d[c]
        pl = s.place(c)
        bar = s.barred(c, pl) if pl else set()
        before = s.read(c, pl) if pl and c[3] & R and pl[0] in ('s3', 'f2') else 0
        y = next((v for v in want if v not in bar), None)
        while y is None or y in bar:
            y = random.randrange(20, N)
        s.win[c] = s.windows(c, pl) if pl else []
        s.d[c] = y
        s.pl[c] = pl
        s.val[y].append(c)
        if pl:
            s.by[(cls(c, pl), y)].append(c)
        if before != 0:
            s.pre[c] = before
        return y

    def one(s, K, v):
        m = s.by[(K, v)]
        return m[0] if m else None

    def chunk(s, e, ct, n):
        if e is None or e[2] != ct or e[3] & P or s.pl[e][1] != n - 1:
            return None
        return [e[1]] if n == 1 else [s.pl[e][2][1], e[1]]

    def tree(s, k, v, lo, hi, last, root):
        if hi - lo == 1:
            return s.chunk(s.one((k, 'R' if root else 'C'), v), lo, last if hi == s.top else 2)
        e = s.one((k, 'R' if root else 'P'), v)
        if e is None or not e[3] & P:
            return None
        h = 1 << ((hi - lo - 1).bit_length() - 1)
        a, b = s.tree(k, e[1][0], lo, lo + h, last, 0), s.tree(k, e[1][1], lo + h, hi, last, 0)
        return a + b if a and b else None

    def read(s, c, pl):
        if pl[0] == 'f2':
            if pl[1] != 1:
                return None
            a = pl[2]
            f = s.pl[a][2]
            if s.pl[f][1] != 1 or s.pl[f][2][1][0] != REG:
                return None
            kid = s.one(('s3', 'R'), s.pl[f][2][1][1])
            m = s.one(('fc', 'R'), c[1][0])
            if not kid or not m:
                return None
            q = s.one(('fp', 'R'), (m[1][0] + a[1][1] + c[1][1] * m[1][1]) % N)
            r = s.read(kid, s.pl[kid])
            return (r[:3], f[1], q[1]) if q and r and r[0] else None
        if pl[1] != 0:
            return None
        e2 = pl[2]
        if s.pl[e2][1] != 1:
            return None
        a = s.pl[e2][2]
        e1 = s.pl[a][2]
        if e1[1][0] != REG or s.pl[e1][1]:
            return None
        s.top = 2
        h = s.tree('hd', e1[1][1], 0, 2, 1, 1)
        s.top = 5
        t = s.tree('rt', a[1][1], 0, 5, 1, 1)
        U = {}
        for j, pr in enumerate(t or []):
            for u in (0, 1):
                n = s.one(('nd', 'R'), pr[u])
                for v in (0, 1):
                    l = n and n[3] == S | E | R and s.chunk(s.one(('lf', 'R'), n[1][v]), 0, 2)
                    if l and l[1][1] == 4 * j + 2 * u + v:
                        U[4 * j + 2 * u + v] = (l[0], l[1][0])
        return (tuple(h) if h else None, e2[1], c[1][1], tuple(sorted(U.items())))

    # every way a verifier can compute the value v on recorded calls (by value, no order)
    def ways(s, k, v, lo, hi, top, last, root):
        fl = R * root
        if hi - lo == 1:
            n = last if hi == top else 2
            for e in s.val[v]:
                if e[2] != lo:
                    continue
                if n == 1 and e[3] == S | E | fl and e[0] == KEY[k]:
                    yield [e[1]]
                if n == 2 and e[3] == E | fl:
                    for a in s.val[e[0]]:
                        if a[3] == S and a[0] == KEY[k] and a[2] == lo:
                            yield [a[1], e[1]]
            return
        h = 1 << ((hi - lo - 1).bit_length() - 1)
        for e in s.val[v]:
            if e[3] == P | fl and e[0] == KEY[k] and e[2] == 0:
                for a in s.ways(k, e[1][0], lo, lo + h, top, last, 0):
                    for b in s.ways(k, e[1][1], lo + h, hi, top, last, 0):
                        yield a + b

    def runs(s, c):
        for m2 in s.ways('s2', c[1][0], 0, 1, 1, 2, 1):
            for m1 in s.ways('s1', m2[0][0], 0, 1, 1, 1, 1):
                if m1[0][0] == REG:
                    yield m1[0][1], m2

    def check(s):
        bad = collections.Counter()
        acc = 0
        for k, m in s.by.items():
            bad['unique'] += len(m) > 1
        for c, r in s.pre.items():
            bad['stable'] += s.read(c, s.pl[c]) != r
        for c in list(s.d):
            if c[0] == KEY['s3'] and c[3] == S | E | R:
                for hd, m2 in s.runs(c):
                    r = s.pre.get(c)
                    acc += 1
                    if not r or r[1] != m2[1]:
                        bad['chain'] += 1
                        continue
                    for h in s.ways('hd', hd, 0, 2, 2, 1, 1):
                        bad['header'] += tuple(h) != r[0]
                    for t in s.ways('rt', m2[0][1], 0, 5, 5, 1, 1):
                        for x in range(4 * T):
                            for n in s.ways('nd', t[x >> 2][x >> 1 & 1], 0, 1, 1, 1, 1):
                                for l in s.ways('lf', n[0][x & 1], 0, 1, 1, 2, 1):
                                    if l[1][1] == x:
                                        acc += 1
                                        bad['column'] += dict(r[3]).get(x) != (l[0], l[1][0])
            if c[3] == E | R:
                for a in s.val[c[0]]:
                    if a[0] == KEY['f2'] and a[3] == S:
                        for f in s.ways('f1', a[1][0], 0, 1, 1, 2, 1):
                            for kid in s.val[f[0][1]] if f[0][0] == REG else []:
                                if kid[0] != KEY['s3'] or kid[3] != S | E | R:
                                    continue
                                for hd, m2 in s.runs(kid):
                                    for h in s.ways('hd', hd, 0, 2, 2, 1, 1):
                                        for m in s.ways('fc', c[1][0], 0, 1, 1, 1, 1):
                                            for q in s.ways(
                                                'fp', (m[0][0] + a[1][1] + c[1][1] * m[0][1]) % N, 0, 1, 1, 1, 1
                                            ):
                                                acc += 1
                                                bad['fold'] += s.pre.get(c) != (
                                                    (tuple(h), m2[1], kid[1][1]),
                                                    f[1],
                                                    q[0],
                                                )
        return +bad, acc


def game(mut, seed):
    random.seed(seed)
    r = Rec(mut)
    late = []
    pool = list(range(1, 13))
    rn = lambda: random.choice(pool) if random.random() < 0.25 else random.randrange(20, N)
    pl = random.choice([0, 0.03, 0.1])

    # now, or later with a guessed digest that the oracle then tries to give; or aimed at a value already in the record
    def C(c):
        if c not in r.d and random.random() < pl:
            g = rn()
            late.append((c, g))
            return g
        y = r.call(c, [random.choice(pool + list(c[1]))] if random.random() < 0.3 else [])
        pool.extend([y, *c[1]])
        return y

    def H(k, b):
        ch = [b[i : i + 2] for i in range(0, len(b), 2)]
        o = []
        for i, q in enumerate(ch):
            cv = KEY[k]
            for j, x in enumerate(q):
                cv = C((cv, x, i, S * (j == 0) | (E | R * (len(ch) == 1)) * (j == len(q) - 1)))
            o.append(cv)

        def up(v, root):
            if len(v) == 1:
                return v[0]
            h = 1 << ((len(v) - 1).bit_length() - 1)
            return C((KEY[k], (up(v[:h], 0), up(v[h:], 0)), 0, P | R * root))

        return up(o, 1)

    for _ in range(2):
        lf = lambda x: H('lf', [(rn(), rn()), (rn(), x)]) if random.random() < 0.3 else rn()
        nd = lambda x: H('nd', [(lf(x), lf(x + 1))]) if random.random() < 0.5 else rn()
        rt = H('rt', [(nd(4 * j), nd(4 * j + 2)) for j in range(T)])
        hd = H('hd', [(rn(), rn()) for _ in range(3)])
        st = H('s3', [(H('s2', [(H('s1', [(REG, hd)]), rt), (rn(), rn())]), rn())])
        a = H('fp', [(rn(), rn())])
        k, t, z = rn(), rn(), rn()
        d = H('fc', [((a - k - t * z) % N, z)])
        H('f2', [(H('f1', [(REG, st), (rn(), rn())]), k), (d, t)])
        random.shuffle(late)
        for c, g in late:
            r.call(c, [g])
        late.clear()
    return r.check(), r.mx, len(r.d)


for mut in ['', 'unplaced', 'digest', 'own', 'par', 'par2', 'node', 'top', 'hd', 'root', 'kid', 'd', 'pad']:
    t = collections.Counter()
    a = mx = n = 0
    for sd in range(int(sys.argv[1]) * (4 if mut == '' else 1)):
        (b, x), m, c = game({mut}, sd)
        t += collections.Counter(b.keys())
        a += x
        mx = max(mx, m)
        n += c
    print(
        'drop %-9s calls %d readings %d most bars an entry %d games with a failed fact %s'
        % (mut or '-', n, a, mx, dict(t)),
        flush=True,
    )
