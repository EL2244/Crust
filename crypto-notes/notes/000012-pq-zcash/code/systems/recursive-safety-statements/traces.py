# Counterexamples on a toy ledger: each drops one convention or rule and prints what then goes wrong.
# H is a lazily sampled table, D lists its calls, and clean() says that no two of them collide.
# In the code, a form is a version of a transaction and a file is an epoch tree.
import random

random.seed(7)
TAB = {}
D = []


def H(t, *a):
    k = (t, a)
    D.append(k)
    if k not in TAB:
        TAB[k] = random.getrandbits(256) | 1
    return TAB[k]


def clean():
    s = set(D)
    return len({TAB[k] for k in s}) == len(s)


C, M, E, L, d, dp = 2, 100, 4, 1, 4, 4


def tree(t, k, l):
    if not l:
        return 0
    if k == 0:
        return l[0]
    h = 1 << (k - 1)
    return H(t, tree(t, k - 1, l[:h]), tree(t, k - 1, l[h:]))


def sibs(t, k, l, i):
    if k == 0:
        return []
    h = 1 << (k - 1)
    return (
        sibs(t, k - 1, l[:h], i) + [(0, tree(t, k - 1, l[h:]))]
        if i < h
        else sibs(t, k - 1, l[h:], i - h) + [(1, tree(t, k - 1, l[:h]))]
    )


def climb(t, x, p):
    for b, s in p:
        x = H(t, s, x) if b else H(t, x, s)
    return x


spell = lambda p: sum(b << i for i, (b, _) in enumerate(p))
forest = lambda t, ls: tree(t, dp, [tree(t, d, l) for l in ls])
path = lambda t, ls, i, x: sibs(t, d, ls[i], ls[i].index(x)) + sibs(t, dp, [tree(t, d, l) for l in ls], i)


class N:
    def __init__(s, ak, nk, v, psi, rcm):
        s.ak, s.nk, s.v, s.psi, s.rcm = ak, nk, v, psi, rcm

    pk = property(lambda s: H('pk', s.ak, H('nk', s.nk)))
    kap = property(lambda s: H('own', s.rcm, s.pk))
    cm = property(lambda s: H('cm', s.kap, s.psi, s.v))
    mk = property(lambda s: H('mk', s.nk, s.ak, s.rcm, s.psi))
    nf = lambda s, f: H('nf', s.mk, f)


ep = lambda l: max(l - 1 - L, 0) // E
leaves = lambda b: [x for Y in b for x in [p[0] for p in Y['pairs']] + [Y['cms']]]


def F(ch, f):
    return {(p[0] if Y['e'] == f else p[1]) for h, b in enumerate(ch) if h // E == f for Y in b for p in Y['pairs']}


def gaps(s):
    q = sorted(s)
    return list(zip([0] + q, q + [0]))


files = lambda ch, e: [[H('gap', *g) for g in gaps(F(ch, f))] for f in range(e)]


def parts(ch):
    return ep(len(ch)), forest('nd', [leaves(b) for b in ch]), forest('hn', files(ch, ep(len(ch))))


an = lambda ch: H('an', *parts(ch))


def absent(ch, n, b):  # V8: read the note's nullifier in a gap of each closed epoch from b on
    e, _, hist = parts(ch)
    for f in range(b, e):
        q = n.nf(f)
        g = next((g for g in gaps(F(ch, f)) if g[0] < q and (q < g[1] or g[1] == 0)), None)
        if g is None or climb('hn', H('gap', *g), path('hn', files(ch, e), f, H('gap', *g))) != hist:
            return False
    return True


# a cache that says "unspent since b"
claim = lambda ch, n, b: H('cr', an(ch), an(ch), tree('ct', 1, [H('un', b, ep(len(ch)), n.mk)]))
# the step that derives it
sync = lambda ch, n, b: claim(ch, n, b) if absent(ch, n, b) else None


# one group, w = 0; returns a version with a witness at an(ch)
def form(ch, ins, outs, vb, id, z, cache=None):
    e, rt, hist = parts(ch)
    g = H('pub', id) if id else ins[0].cm
    rho = H('rho', z, g)
    on = [N(ak, nk, v, H('pad', rho, z + i), z + 9 + i) for i, (ak, nk, v) in enumerate(outs)]
    al = [H('sp', z, n.cm) for n in ins] + [H('out', z, n.cm) for n in on]
    aks = [n.ak for n in ins] + [1] * (C - len(ins))
    B = H('acts', *al, *[0] * (C - len(al)), H('fee', z, 0, 0))
    A = H('cell', H('rk', z, *aks), H('link', B, rho, 5, 0, 99))
    # balance and ranges
    assert sum(n.v for n in ins) - sum(n.v for n in on) - vb == 0 and all(n.v <= M for n in ins + on)
    ls = [leaves(b) for b in ch]
    for n in ins:
        # membership
        i = next(i for i, l in enumerate(ls) if n.cm in l)
        p = path('nd', ls, i, n.cm)
        assert climb('nd', n.cm, p) == rt
        # pay step, or val step
        assert absent(ch, n, i // E) if cache is None else cache == claim(ch, n, i // E)
    return dict(
        e=e,
        l=len(ch),
        an=an(ch),
        vb=vb,
        id=id,
        A=A,
        pairs=[(n.nf(e), n.nf(e + 1)) for n in ins] + [(n.cm, n.psi) for n in on],
        cms=H('cm', z, A, 0),
        ins=ins,
        outs=on,
    )


def once(ch):  # N4: no word of a pair is already recorded under its date
    fil = set()
    for h, b in enumerate(ch):
        for Y in b:
            for p in Y['pairs']:
                if (Y['e'], p[0]) in fil or (Y['e'] + 1, p[1]) in fil:
                    return False
                fil.add((h // E, p[0] if h // E == Y['e'] else p[1]))
    return True


dated = lambda ch: all(Y['l'] <= h and h // E - 1 <= Y['e'] <= ep(Y['l']) for h, b in enumerate(ch) for Y in b)
pool = lambda ch: -sum(Y['vb'] for b in ch for Y in b)
cred = lambda ch, n: any(n.cm in leaves(b) for b in ch) and all(
    p[0] != n.nf(Y['e']) for b in ch for Y in b for p in Y['pairs']
)
K = (11, 12)
s = form([], [], [K + (5,)], -5, 1, 100)
c1 = [[s]]
n = s['outs'][0]
a = form(c1, [n], [K + (5,)], 0, 0, 200)
b = form(c1, [n], [K + (5,)], 0, 0, 300)
c = c1 + [[a], [b]]
print(
    'witnesses, but no test on recorded words: N4',
    once(c),
    'pool',
    pool(c),
    'credited',
    sum(x.v for x in a['outs'] + b['outs'] if cred(c, x)),
    'clean',
    clean(),
)
fake = form([], [], [K + (90,)], -90, 2, 400)
y = form([[fake]], fake['outs'], [K + (90,)], 0, 0, 500)
c = c1 + [[y]]
print(
    'witness at a foreign anchor: N2, N4',
    dated(c),
    once(c),
    'anchor true',
    y['an'] == an(c1),
    'pool',
    pool(c),
    'credited',
    sum(x.v for x in [n] + y['outs'] if cred(c, x)),
    'clean',
    clean(),
)
c = c1 + [[a]] + [[]] * 12
v = form(c, [n], [K + (5,)], 0, 0, 600, cache=claim(c, n, 0))
c2 = c + [[v]]
print(
    'val on an underived cache: derivable',
    sync(c, n, 0) is not None,
    'N2, N4',
    dated(c2),
    once(c2),
    'e',
    v['e'],
    'pool',
    pool(c2),
    'credited',
    sum(x.v for x in a['outs'] + v['outs'] if cred(c2, x)),
    'clean',
    clean(),
)
junk = dict(e=0, l=0, vb=0, id=0, pairs=[(0, 0)], cms=3)
c = c1 + [[a], [junk]] + [[]] * 11
v = form(c, [n], [K + (5,)], 0, 0, 700)
print('pair in no group records 0: absence passes though nf_0 is recorded:', n.nf(0) in F(c, 0), 'clean', clean())
items = [H('iv', j) for j in range(4)]
print('depth-1 tree over 4 items equals tree over 2:', tree('jn', 1, items) == tree('jn', 1, items[:2]))


# Rosters and quorums. Keys and signatures are plain labels.
def roster(tag, pairs, thr):
    lv = [H('lf', *p) for p in pairs]
    kr = tree(tag, 4, lv)
    return lv, kr, H('pol', thr, kr, 1)


x, y2 = (21, 22), (23, 24)
bad = (H('lf', *x), H('lf', *y2))
lv, kr, avk = roster('lf', [(31, 32), bad, (33, 34)], 2)
p = sibs('lf', 4, lv, 1)
s1, s2 = [(0, bad[1])] + p, [(1, bad[0])] + p
print(
    '2-of-3, one malicious seat, shared tag, 5 steps: seated',
    climb('lf', H('lf', *x), s1) == kr,
    climb('lf', H('lf', *y2), s2) == kr,
    'seats',
    spell(s1),
    spell(s2),
    'clean',
    clean(),
)


def cy(take, same):
    need, st, m, av = take['src']
    return (not same or (m, av) == (take['m'], take['avk'])) and H('ok', need, tuple(st), take['m'], take['avk'])


t = dict(src=(0, [0], 'own msg', 'own avk'), m='victim msg', avk='victim avk')
print('Cy step changes message and key: untied', bool(cy(t, 0)), 'tied', bool(cy(t, 1)))
st = set()
need = 2
for sl in [(0, 'sig a'), (0, 'sig b')]:
    if sl not in st:
        st.add(sl)
        need -= 1
print('set of slots, one seat, two signatures: need', need)
keys = lambda s1, lab: (H('vk', s1, lab), H('tk', s1, lab))
prs = sorted([keys(1, 5), keys(1, 6), keys(2, 5)])
part = H('part', 1, 5, 2, *[H('lf', *k) for k in prs])
enrol = lambda pl, labs: any(prs[pl] == keys(1, l) for l in labs)
print(
    'seats that one device enrolls: any label',
    [i for i in range(3) if enrol(i, [5, 6])],
    'roster label',
    [i for i in range(3) if enrol(i, [5])],
)
# A collision is planted in H, at an epoch that no listed call reads.
n1, n2 = N(1, 2, 3, 4, 5), N(1, 2, 3, 6, 5)
n1.nf(0), n2.nf(0)
m1, m2 = H('mk', 2, 1, 5, 4), H('mk', 2, 1, 5, 6)
TAB[('nf', (m1, 10**9))] = TAB[('nf', (m2, 10**9))] = 77
print(
    'shared nullifier at an unnamed epoch: finder silent',
    clean(),
    '; once named, break:',
    (n1.nf(10**9) == n2.nf(10**9)) and not clean(),
)
