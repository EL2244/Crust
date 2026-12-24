# Hostile rings over one or several head proofs; then traces for joiners, repeated proofs, windows and the 16-byte
# field.
from head_model import *

cnt = Counter()
ex = {}
for it in range(24000):
    N = R.choice((3, 4, 6, 12))
    C = R.choice((1, 2, 3, 4, 5, 9, 10))
    kind = R.choice(('mint', 'theft', 'root', 'honest'))
    st = R.getstate()
    s0 = R.randrange(M)
    R.setstate(st)
    gb = R.randrange(C)
    ins = [[None, None] for _ in range(C)]
    outs = [[0, 0] for _ in range(C)]
    free = {}
    lv = None
    ac_ = a
    seat = True
    ins[0][0] = n1
    outs[0][0] = 9
    if kind == 'mint':
        outs[gb][1] = 777
        free = {gb: ((s0 + 777) % M, 1, 0)}
    if kind == 'theft':
        ac_ = th
        seat = False
        ins[0][0] = nv
        outs[0][0] = 999
        free = {gb: (s0, 0, 0)}
    if kind == 'root':
        ins[gb] = [forged, None]
        outs[gb] = [10**9 - (gb == 0), 0]
        lv = {gb: [leaf(a, forged)]}
    b = mk(ch, ac_, ins, outs, 0, l, lv=lv, seat=seat, free=free)
    P = [x[0] for x in b['body']]
    u = R.random()
    b['mode'] = ['full'] * C if u < 0.1 else [R.choice(('slot', 'slot', 'full')) for _ in range(C)]
    if u < 0.1:
        Ls = []
    else:
        cuts = sorted(
            {gb}
            if (gb and R.random() < 0.6)
            else set() | {g for g in range(1, C) if R.random() < (0.45 if C > N else 0.1)}
        )
        if C > N:
            g = 0
            while True:
                nxt = min([c for c in cuts if c > g] + [C])
                if nxt - g > N - 1:
                    cuts = sorted(set(cuts) | {g + N - 1})
                    continue
                g = nxt
                if g == C:
                    break
        Ls = []
        for s, t in zip([0] + cuts, cuts + [C]):
            x = [(row(b, g), (1, g)) for g in range(s, t) if R.random() > 0.01]
            v = R.random()
            # whole dead ring before the piece
            if v < 0.3:
                x = dring(ch, b, [P[s]['Bp']], l) + x
            # whole dead ring after it
            elif v < 0.45:
                x = x + dring(ch, b, [rb()], l)
            # unfinished dead ring after it
            elif v < 0.55:
                x = x + dring(ch, b, [rb()], l, C=2, Bp0=P[C - 1]['B'])
            elif v < 0.65 and s:
                x = dring(ch, b, [P[s]['Bp']], l, C=C, g0=s - 1, Bp0=rb()) + x  # dead line s-1
            if x:
                Ls.append(LL(h, x, max(0, N - len(x)) if R.random() < 0.7 else 0))
        if R.random() < 0.15 and len(Ls) > 1:
            R.shuffle(Ls)
    blk = dict(b=[b], L=Ls)
    for nm_, fx in (('unplaced', LOOSE), ('placed', FULL), ('placed, dead fields free', FREE)):
        ok = not isinstance(V(ch, blk, N, fx), str)
        cnt[kind, C > N, nm_, ok] += 1
        if ok and kind != 'honest':
            ex.setdefault(
                (kind, nm_, gb == 0),
                (
                    N,
                    C,
                    gb,
                    b['mode'],
                    [
                        [
                            ('i' if r.get('idle') else ('L' if c else 'd') + str(r['g']) + '/' + str(r['C']))
                            for r, c in zip(L['x']['rows'], L['live'])
                        ]
                        for L in Ls
                    ],
                ),
            )
for big in (False, True):
    for k in ('honest', 'mint', 'theft', 'root'):
        print(
            'C>N' if big else 'C<=N',
            k,
            {
                n: '%d/%d' % (cnt[k, big, n, True], cnt[k, big, n, True] + cnt[k, big, n, False])
                for n in ('unplaced', 'placed', 'placed, dead fields free')
            },
        )
for k, v in ex.items():
    print(k, v)
res = lambda r: r if isinstance(r, str) else 'ACCEPT'
# objects at a joiner: group 0 by native head, group 1 by a line behind a whole dead ring
R.seed(5)
st = R.getstate()
s0 = R.randrange(M)
R.setstate(st)
b = mk(ch, a, [[n1, None], [None, None]], [[9, 0], [10**9, 0]], 0, l, free={1: ((s0 + 10**9) % M, 1, 0)})
P = [x[0] for x in b['body']]
b['mode'] = ['head', 'slot']
blk = dict(b=[b], L=[LL(h, dring(ch, b, [P[1]['Bp']], l) + [(row(b, 1), (1, 1))])])
print('object mixing head and line: loose', res(V(ch, blk, 4, LOOSE)), '| by bundle', res(V(ch, blk, 4, FULL)))
c2 = Chain()
c2.h0 = E - 10
nb = note(a, 10, 1)
c2.leaves = [[]] * 12 + [[leaf(a, nb)]] * 700
for md, loose in (('head', LOOSE), ('full', ())):
    c2.N = {}
    b = mk(c2, a, [[nb, None]], [[9, 0]], 0, E + 16)
    b['mode'] = [md]
    r = V(c2, dict(b=[b], L=[]), 4, loose, E - 3)
    r2 = V(c2, dict(b=[b], L=[]), 4, FULL, E - 3)
    c2.N = r[1]
    b = mk(c2, a, [[nb, None]], [[9, 0]], 1, E + 600)
    b['mode'] = ['full']
    print(
        'joiner,',
        md,
        'with l > h, no height test:',
        res(r),
        'then second spend',
        res(V(c2, dict(b=[b], L=[]), 4, FULL, E + 610)),
        '| with test',
        res(r2),
    )
# repeated proof: one x, ring A live at h, ring B live later; then A again
hi = h // 16 * 16
l2 = hi - 3
bA = mk(ch, a, [[n1, None], [None, None]], [[7, 0], [1, 1]], 0, l2)
bB = mk(ch, vic, [[nv, None]], [[999, 0]], 0, l2)
rows = [row(bA, 0), row(bA, 1), row(bB, 0)]
r = V(ch, dict(b=[bA], L=[Lp(hi, rows, [(1, 0), (1, 1), 0])]), 4, FULL, h)
kept = ch.N
ch.N = r[1]
print(
    'repeat: A',
    res(r),
    'B next',
    res(V(ch, dict(b=[bB], L=[Lp(hi, rows, [0, 0, (1, 0)])]), 4, FULL, h + 1)),
    'A again',
    res(V(ch, dict(b=[bA], L=[Lp(hi, rows, [(1, 0), (1, 1), 0])]), 4, FULL, h + 1)),
    'B at hi+64',
    res(V(ch, dict(b=[bB], L=[Lp(hi, rows, [0, 0, (1, 0)])]), 4, FULL, hi + 64)),
)
ch.N = kept
# a body that passes unlifted, anchor in its last 16 blocks: any allowed window?
W = lambda h: [h] + [x for x in range(h - 63, h) if x % 16 == 0]
print(
    'l in life, no window after a merge, at',
    sum(not any(lo_of(x) <= h - LAM + 16 for x in W(h)) for h in range(8192, 8208)),
    'of 16 heights',
)


# counts and ranges: each block creates value or spends without filing unless its shape is tested
def one(b, edit=lambda L: 0, strip=False):
    Ls = [LL(h, [(row(b, 0), (1, 0))])] * (b['C'] > 0)
    [edit(L) for L in Ls]
    return res(V(ch, dict(b=[dict(b, body=[]) if strip else b], L=Ls), 4, FULL))


def empty(L):  # a dead line that shows a ring of no lines
    L['x']['rows'].append(dict(L['x']['rows'][0], C=0))
    L['wit'].append(L['wit'][0])
    L['live'].append(0)


def again(e):  # n1 is filed in epoch 0, then spent again with this value as its epoch
    b, old = mk(ch, a, [[n1, None]], [[9, 0]], 0, l), ch.N
    ch.N = V(ch, dict(b=[b], L=[LL(h, [(row(b, 0), (1, 0))])]), 4, FULL)[1]
    r = one(mk(ch, a, [[n1, None]], [[9, 0]], e, l))
    ch.N = old
    return r


b3 = mk(ch, a, [[None, None, n1]], [[9, 0]], 0, l)
b3['core']['nf'] = b3['core']['nf'][:2]
b3['nx'] = H('nx', sorted(b3['core'].items()))[:32]
b3['d'] = [octet(b3['nx'], [b3['body'][0][0]])]
two = lambda L: L.update(wit=[(dict(p, y=p['y'][:2]), sl, l_) for p, sl, l_ in L['wit']])
bf = mk(ch, a, [[forged, None]], [[10**9 - 1, 0]], 0, l, lv={0: [leaf(a, forged)]})
print(
    'shape: honest',
    one(mk(ch, a, [[n1, None]], [[9, 0]], 0, l)),
    '| negative fee',
    one(mk(ch, a, [[n1, None]], [[787, 0]], 0, l, fee=-777)),
    '| third input',
    one(b3, two),
    '| line without witness',
    one(bf, lambda L: L.update(wit=[])),
    '| again in epoch 0',
    again(0),
    '| again in epoch False',
    again(False),
    '| no groups',
    one(dict(mk(ch, a, [[n1, None]], [[9, 777]], 0, l), C=0)),
    '| dead ring of no lines',
    one(mk(ch, a, [[n1, None]], [[9, 0]], 0, l), empty),
    '| no body',
    one(mk(ch, a, [[n1, None]], [[9, 0]], 0, l), strip=True),
)


# 16 bytes and the shut mark
def f16(hk, fr, l, mark, reads):
    return H('f16', hk, fr, l, mark if reads else 0)[:16]


for reads in (0, 1):
    t = Counter()
    for _ in range(500):
        hk, fr = rb(32), rb(32)
        l0 = R.randrange(4)
        t[sum(f16(hk, fr, l0, 1, reads) == f16(hk, fr, x, 0, reads) for x in range(4))] += 1
    print(
        '16 bytes read the mark' if reads else '16 bytes skip the mark',
        '-> unshut twins that meet the shut core (Sim: 0):',
        dict(t),
    )
