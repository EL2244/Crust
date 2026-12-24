# Toy checks of the rule for sorted covers: truncated batches, cuts, and rebuilding the runs after one is dropped.
# free terms by sha256; a node's q1 = G(hd, root, depth, place); modes: none, fill (V fills the count), nib (place =
# 16(c-1)+i, depth 8; V as is)
# nib is the rule; none and fill are controls
import hashlib, random, math

G = lambda *a: hashlib.sha256(repr(a).encode()).hexdigest()[:16]


def level(ch, mode):  # ch: list of (label, obj); fours from the left, a lone last child goes up bare
    gs = [ch[i : i + 4] for i in range(0, len(ch), 4)]
    up = []
    if len(gs[-1]) == 1 and len(gs) > 1:
        up = gs.pop()
    c = len(gs)
    d = 8 if mode == 'nib' and c > 1 else math.ceil(math.log2(c)) if c > 1 else 0
    pl = [16 * (c - 1) + i if mode == 'nib' else i for i in range(c)]
    root = G('root', [G('msg', [x['lab'] for x in g]) for g in gs], pl)
    out = []
    for g, p in zip(gs, pl):
        hd = [x['lab'] for x in g]
        out.append(dict(ch=g, hd=hd, root=root, d=d, p=p, lab=G('q', hd, root, d, p, c if mode == 'fill' else 0)))
    return out + up


def tree(ch, mode):
    while len(ch) > 1:
        ch = level(ch, mode)
    return ch[0]


leaf = lambda i: dict(lab=G('leaf', i), id=i)


def live(n, dead):
    return n['id'] not in dead if 'id' in n else any(live(x, dead) for x in n['ch'])


def nodes(n, dead):
    return [] if 'id' in n or not live(n, dead) else [n] + sum((nodes(x, dead) for x in n['ch']), [])


def V(top, dead, mode):  # emptied nodes are cut; labels recomputed
    N = nodes(top, dead)
    cnt = {}
    for n in N:
        cnt[n['root']] = cnt.get(n['root'], 0) + 1
    return all(
        n['lab'] == G('q', n['hd'], n['root'], n['d'], n['p'], cnt[n['root']] if mode == 'fill' else 0) for n in N
    )


def shape(n, h=0):
    return sorted((x['d'], x['p'], len(x['hd'])) for x in nodes(n, set()))


def roots(n):
    return len({x['root'] for x in nodes(n, set())})


random.seed(1)
for mode in ('none', 'fill', 'nib'):
    # reuse of any interval of honest level-1 nodes of a run of s under new upper nodes
    tr = ok = 0
    for s in range(8, 65):
        L1 = [x for x in level([leaf(i) for i in range(s)], mode) if 'ch' in x]
        for a in range(len(L1)):
            for b in range(a + 1, len(L1) + 1):
                if b - a == len(L1):
                    continue
                sub = L1[a:b]
                ids = [y['id'] for x in sub for y in x['ch']]
                if len(ids) < 4:
                    continue
                t = tree(sub, mode)
                can = tree([leaf(i) for i in ids], mode)
                tr += 1
                ok += V(t, set(), mode) and shape(t) == shape(can) and roots(t) == roots(can) and t['lab'] != can['lab']
    # cut of one ring of C groups in a run of 60
    cut = {}
    for C in (1, 4, 5, 7):
        k = sum(V(tree([leaf(i) for i in range(60)], mode), set(range(a, a + C)), mode) for a in range(60 - C))
        cut[C] = (k, 60 - C)
    half = sum(V(tree([leaf(i) for i in range(60)], mode), set(random.sample(range(60), 30)), mode) for _ in range(300))
    print(
        mode,
        'truncations that pass V and the shape test with other bytes',
        ok,
        'of',
        tr,
        '| cuts still valid',
        cut,
        'half cut',
        half,
        'of 300',
    )


# rebuilding the runs after one run is taken out: long rings in sort order (closing the open run) against long rings set
# last
def runs(L, inline):
    R = []
    cur = []
    big = []
    for r in L:
        if r[1] >= 8:
            if inline:
                if cur:
                    R.append(cur)
                    cur = []
                R.append([r])
            else:
                big.append([r])
            continue
        cur.append(r)
        if sum(x[1] for x in cur) >= 58:
            R.append(cur)
            cur = []
    return R + ([cur] if cur else []) + big


for inline in (1, 0):
    bad = n = 0
    for _ in range(2000):
        L = [(i, random.choice([1] * 40 + [2] * 6 + [7, 9])) for i in range(random.randint(20, 200))]
        R = runs(L, inline)
        k = random.randrange(len(R))
        Q = R[:k] + R[k + 1 :]
        n += 1
        bad += runs(sorted(sum(Q, [])), inline) != Q
    print('run rebuild fails, long rings', 'inline' if inline else 'last', bad, n)
# runs pulled from two offers whose candidate sets differ by 3%: share of (run 1 of A, run 2 of B) that is canonical
bad = 0
for _ in range(2000):
    U = [(i, 1) for i in range(130)]
    A = [x for x in U if random.random() > 0.03]
    B = [x for x in U if random.random() > 0.03]
    a, b = runs(A, 0)[0], runs(B, 0)[1]
    bad += bool(set(a) & set(b)) or runs(sorted(a + b), 0) != [a, b]
print('mixed runs off the shape', bad, 2000)
