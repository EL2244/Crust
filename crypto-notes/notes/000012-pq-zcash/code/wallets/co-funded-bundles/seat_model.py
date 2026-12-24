# Model of the six co-funding rules, given witnesses. Hashes, signatures and memo entries are ideal.
# A group has C=4 actions. `off` is the set of deleted checks; README.md lists them.
import hashlib, random, sys, itertools

C = 4
M = 2**64
HALF = 2**63


def H(*a):
    return hashlib.blake2b(repr(a).encode(), digest_size=16).hexdigest()


class Acct:
    def __init__(s, n, t=1, hon=True):
        s.n = n
        s.t = t
        s.hon = hon
        s.vr = H('vr', n)
        s.avk = H('pol', t, n, H('hv', s.vr))

    def beta(s, j):
        return H('b', s.vr, j)

    def ak(s, j):
        return H('ak', s.avk, s.beta(j))

    def pk(s, j):
        return H('pk', s.ak(j), H('nk', s.vr, j))

    def fp(s, j):
        return H('fp', j, s.pk(j))


ctr = itertools.count()


def coin():
    return H('co', next(ctr))


def cm(n):
    return H('cm', H('k', n['rcm'], n['pk']), n['psi'], n['v'])


def sp(a, v, j=1):
    return dict(k='s', a=a, j=j, v=v, pk=a.pk(j), psi=coin(), rcm=coin(), th=coin())


def out(a, v, j=1, text='', entry=True, rcm=True, ovk=None):  # j<0: inner (own) index
    r = coin()
    psi = coin()
    fp = a.fp(j)
    return dict(
        ovk=ovk,
        k='o',
        a=a,
        j=j,
        v=v,
        pk=a.pk(j),
        psi=psi,
        r=r,
        fp=fp,
        text=text,
        th=coin(),
        entry=entry,
        good=rcm,
        rcm=H('rcm', r, fp, v, text, psi) if rcm else coin(),
    )


def void():
    return dict(
        k='o', a=None, j=0, v=0, pk=0, psi=coin(), rcm=coin(), th=coin(), entry=False, good=True, fp=0, text='', r=0
    )


def al(x):
    return H(x['k'], x['th'], cm(x))


def gam(off, z, lo, hi, K, untag=False):
    if untag or 'tag' in off:
        return H('range', z, lo, hi)
    return H('seat', z, lo, hi, () if 'K' in off else tuple(K))


def mark(off, vr, rest, D):
    return H('mark', vr, 0 if 'mrest' in off else rest, 0 if 'mD' in off else D)


def ent(x, p):
    return H('ent', cm(x), p, x['fp'], x['r'], x['v'], x['text'])


def build(off, gs, K, fee, vbal=0, part=None, mask=None):
    # gs: the groups, each a dict of own (its account), acts (its actions), lo and hi (its tile),
    #     mk (it carries its account's mark) and untag (its gamma is hashed as in a solo bundle).
    # K: positions (group, slot) of the common outputs. fee: (account, value of the fee note, fee cap).
    # part: the transparent part, as (owner, value of its inputs, [(payee, value)]).
    c = len(gs)
    sig = random.getrandbits(64) if mask is None else mask
    b = dict(gs=gs, K=K, fee=fee, vbal=vbal, part=part, c=c)
    b['kchg'] = H('k', coin(), fee[0].pk(-9))
    for j, g in enumerate(gs):
        for x in g['acts']:
            if x['k'] == 'o' and isinstance(x['text'], tuple) and x['text'][0] == 'rec' and 'D' not in g:
                N = sum(y['v'] if y['k'] == 's' else -y['v'] for q in gs[g['lo'] : g['hi']] for y in q['acts'])
                x['text'] = '' if g['hi'] == c and g['own'].hon else (x['text'][1] if K else 0, N, g['lo'], g['hi'])
                if x['good']:
                    x['rcm'] = H('rcm', x['r'], x['fp'], x['v'], x['text'], x['psi'])
        while len(g['acts']) < C:
            g['acts'].append(void())
        net = sum(x['v'] if x['k'] == 's' else -x['v'] for x in g['acts'])
        sig = (sig + net - (vbal if j == 0 else 0) - (fee[1] if j == c - 1 else 0)) % M
        if 'D' in g:
            continue  # copied group
        g['sig'] = sig
        g['als'] = [al(x) for x in g['acts']] + [H('fee', b['kchg'], fee[1], fee[2]) if j == c - 1 else 0]
        g['bs'] = [g['own'].beta(x['j']) if x['k'] == 's' else coin() for x in g['acts']]
        g['aks'] = [H('ak', g['own'].avk, z) for z in g['bs']]
        g['rho'] = coin()
        g['rest'] = H('link', H('acts', *g['als']), g['rho'], sig)
    for j in [c - 1] + list(range(c - 1)):
        g = gs[j]
        if 'D' in g:
            continue
        g['z'] = mark(off, g['own'].vr, g['rest'], gs[-1]['D']) if j < c - 1 and g.get('mk') else coin()
        g['D'] = H(
            'desc', H('rk', gam(off, g['z'], g['lo'], g['hi'], g.get('K', K), g.get('untag')), *g['aks']), g['rest']
        )
    b['memo'] = sorted(
        ent(x, (j, i)) for j, g in enumerate(gs) for i, x in enumerate(g['acts']) if x['k'] == 'o' and x['entry']
    )
    b['rec'] = H('rec', fee[0].vr, b['kchg'], fee[1])
    b['tx'] = H(
        'tx',
        vbal,
        [g['D'] for g in gs],
        b['memo'],
        b['rec'],
        part and (part[0].n, part[1], [(p.n, v) for p, v in part[2]]),
    )
    return b


def valid(off, b):  # action statements: ring, ranges, keys; transparent rule
    p = b['part']
    acts = [x for g in b['gs'] for x in g['acts']]
    vs = [x['v'] for x in acts] + list(b['fee'][1:]) + [abs(b['vbal'])] + ([p[1], *(v for _, v in p[2])] if p else [])
    if any(type(v) is not int or not 0 <= v < 2**51 for v in vs) and 'range' not in off:
        return False
    if any(x['k'] not in ('s', 'o') or (x['pk'] == 0 and x['v'] != 0) for x in acts) and 'unused' not in off:
        return False
    if (b['c'] != len(b['gs']) or any(len(g['acts']) != C for g in b['gs'])) and 'count' not in off:
        return False
    t = sum(x['v'] if x['k'] == 's' else -x['v'] for g in b['gs'] for x in g['acts'])
    if t - b['fee'][1] != b['vbal'] or b['fee'][2] > b['fee'][1]:
        return False
    if any(x['k'] == 's' and x['a'] is not g['own'] for g in b['gs'] for x in g['acts']):
        return False
    return (b['vbal'] == 0) if p is None else sum(v for _, v in p[2]) <= p[1] + b['vbal']


def device(off, a, b, j0, lie={}):
    gs = b['gs']
    c = b['c']
    K = lie.get('K', gs[j0].get('K', b['K']))
    lo, hi = lie.get('sign', (gs[j0]['lo'], gs[j0]['hi']))
    tmp = lie.get('tmp')
    if not 0 <= lo < hi <= c:
        return None
    if tmp and 'tmp' not in off:
        return None
    card = tmp or a
    op = []
    for j, g in enumerate(gs):
        own = lo <= j < hi
        o = dict(z=g['z'], lo=g['lo'], hi=g['hi'], sig=g['sig'])
        o.update({} if own else lie.get(j, {}))
        aks = [H('ak', card.avk, z) for z in g['bs']] if own else g['aks']
        o['rest'] = H('link', H('acts', *g['als']), g['rho'], o['sig'])
        ga = (
            gam(off, g['z'], g['lo'], g['hi'], g.get('K', b['K']), g.get('untag'))
            if ('gam' in off and not own)
            else gam(off, o['z'], o['lo'], o['hi'], K)
        )
        if (own or 'open' not in off) and H('desc', H('rk', ga, *aks), o['rest']) != g['D']:
            return None
        op.append(o)
    R = []
    j = 0
    if 'tile' in off:
        R = lie.get('R') or sorted({(o['lo'], o['hi']) for o in op})
    else:
        while j < c:
            l, h = op[j]['lo'], op[j]['hi']
            if l != j or h <= l or h > c or any((op[i]['lo'], op[i]['hi']) != (l, h) for i in range(l, h)):
                return None
            R.append((l, h))
            j = h
    if (lo, hi) not in R and 'own' not in off:
        return None  # the signed range must be a tile
    G = [r for r in R if r[1] < c]
    L = R[-1]
    puts = []
    kin = []
    for l, h in G:
        p = (op[h - 1]['sig'] - op[l - 1]['sig'] + (b['vbal'] if l == 0 else 0)) % M
        if p >= HALF and 'neg' in off:
            p -= M  # mutant: signed reading
        puts.append(p)
        m = op[h - 1]['z'] == mark(off, a.vr, op[h - 1]['rest'], gs[-1]['D'])
        kin += [y.n for y in getattr(a, 'kin', []) if op[h - 1]['z'] == mark(off, y.vr, op[h - 1]['rest'], gs[-1]['D'])]
        if (l, h) == (lo, hi):
            if not m and 'mown' not in off:
                return None
        elif m and 'moth' not in off:
            return None
    if (len(set(K)) != len(K) or any(not (0 <= j < c and 0 <= i < C) for j, i in K)) and 'dup' not in off:
        return None
    com = []
    kept = 0
    priv = []
    vK = 0

    def line(x, p, own):
        if 'rcm' not in off and x['rcm'] != H('rcm', x['r'], x['fp'], x['v'], x['text'], x['psi']):
            return False
        if 'entry' not in off and ent(x, p) not in b['memo']:
            return False
        return (x['j'] < 0) == own and (not own or x['pk'] == a.pk(x['j']))

    for p in K:
        x = gs[p[0]]['acts'][p[1]]
        if x['k'] != 'o' or (p[0] < L[0] and 'last' not in off):
            return None
        if not (line(x, p, False) and x['pk'] != 0):
            return None
        com.append((x['fp'], x['v'], x['text']))
        vK += x['v']
    if sum(puts) > vK and 'sum' not in off:
        return None
    texts = []
    fst = [j for j in range(lo, hi) if any(x['k'] == 's' for x in gs[j]['acts'])][: 1 if 'each' in off else 99]
    for j in range(lo, hi):
        for i, x in enumerate(gs[j]['acts']):
            if x['k'] == 's' or (j, i) in K or x['pk'] == 0:
                continue
            if line(x, (j, i), True):
                kept += x['v']
                texts += [(j, x['text'])] if x['text'] != '' else []
            elif line(x, (j, i), False):
                priv.append((x['fp'], x['v'], x['text']))
            else:
                return None
    hold = hi == c
    put = vK - sum(puts) if hold else puts[next(i for i, r in enumerate(G) if r[0] <= lo < r[1])]
    N = sum(x['v'] if x['k'] == 's' else -x['v'] for j in range(lo, hi) for x in gs[j]['acts'])
    if 'net' not in off and put != (N + vK - b['fee'][1] - b['vbal'] if hold else N):
        return None
    names = [cm(x) for j in range(lo, hi) for x in gs[j]['acts'] if x['k'] == 's'] + (
        ['id'] if b['part'] and b['part'][1] and (hold or 'idn' in off) else []
    )
    want = [] if hold else [(j, (com[0][0] if com else 0, put, lo, hi)) for j in fst]
    if 'name' not in off and any(t not in texts for t in want):
        return None
    if 'one' not in off and any(t not in want for t in texts):
        return None
    if hold and not tmp and b['rec'] != H('rec', a.vr, b['kchg'], b['fee'][1]):
        return None
    lane = lie.get('lane', False)
    if lane and not hold and 'lane' not in off:
        return None
    sec = None
    if hold and b['part']:
        sec = (
            b['part'][1],
            [(p.n, v) for p, v in b['part'][2]],
            b['part'][1] + b['vbal'] - sum(v for _, v in b['part'][2]),
        )
    if hold and b['part'] and b['part'][1] and not lane and (kept or b['fee'][1] > b['fee'][2]):
        return None
    return (
        dict(
            names=names,
            kin=kin,
            acct=a.n,
            seats=len(R),
            hold=hold,
            put=put,
            com=sorted(com),
            priv=sorted(priv),
            cap=b['fee'][2] if hold else 0,
            sec=sec,
        ),
        (card.avk, lo, hi),
        lane,
    )


def consent(off, act, s):
    for f in ('acct', 'seats', 'hold', 'put', 'com', 'priv', 'sec'):
        if 'a' + f not in off and act[f] != s[f]:
            return False
    if 'held' in act and act['held'] not in s['names']:
        return False
    if 'akin' not in off and not set(s['kin']) <= set(act.get('kin', [])):
        return False
    return 'acap' in off or s['cap'] <= act['cap']


def untagdev(a, b, j0):  # a holder on another rule (net <= vbal), with an untagged gamma
    g = b['gs'][j0]
    net = sum(x['v'] if x['k'] == 's' else -x['v'] for x in g['acts']) - b['fee'][1]
    return g.get('untag') and net <= b['vbal']


def play(off, b, presses, acts, fee=0):
    # presses: (acct, member, group, lie, actkey). returns verdict
    if not valid(off, b):
        return 'invalid'
    sig = {}
    lanes = set()
    scr = {}
    for a, m, j, lie, ak in presses:
        if lie.get('untag'):
            if untagdev(a, b, j):
                sig.setdefault((a.avk, b['gs'][j]['lo'], b['gs'][j]['hi']), set()).add(m)
            continue
        r = device(off, a, b, j, lie)
        if r is None:
            continue
        if ak not in acts:
            acts[ak] = r[0]
        if not consent(off, acts[ak], r[0]):
            continue
        sig.setdefault(r[1], set()).add(m)
        scr.setdefault(a, []).append((ak, r[0]))
        if r[2]:
            lanes.add(a)
    for j, g in enumerate(b['gs']):
        o = g['own']
        if o.hon and not any(k[0] == o.avk and k[1] <= j < k[2] and len(v) >= o.t for k, v in sig.items()):
            return 'refused'
    p = b['part']
    if p and p[1] and p[0].hon and p[0] not in lanes:
        return 'refused'
    outs = [(x, (j, i)) for j, g in enumerate(b['gs']) for i, x in enumerate(g['acts']) if x['k'] == 'o']
    found = lambda x, q: x['good'] and ent(x, q) in b['memo']
    bad = []
    PL = {}
    ND = {}
    for a in {g['own'] for g in b['gs'] if g['own'].hon} | ({p[0]} if p and p[1] and p[0].hon else set()):
        pool = PL[a] = {}
        loss = sum(x['v'] for g in b['gs'] for x in g['acts'] if x['k'] == 's' and x['a'] is a) + (
            p[1] if p and p[0] is a else 0
        )
        loss -= sum(x['v'] for x, q in outs if x['a'] is a and x['j'] < 0 and found(x, q)) + (
            b['fee'][1] - fee if b['fee'][0] is a else 0
        )
        if a not in scr:
            ND[a] = loss - fee
            [pool.setdefault(q, x['v']) for x, q in outs if b['gs'][q[0]]['own'] is a and x['j'] > 0]
            continue
        A = acts[scr[a][0][0]]
        ex = sum(v for _, v in A['sec'][1]) + A['sec'][2] if A['sec'] else 0
        if loss > A['put'] + sum(l[1] for l in A['priv']) + A['cap'] + ex or (loss > 0 and A['acct'] != a.n):
            bad.append('over')
        if any(s != scr[a][0][1] for _, s in scr[a]):
            bad.append('screens')
        if any(
            y in scr and y.n not in A.get('kin', []) and a.n not in acts[scr[y][0][0]].get('kin', [])
            for y in getattr(a, 'kin', [])
        ):
            bad.append('twice by seed')
        if A.get('retry') in scr:
            bad.append('twice by retry')
        if A['seats'] == 1 and len({g['own'] for g in b['gs']}) > 1:
            bad.append('unmeant joint')
        for l in A['com'] + A['priv']:
            hit = [q for x, q in outs if (x['fp'], x['v'], x['text']) == l and found(x, q)]
            if len(hit) < (A['com'] + A['priv']).count(l):
                bad.append('miss')
            hit.sort(key=lambda q: (b['gs'][q[0]]['own'] is not a) if l in A['priv'] else -q[0])
            for q in (
                hit[: (A['com'] + A['priv']).count(l)] if len(set(hit)) <= (A['com'] + A['priv']).count(l) else hit
            ):
                pool[q] = l[1]
        ND[a] = loss - ex - (fee if b['fee'][0] is a else 0)
        f0 = next(
            (j for j, g in enumerate(b['gs']) if any(x['k'] == 's' and x['a'] is a and x['v'] > 0 for x in g['acts'])),
            None,
        )
        if not A['hold'] and f0 is not None:  # the restored reader
            rc = {
                x['text']
                for x, q in outs
                if x['a'] is a and x['j'] < 0 and found(x, q) and x['text'] != '' and ('rgrp' in off or q[0] == f0)
            }
            if len(rc) != 1:
                bad.append('norow')
            else:
                t = rc.pop()
                rows = sorted(
                    (x['fp'], x['v'], x['text'])
                    for x, q in outs
                    if x['j'] > 0
                    and found(x, q)
                    and (x.get('ovk') or b['gs'][q[0]]['own']) is a
                    and ('rrng' in off or t[2] <= q[0] < t[3])
                )
                if t[1] != A['put'] or t[0] not in ([l[0] for l in A['com']] or [0]) or rows != A['priv']:
                    bad.append('false row')
    for r in range(1, len(ND) + 1):
        for U in itertools.combinations(ND, r):
            if sum(ND[a] for a in U) > sum({q: v for a in U for q, v in PL[a].items()}.values()):
                bad.append('sink')
    return 'LOSS ' + ','.join(sorted(set(bad))) if bad else 'mined'
