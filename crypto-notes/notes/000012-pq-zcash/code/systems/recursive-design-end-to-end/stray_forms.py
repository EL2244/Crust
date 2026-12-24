# No witnessed form is stray, on terms (free hashes), with toy cells of two actions. The forger holds ALL host secrets
# and given signatures; balance, paths, history are NOT checked (more power).
import random, copy, collections

H = lambda *a: a


def note(acct, k, v, psi, rcm):
    return dict(ak=H('ak', acct, ('b', acct, k)), nk=('nk', acct, k), v=v, psi=psi, rcm=rcm)


kap = lambda N: H('own', N['rcm'], H('pk', N['ak'], H('hnk', N['nk'])))
cmN = lambda N: H('cm', kap(N), N['psi'], N['v'])
nf = lambda N, e: H('nf', H('mk', N['nk'], N['ak'], N['rcm'], N['psi']), e)
MUT = 'none'


def form(W, e, fee):  # the form rules; None if a rule fails
    cs = W['cells']
    c = len(cs)
    o = [None] * c
    A = []
    pairs = []
    if not cs[0]['new'] and MUT != 'no first source':
        return None
    for j, x in enumerate(cs):
        o[j] = bool(x['new'] or o[j - 1]) and not x['clear']
    if not cs[0]['new'] and o[-1]:
        return None
    for j, x in enumerate(cs):
        if x['new'] and o[j - 1] and MUT != 'no owed test':
            return None
        if not x['new'] and x['rho'] != cs[j - 1]['rho'] and MUT != 'no passed source':
            return None
        al = []
        for p, a in enumerate(x['acts']):
            if a[0] == 's':
                if a[2]['ak'] != x['aks'][p]:
                    return None
                al.append(H('sp', a[1], cmN(a[2])))
                pairs.append((nf(a[2], e), nf(a[2], e + 1)))
            else:
                psi = H('pad', x['rho'], a[4])
                cm = H('cm', a[2], psi, a[3])
                al.append(H('out', a[1], cm))
                pairs.append((cm, psi))
        if x['clear']:
            gs = [cmN(a[2]) for a in x['acts'] if a[0] == 's'] + ([H('u', W['id'])] if W['id'] else [])
            if (x['rho'] != H('rho', x['tau'], x['g']) or x['g'] not in gs) and MUT != 'no ground':
                return None
        if e > x['eb'] or (j < c - 1 and len(x['acts']) != 2) or not x['acts']:
            return None
        A.append(
            H(
                'cell',
                H('rk', x['gam'], *x['aks']),
                H('link', tuple(al), H('fee', *W['fn']) if j == c - 1 else 0, x['rho'], x['sig'], o[j], x['eb']),
            )
        )
    k, w, cap = W['fn']
    if not fee <= cap <= w:
        return None
    sd = (len(pairs), W['id'], W['memo'], tuple(A))
    return dict(sd=sd, tx=H('tx', sd), A=A, pairs=pairs, chg=H('cm', k, A[-1], w - fee), e=e, fee=fee)


def plan(r, P, notes):
    co = lambda *x: ('co', P) + x
    n = r.randint(1, 4)
    idd = r.choice([0, 0, 'i1'])
    k = r.randint(0 if idd else 1, min(n, 2))
    ins = r.sample(notes, k)
    acct = 'h' if k else ('ot', P)  # host's one-time key: the forger may sign under it freely
    acts = [('s', co('t', i), N) for i, N in enumerate(ins)] + [
        ('o', co('t', 9 + i), ('kap', P, i), 1, co('s', i)) for i in range(n - k)
    ]
    r.shuffle(acts)
    g = H('u', idd) if idd else cmN([a for a in acts if a[0] == 's'][0][2])
    rho = H('rho', co('tau'), g)
    cs = []
    done = False
    for j in range(0, n, 2):
        ac = acts[j : j + 2]
        cl = not done and (bool(idd) or any(a[0] == 's' for a in ac))
        done |= cl
        cs.append(
            dict(
                acts=ac,
                aks=[
                    ac[p][2]['ak'] if p < len(ac) and ac[p][0] == 's' else H('ak', acct, co('b', j, p))
                    for p in range(2)
                ],
                gam=co('g', j),
                rho=rho,
                sig=co('sg', j),
                eb=3,
                new=j == 0,
                clear=cl,
                tau=co('tau'),
                g=g,
            )
        )
    return dict(cells=cs, id=idd, memo='m', fn=(('kap', P, '*'), 2, r.randint(1, 2)))


def play(r, mut):
    notes = [note('h', i % 2, 1, ('psi0', i), ('rcm0', i)) for i in range(3)]
    own = note('x', 0, 1, 'xp', 'xr')
    Ps = [plan(r, P, notes) for P in range(3)]
    shown = set()
    opn = set()
    rel = {}
    signed = set()
    for P, W in enumerate(Ps):
        f = form(W, 0, 0)
        if mut == 'sign at plan':
            signed.add(f['tx'])
        for cm, psi in f['pairs']:
            if cm[0] == 'cm' and r.random() < 0.3:
                shown.add(psi)
                opn.add(cm)
        if r.random() < 0.3:
            shown.add(f['A'][-1])
        for _ in range(r.choice([0, 1, 1, 2])):
            g = form(W, r.randint(0, 3), r.randint(0, 1))
            rel[g['tx']] = W
            signed.add(g['tx'])
            shown |= set(g['A']) | {t for p in g['pairs'] for t in p} | {g['chg']}
    if r.random() < 0.5:
        shown.add(nf(r.choice(notes), r.randint(0, 4)))
    W = copy.deepcopy(r.choice(Ps))
    for _ in range(r.randint(0, 4)):
        m = r.randrange(11)
        j = r.randrange(len(W['cells']))
        x = W['cells'][j]
        p = r.randrange(len(x['acts']))
        Q = r.choice(Ps)
        y = r.choice(Q['cells'])
        if m == 0:
            W['memo'] = 'm2'
        elif m == 1:
            W['id'] = r.choice([0, 'i1', 'ix'])
        elif m == 2:
            x['acts'][p] = ('s', 'xt', own)
            x['aks'][p] = own['ak']
        elif m == 3:
            x['acts'][p] = ('o', 'xt', 'xk', 1, 'xs')
        elif m == 4:
            for z in W['cells']:
                z['aks'] = [
                    (
                        z['acts'][q][2]['ak']
                        if q < len(z['acts']) and z['acts'][q][0] == 's'
                        else H('ak', 'x', ('b', 'x', 0))
                    )
                    for q in range(2)
                ]
        elif m == 5:
            W['cells'][j] = copy.deepcopy(y)
            W['cells'][j]['new'] = r.random() < 0.5 or j == 0
        elif m == 6:
            q = r.randrange(len(y['acts']))
            x['acts'][p] = y['acts'][q]
            x['aks'][p] = y['aks'][q]
        elif m == 7:
            g = r.choice([cmN(own), H('u', W['id'])] + [cmN(N) for N in notes])
            for z in W['cells'][j:]:
                z['g'] = g
                z['tau'] = 'xt'
                z['rho'] = H('rho', 'xt', g)
            x['new'] = True
            x['clear'] = True
        elif m == 8:
            W['fn'] = r.choice([Q['fn'], ('xk', 2, 2)])
        elif m == 9:
            x['clear'] = not x['clear']
        elif len(W['cells']) > 1:
            W['cells'].pop(j)
            W['cells'][0]['new'] = True
    # take over: own spends and keys, honest outputs and rho kept, a cell grounded on an own note, random bits
    if r.random() < 0.6:
        for z in W['cells']:
            z['acts'] = [('s', 'xt', own) if a[0] == 's' else a for a in z['acts']]
            z['aks'] = [own['ak']] * 2
            z['new'] = r.random() < 0.5
            z['clear'] = r.random() < 0.5
        if r.random() < 0.7:
            z = r.choice(W['cells'])
            z['acts'][0] = ('s', 'xt', own)
            for y in (W['cells'] if r.random() < 0.5 else [z]):
                y['g'] = cmN(own)
                y['tau'] = 'xt'
                y['rho'] = H('rho', 'xt', cmN(own))
        if r.random() < 0.7:
            W['id'] = r.choice([0, 'ix'])
    Y = form(W, r.randint(0, 3), r.randint(0, 2))
    if Y is None:
        return 'no witness'
    for x in W['cells']:  # signature rules
        av = {a[1] for a in x['aks']}
        if mut != 'no one account' and len(av) > 1:
            return 'no witness'
        if mut != 'no signature' and x['aks'][0][1] == 'h' and Y['tx'] not in signed:
            return 'no witness'
    if mut != 'no id test' and W['id'] and any(Q['id'] == W['id'] for Q in Ps) and Y['tx'] not in rel:
        return 'id test refuses'
    ws = Y['A'] + [t for p in Y['pairs'] for t in p] + [Y['chg']]
    if Y['tx'] not in rel:
        return 'STRAY, foreign tx' if any(t in shown or t in opn for t in ws) else 'foreign'
    T = form(rel[Y['tx']], Y['e'], Y['fee'])
    return (
        'form of a plan'
        if T and (T['sd'], T['pairs'], T['chg']) == (Y['sd'], Y['pairs'], Y['chg'])
        else 'STRAY, altered plan'
    )


for mut in [
    'none',
    'no id test',
    'sign at plan',
    'no signature',
    'no one account',
    'no first source',
    'no owed test',
    'no passed source',
    'no ground',
]:
    MUT = mut
    r = random.Random(3)
    print(mut, dict(collections.Counter(play(r, mut) for _ in range(100000 if mut == 'none' else 12000))))
