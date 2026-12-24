# play.py [calm|diff|paid]: random scripts on the light wallet (no argument: all three)
from wallet import *


def calm(z):  # calm scripts, one closed fact swapped, session clocks on or off
    sd, sec, fl = z
    v = []
    for w in (0, 1):
        on(fl)
        r = random.Random(sd)
        W, A, B, C, Z, b, c = start(sd, 9)
        d = B.issue()
        W.mine([C.pay(d, 5)], n=9)
        star = r.randrange(5)
        if fl:
            A.ph, C.ph = (1, 3) if sec != 'clock' or not w else (3, 1)
        for i in range(6):
            X, ad, val = r.choice(((A, b), (A, c), (C, d), (A, B.issue()))) + (r.choice((5, 40, 120)),)
            if i == star:
                X, ad, val = dict(
                    payee=(A, [b, c][w], 40),
                    acct=([A, C][w], [b, d][w], 40),
                    value=(A, b, [5, 90][w]),
                    void=(A, [b, None][w], 40 * (1 - w)),
                    clock=(A, b, 40),
                )[sec]
            f = X.pay(ad, val)
            W.mine([f if type(f) is dict else None], n=9 + r.randrange(3))
        v.append(W.view())
    return v[0] == v[1]


# a random script with holds, retries, cancels, voids and forks; one request has a closed fact swapped
def world(sec, w, sd, N=30):
    W, A, B, C, Z, b, c = start(sd, 10 if 'big' in FL else 8)
    d = B.issue()
    W.mine([C.pay(d, 5)], n=FIN + 1)
    W.mine([A.pay(None, 0), C.pay(None, 0)], n=FIN + 1 + sd % 5)
    R = lambda *k: random.Random(repr((sd,) + k))
    star = R('s').randrange(4)
    Q = {}
    pend = []
    na = 0

    def ask(i):
        q = Q[i]
        if any(p['debt'] == i and p['st'] and q['w'].mined(p, W.c) for p in q['w'].P):
            return
        q['w'].vd = q.get('vd', 0)
        f = q['w'].pay(q['ad'], (5 if 'big' not in FL or i % 3 else 120) * bool(q['ad']), debt=i, lent=q['lent'])
        if type(f) is str:
            pend.append(i)
        else:
            q['f'] = f
            q['vd'] = 0

    out = lambda: [
        i
        for i, q in Q.items()
        if q.get('f') and not q['w'].mined(q['f']['P'], W.c) and not q.get('x') and i not in pend
    ]

    def mn(fs, par=None):
        ok = []
        for f in fs:
            if post(par or W.c, ok + [f]):
                ok.append(f)
        return ok

    for t in range(N):
        r = R(t)
        op = r.choices(
            ['ask', 'mine', 'retry', 'cancel', 'void', 'bump', 'fork', 'tick', 'long'], [5, 4, 2, 1, 1, 1, 1.5, 2, 0.3]
        )[0]
        o = out()
        if W.c.t > 100:
            break
        if op == 'ask':
            i = 100 + na
            u = r.random()
            q = dict(w=A, ad=b if u < 0.5 else c if u < 0.7 else B.issue() if u < 0.8 else d, lent=r.random() < 0.4)
            if q['ad'] is d:
                q['w'] = C
            if na == star:
                q.update(w=A, ad=b)
                if w:
                    q.update(
                        dict(payee=dict(ad=c), acct=dict(w=C, ad=d), lent=dict(lent=not q['lent']), void=dict(ad=None))[
                            sec
                        ]
                    )
            Q[i] = q
            na += 1
            ask(i)
            continue
        if op in ('retry', 'cancel', 'void', 'bump') and o:
            i = r.choice(o)
            q = Q[i]
            if op == 'bump':
                f = q['w'].re(q['f']['P'], 2)
                q['f'] = f if type(f) is dict else q['f']
            else:
                q['f']['P']['stop'] = True
                if op == 'void':
                    q.update(ad=None, vd=1)
                if op == 'cancel':
                    q['x'] = 1
                    q['f']['P']['er'] = 1
                else:
                    ask(i)
            continue
        if op == 'fork':
            k = r.randrange(1, FIN)
            W.fork(
                k,
                mn(
                    [
                        f
                        for x in W.c.anc[W.c.t - k + 1 :]
                        for f in x.fs
                        if f['P']['debt'] and R(t, f['P']['debt']).random() < 0.5
                    ],
                    W.c.anc[W.c.t - k],
                ),
            )
        elif op == 'mine':
            W.mine(mn([Q[i]['f'] for i in o if R(t, i).random() < 0.6]))
        else:
            W.mine(n=1 if op == 'tick' else 13)
        W.pool.append((W.c.t, 'blk%d' % sum(len(x.fs) for x in W.c.anc)))
        for i in out():
            q = Q[i]
            if not post(W.c, [q['f']]):
                f = q['w'].re(q['f']['P'], q['f']['fee']) if not q['f']['P']['stop'] else 'no'
                if type(f) is dict:
                    q['f'] = f
                else:
                    q['f']['P']['stop'] = True
                    pend.append(i)
        pp = list(pend)
        pend.clear()
        for i in pp:
            ask(i)
    return W.view()


def job(z):
    cf, sec, sd = z
    v = []
    try:
        for w in (0, 1):
            on(cf)
            v.append(world(sec, w, sd))
    except Exception as e:
        return 'ERR ' + repr(e)[:50]
    nz = lambda x: x if len(x) > 2 or x[1][:3] == 'blk' else (x[0], 'none')
    d = next(((x, y) for x, y in zip(*v) if nz(x) != nz(y)), None)
    return (
        'same'
        if not d
        else (
            '%s|%s' % (d[0][1], d[1][1])
            if len(d[0]) != len(d[1]) or len(d[0]) == 2
            else ','.join(n for n, x, y in zip('t n p0 parts l fee share'.split(), *d) if x != y)
        )
    )


def paid(z):  # random play with a hostile borrower; checks on every block
    cf, sd = z
    on(cf)
    M = collections.Counter()
    r = random.Random(sd)
    deep = 'deep' in FL
    W, A, B, C, Z, b, c = start(sd, 8)
    W.mine(n=FIN + 1)
    ads = [b, c, B.issue(), C.issue()]
    own = {id(b): B, id(c): C, id(ads[2]): B, id(ads[3]): C}
    Q = {}
    out = []
    top = [W.c.t]

    def ask(i):
        q = Q[i]
        if q.get('x') or any(p['debt'] == i and A.mined(p, W.c) for p in A.P):
            return True
        if any(p['debt'] == i and not p['stop'] and W.c.t <= p['lm'] + F.LIFE for p in A.P):
            return False
        f = A.pay(q['ad'], q['v'], debt=i, lent=q['lent'])
        if type(f) is dict:
            out.append(f)
            M['lent'] += f['P']['lent']
            M['home'] += q['lent'] and not f['P']['lent']
        else:
            M[f] += 1
        return False

    def blk(par, pr):
        ok = []
        for f in r.sample(out, len(out)):
            f = borrow(W, f['P'], par) if f['P']['lent'] else f
            if f and r.random() < pr and len(ok) < 6 and post(par, ok + [f]):
                ok.append(f)
        return ok

    def mon():
        d = collections.Counter(p['debt'] for p in A.P if p['debt'] and onchain(A, p, W.c))
        M['TWICE'] |= any(n > 1 for n in d.values())
        M['STRAND'] |= any(
            p['st'] and onchain(A, p, W.c) and all(o['a'] != p['f']['a'] for o in W.c.sync(own[id(p['st'])].A).values())
            for p in A.P
            if p['debt']
        )

    for t in range(70):
        hot = t < 40 and W.c.t < 75
        x = r.random()
        if hot and x < 0.3:
            i = 100 + len(Q)
            Q[i] = dict(ad=r.choice(ads), v=r.choice((5, 5, 5, 60, 130)), lent=r.random() < 0.5)
            ask(i)
            continue
        if hot and x < 0.45 and out:
            f = r.choice(out[-4:])
            f['P']['stop'] = True
            Q[f['P']['debt']]['x'] = f['P']['er'] = r.random() < 0.2
            ask(f['P']['debt'])
            continue
        if hot and x < 0.6:
            k = r.randrange(1, FIN + (4 if deep else 0))
            k = k if deep else max(1, min(k, W.c.t - (top[0] - FIN + 1)))
            W.fork(k, blk(W.c.anc[W.c.t - k], 0.5))
        elif W.c.t < 120:
            W.mine(blk(W.c, 0.4 if hot else 1))
        top[0] = max(top[0], W.c.t)
        mon()
        if hot and 'omit' in FL:
            for f in W.c.fs:
                if r.random() < 0.4:
                    A.omit[f['a']] = W.c.t + r.choice((3, 12, 25))
                    M['omitted'] += 1
        if hot and 'fall' in FL:
            for p in A.P[-4:]:
                k = W.c.t - K_ - r.randrange(FIN)
                if (
                    p['debt']
                    and p['rel']
                    and not p['stop']
                    and not p['lent']
                    and not A.mined(p, W.c)
                    and k >= max(p['rel'][0][0], top[0] - FIN)
                    and r.random() < 0.5
                ):
                    f = A.form(p, r.choice((1, 2)), W.c.anc[k])
                    if type(f) is dict:
                        out.append(f)
                        M['reproofs'] += 1
        for p in list(A.P):
            if (
                p['debt']
                and not p['stop']
                and not p['lent']
                and p['rel']
                and not A.mined(p, W.c)
                and not any(f['P'] is p and post(W.c, [f]) for f in out)
            ):
                f = A.form(p, 1) if W.c.t - K_ >= p['rel'][0][0] else None
                if type(f) is dict:
                    out.append(f)
                elif f:
                    p['stop'] = True
        for i in Q:
            ask(i)
    bal = sum(sorted(vals(A, W.c))[-4:])
    M['FROZEN'] += sum(not ask(i) and Q[i]['v'] + 3 <= bal for i in Q)
    M['paid'] += sum(bool(p['debt']) and onchain(A, p, W.c) for p in A.P)
    return M


if __name__ == '__main__':
    M = sys.argv[1:] or ['calm', 'diff', 'paid']
    with mp.Pool(NP) as pl:
        if 'calm' in M:
            for fl in ('', 'ses'):
                print(
                    'calm [%s] alike' % fl,
                    {
                        s: sum(pl.map(calm, [(sd, s, fl) for sd in range(30)]))
                        for s in ('payee', 'acct', 'value', 'void', 'clock')
                    },
                    'of 30',
                    flush=True,
                )
        # first difference in the mempool view; nowin lifts the window on numbers, big adds two-input payments
        if 'diff' in M:
            for cf, n in (('nowin', 50), ('', 50), ('nowin,big', 24), ('big', 24)):
                for sec in ('payee', 'acct', 'lent', 'void'):
                    print(
                        'diff [%s]' % cf,
                        sec,
                        sorted(collections.Counter(pl.map(job, [(cf, sec, sd) for sd in range(n)])).items()),
                        flush=True,
                    )
        # faults are TWICE (a debt paid twice), STRAND (a hidden payment), FROZEN (a funded request that stalls); fall:
        # re-proofs at lower anchors; omit: rows withheld; deep: forks past finality
        if 'paid' in M:
            for cf, n in (('fall', 160), ('fall,omit', 96), ('fall,deep,nofinal', 48), ('fall,deep', 96)):
                print(
                    'paid [%s]' % cf,
                    n,
                    'scripts',
                    sorted(sum(pl.map(paid, [(cf, sd) for sd in range(n)]), collections.Counter()).items()),
                    flush=True,
                )
