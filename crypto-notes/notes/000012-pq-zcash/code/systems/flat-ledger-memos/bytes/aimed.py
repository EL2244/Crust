# aimed.py: aimed traces against single rules of the light wallet; '-' keeps all rules, a word cuts one or sets the
# scene
from wallet import *


def until(W, ask, foe, n=30):
    for k in range(n):
        q = ask()
        if type(q) is dict or q == 'shown':
            return q, k
        W.mine([foe(k)])
    return None, n


# hi form, then a lower re-proof; named; the miner holds hi to its last block; the row is omitted
def fall(sd, x):
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    W.mine(n=sd % 3 + 1)
    P = A.pay(b, 5, debt=9)['P']
    W.mine(n=2)
    hi = A.form(P, 1, W.c.anc[W.c.t - 1])
    A.form(P, 1, W.c.anc[W.c.t - 3])
    A.omit[hi['a']] = 999
    q, k = until(
        W, lambda: A.pay(b, 5, debt=9, ins=free(A, W, P)[:1]), lambda k: hi if W.c.t == hi['l'] + F.LIFE - 1 else None
    )
    if not q:
        return 'barred'
    W.mine([q, hi if post(W.c, [q, hi]) else None])
    return 'TWICE' if onchain(A, P, W.c) else 'once'


def fall_wait(sd, x):  # the same, never mined: the wait from the press
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    W.mine(n=sd % 3 + 1)
    t0 = W.c.t
    P = A.pay(b, 5, debt=9, lent=sd % 2)['P']
    W.mine(n=2)
    A.form(P, 1, W.c.anc[W.c.t - 1])
    q, k = until(W, lambda: A.pay(b, 5, debt=9, ins=free(A, W, P)[:1]), lambda k: None)
    return 'FROZEN' if not q else 'in bound' if W.c.t - t0 <= 6 + F.LIFE + LQ + 1 + K_ else 'LATE'


# far plan, forms at scattered and falling l, stopped; one form mined anywhere in its life (omitted) or never
def far(sd, x):
    on(x)
    r = random.Random(sd)
    W, A, B, C, Z, b, c = base(sd, 6)
    A.far = 1
    fs = [A.pay(b, 5, debt=9)]
    A.far = 0
    P = fs[0]['P']
    P['far'] = 1
    A.omit[P['f']['a']] = 999
    k = r.randrange(4)
    at = r.choice((0, F.LIFE - 1, F.LIFE - 1))
    foe = lambda _: (
        fs[k] if k < len(fs) and W.c.t == max(fs[k]['l'] + at, fs[k]['l'] + 3) and post(W.c, [fs[k]]) else None
    )
    for g_ in (12, 2):
        for _ in range(g_):
            W.mine([foe(0)])
        f = A.form(P, 1, W.c.anc[W.c.t - (1 if g_ > 2 else 4)])
        fs += [f] * (type(f) is dict)
    q, n = until(W, lambda: A.pay(b, 5, debt=9, ins=free(A, W, P)[:1]), foe)
    if not q:
        return 'barred' if onchain(A, P, W.c) else 'FROZEN'
    W.mine([q] + [f for f in fs if post(W.c, [q, f])][:1])
    return 'TWICE' if onchain(A, P, W.c) else 'once' if n <= F.LIFE + SPN + LQ + 1 + K_ else 'LATE'


def clean(A, o, c, H, listed):
    x = spent(A, o, c) and spender(A, o, c)[0]['a']
    return (
        x in listed
        or bool(x)
        and any(p['f']['a'] == x for p in A.P)
        or c.live(o)
        and files(c, born(c, o) - 1, H, lambda f, t: name(o, t // F.E) in [y for Y in f['Y'] for y in Y])
    )


# after a wipe an undoubted class-4 plan spends three members; a doubted request needs all clean
def wipe_spend(sd, x):
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    wipe(A, W, False)
    t = W.c.t + FIN
    H = t // SPN * SPN + 6 + F.LIFE
    S = free(A, W)
    f = A.pay(Z.issue(), 250)
    W.mine([f], n=H + LQ + 3 - W.c.t)
    return 'n%d ' % f['n'] + ('ok' if all(clean(A, o, W.c.anc[W.c.t - K_], H, ()) for o in S) else 'FROZEN')


def coin(sd, x):  # a coin under no root: born, spent by p, forked out at the wipe, reborn past t
    on(x)
    r = random.Random(sd)
    W, A, B, C, Z, b, c = base(sd, 6)
    hc = W.c.t
    W.mine(n=1 + r.randrange(FIN + 1))
    while 'youngcoin' not in FL and W.c.t - hc < FIN + 1:
        W.mine()
    p = A.pay(B.issue(), 5, dep=20)
    wipe(A, W, False)
    gone = W.c.t - hc <= FIN
    t = W.c.t + FIN
    H = t // SPN * SPN + 6 + F.LIFE
    W.mine(n=FIN + K_)
    S = free(A, W)
    sw = sd % 2
    if not gone:  # the coin is a member: swept (shared id), shown, or absent to H
        # the request spends the same coin
        if sw:
            W.id = p['id'] - 1
            q = A.pay(p['P']['st'], 5, dep=20)
            W.mine([q, p if post(W.c, [q, p]) else None])
            return 'TWICE' if onchain(A, p['P'], W.c) or post(W.c, [p]) else 'once'
        W.mine([p] if r.random() < 0.5 else [], n=H + LQ + 2 - W.c.t)
        return 'shown' if onchain(A, p['P'], W.c) else 'TWICE' if post(W.c, [p]) else 'once'
    W.mine([p])
    W.mine(n=1 if sw else H + LQ + 2 - W.c.t)
    q = A.pay(p['P']['st'], 5, ins=S[:4] if sw else S[:1])
    W.mine([q])
    return 'TWICE' if onchain(A, p['P'], W.c) and onchain(A, q['P'], W.c) else 'once'


# a clone holds p's witness; its other payment is the unknown name; p's gift is forked out, then returns
def clone(sd, x):
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    W.mine(n=1 + sd // 2 % 3)
    g_ = Z.pay(A.issue(), 50, dep=60, q=1)
    W.mine([g_], n=2)
    P = A.pay(b, 5, debt=9, ins=[o for o in W.c.sync(A.A).values() if o['v'] == 50])['P']
    D = Wl(W, 0, sd)
    D.P = [dict(p, rel=list(p['rel']), rc=list(p['rc'])) for p in A.P]
    y = D.pay(c, 5)
    W.fork(2)
    W.mine([D.form(y['P'], 1)])
    A.trig = len(A.P)
    w = sd % 2

    def foe(k):
        if k == w:
            return Z.form(g_['P'], 1) if W.c.t - K_ <= g_['P']['lm'] else None
        f = D.form(D.P[-2], 1) if k > w + 1 and not onchain(A, P, W.c) else None
        return f if type(f) is dict and post(W.c, [f]) else None

    q, k = until(W, lambda: 'shown' if A.mined(P, W.c) else A.pay(b, 5, debt=9, ins=free(A, W, P)[:1]), foe)
    if type(q) is not dict:
        return q or 'FROZEN'
    W.mine([q, foe(k)])
    for j in range(k + 1, k + 12):
        W.mine([foe(j)])
    return 'TWICE' if onchain(A, P, W.c) else 'once'


def token(sd, x):  # a backup without files: token absent = wipe, else taken as intact
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    p = A.pay(b, 5)
    A.pay(c, 5)
    wipe(A, W, True)
    if 'notoken' not in FL:
        t = W.c.t + FIN
        W.mine(n=t // SPN * SPN + 6 + F.LIFE + LQ + 2 - W.c.t)
    q = A.pay(b, 5, ins=free(A, W, p['P'])[-1:], zi=(p['P']['ch'][1], p['P']['i'] + 1))
    W.mine([q, p if post(W.c, [q, p]) else None])
    return 'TWICE' if onchain(A, p['P'], W.c) else 'once'


# lost p (other debt) lands late; rt_t moved by a fork; old branch returns if 'deep'
def moved_root(sd, x):
    on(x)
    r = random.Random(sd)
    W, A, B, C, Z, b, c = base(sd, 3)
    W.mine([Z.pay(A.issue(), 50, dep=60, q=1)], n=2)
    p = A.pay(b, 5, ins=[o for o in W.c.sync(A.A).values() if o['v'] == 50])
    y = A.pay(c, 5, lent=True)
    old = W.c
    W.fork(2)
    wipe(A, W, False)
    t0 = W.c.t
    t = t0 + FIN
    H = t // SPN * SPN + 6 + F.LIFE
    S = rt = None
    ls_ = set()
    wy = r.randrange(2, 11)
    wf = r.randrange(FIN + 1, FIN + 3)
    sw = 'deep' in FL
    for k in range(45):
        a = W.c.anc[W.c.t - K_]
        if a.t >= t and (S is None or a.anc[t].rt != rt and 'keeproot' not in FL):
            if S is None or 'anyrt' not in FL:
                S = [o for o in a.anc[t].sync(A.A).values() if o['v'] >= V0]
            rt = a.anc[t].rt
        for f in W.c.fs:
            if f['a'] == y['a'] and f['a'] not in ls_:
                if 'restart' in FL:
                    t = W.c.t + FIN
                    H = t // SPN * SPN + 6 + F.LIFE
                    S = None
        ls_ |= {
            f['a']
            for bb in W.c.anc
            for f in bb.fs
            if W.LOG[txid(f)][0] is A.A and (f['a'] != p['a'] or S and any(o['c'] == p['P']['ins'][0]['c'] for o in S))
        }
        if p['a'] in ls_:
            return 'shown'
        if S is not None and a.t >= t and a.anc[t].rt == rt and k > wf:
            u = [o for o in S if not clean(A, o, a, H, ls_)]
            if not u or sw and len(u) < 5:
                q = A.pay(b, 5, ins=u or free(A, W, p['P'])[:1])
                if type(q) is dict and post(W.c, [q]):
                    W.mine([q, p if post(W.c, [q, p]) else None])
                    return (
                        'TWICE'
                        if onchain(A, p['P'], W.c)
                        else 'once, late' if W.c.t - t0 > 2 * FIN + 6 + F.LIFE + LQ + 2 + K_ else 'once'
                    )
        if k == wf:
            if sw:
                L = W.c.t
                W.c = old
                W.mine(n=L - old.t + 1)
            else:
                W.fork(FIN - 1)
        else:
            W.mine([borrow(W, y['P'], W.c) if k >= wy and not sw and not onchain(A, y['P'], W.c) else None])
    return 'FROZEN'


def all_inputs(sd, x):
    v = []
    for w in (0, 1):
        on(x)
        W, A, B, C, Z, b, c = base(sd, 6)
        A.pay(b, 150, debt=9)
        A.pay(b, [150, 5][w], debt=9)
        v.append(W.view())
    return 'DIFF' if v[0] != v[1] else 'same'


def label_accounts(sd, x):
    on(x)
    W, A, B, C, Z, b, c = base(sd, 6)
    d = C.issue()
    f = A.pay(d, 5)
    W.mine([f], n=2)
    if 'ownlabels' not in FL:
        B.shown = {p['ch'] for p in A.P}
    return 'HIDDEN' if lab(f) == lab(B.pay(d, 5)) else 'seen'


def fifth_label(sd, x):
    on(x)
    W, A, B, C, Z, b, c = base(sd, 8)
    d = B.issue()
    for k in range(5):
        f = A.pay(d, 5)
        W.mine(n=17)
    return f if type(f) is str else 'fat'


INF = 10**9


# a doubted request after a wipe; t = median of three lengths + finality, one server faulty
def doubted(sd, x):
    on(x)
    r = random.Random(sd)
    W, A, B, C, Z, b, c = base(sd, 6)
    W.mine(n=1 + sd % SPN + FIN + SPN)
    lent = sd % 2
    p = A.pay(b, 5, lent=lent)
    P = p['P']
    old = W.c
    L = old.t
    k = r.randrange(FIN)
    # two true lengths, one on a fork k < fin shorter
    bad = {'mute': None, 'low': L - SPN - FIN, 'high': L + 9, 'true': L}[x.split(',')[0]]
    ls = [L, L - k, bad]
    t = (
        min(x for x in ls if x)
        if 'least' in FL
        else max(x for x in ls if x) if 'most' in FL else sorted(INF if x is None else x for x in ls)[1]
    ) + FIN * ('nofin' not in FL)
    if k:
        W.c = W.c.anc[L - k]
    wipe(A, W, True)
    H = t // SPN * SPN + 6 + F.LIFE - SPN * ('short' in FL)
    S = [
        o
        for o in W.c.sync(A.A).values()
        if W.c.live(o) and o['v'] >= V0 and not ('miss' in FL and any(o['c'] == y['c'] for y in P['ins']))
    ]
    W.c = old
    when = r.choice((r.randrange(1, 16), 99, 99))
    n = 0
    for _ in range(60):
        a = W.c.anc[W.c.t - K_]
        if [o for o in S if not a.live(o)] and 'unlisted' not in FL:
            return 'shown'
        if a.t >= (t if 'sweep' in FL else H):
            break
        W.mine([(borrow(W, P, W.c) if P['lent'] else p if post(W.c, [p]) else None) if n == when else None])
        n += 1
    q = A.pay(
        b,
        5,
        ins=[o for o in S if W.c.live(o) and all(o['c'] != y['c'] for y in P['ins'])][:1],
        zi=(P['ch'][1], P['i'] + 1),
    )
    f = None if onchain(A, P, W.c) else borrow(W, P, W.c) if P['lent'] else p if post(W.c, [p]) else None
    W.mine([q, f])
    return 'TWICE' if onchain(A, P, W.c) else 'once, late' if n > 6 + F.LIFE + FIN + K_ else 'once'


# a doubted sweep is canceled and asked again: it was sent, and the lost plan lands after the list is answered; or it
# was never sent, and dropped
def retry(sd, x):
    on(x)
    r = random.Random(sd)
    W, A, B, C, Z, b, c = base(sd, 3)
    sent = sd // 2 % 2
    p = A.pay(b, 5, lent=sd % 2)
    P = p['P']
    wipe(A, W, True)
    H = (W.c.t + FIN) // SPN * SPN + 6 + F.LIFE
    W.mine(n=FIN + K_)
    zi = (P['ch'][1], P['i'] + 1)
    S = free(A, W)
    first = A.plan(b, 5, 9, False, 0, 0, S, W.c.anc[W.c.t - K_], False, zi)
    if sent:
        A.form(first, 1)
    first['stop'] = True
    first['er'] = 1
    when = r.choice((r.randrange(12), 99))
    foe = lambda: None if onchain(A, P, W.c) else borrow(W, P, W.c) if P['lent'] else p if post(W.c, [p]) else None
    if sent:
        W.mine([foe()], n=K_ + 1)
    # the mark is passed on, so all members must be clean
    if 'nomark' not in FL and (sent or 'nokeep' not in FL):
        for k in range(40):
            a = W.c.anc[W.c.t - K_]
            if onchain(A, P, a):
                return 'shown'
            if all(clean(A, o, a, H, ()) for o in S):
                break
            W.mine([foe() if k == when else None])
    q = A.pay(b, 5, debt=9, ins=None if sent else free(A, W, P)[:1], zi=zi)
    if type(q) is not dict:
        return q
    f = foe()
    W.mine([q, f if f and post(W.c, [q, f]) else None])
    return 'TWICE' if onchain(A, P, W.c) else 'once'


def one(z):
    try:
        return globals()[z[0]](*z[1:])
    except Exception as e:
        return 'ERR ' + repr(e)[:70]


if __name__ == '__main__':
    with mp.Pool(NP) as pl:
        for n, k, xs in (
            ('fall', 40, '- lastl'),
            ('fall_wait', 40, '-'),
            ('far', 40, '- farlast'),
            ('wipe_spend', 40, '- nopair0'),
            ('coin', 40, '- youngcoin'),
            ('clone', 40, '- notrig'),
            ('token', 40, '- notoken'),
            ('moved_root', 40, '- deep restart keeproot anyrt,deep'),
            ('all_inputs', 40, '- onein'),
            ('label_accounts', 40, '- ownlabels'),
            ('fifth_label', 40, '-'),
            (
                'doubted',
                90,
                'true mute low high low,least high,most true,unlisted low,nofin low,short true,miss true,miss,sweep',
            ),
            ('retry', 40, '- nomark nokeep'),
        ):
            for x in xs.split():
                print(
                    n, x, sorted(collections.Counter(pl.map(one, [(n, sd, x) for sd in range(k)])).items()), flush=True
                )
