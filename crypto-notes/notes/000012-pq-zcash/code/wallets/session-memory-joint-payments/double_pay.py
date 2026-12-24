# What goes wrong without the retry rule, without the single listing of seen lines, and with a token left out of the
# plan.
# Also the nullifiers that repeated drafts show, and the span of a token's deadlines.
from model import *

rn = random.Random(5)


# note selection: fewest notes under root(h0), skipping pending ones
def pick(notes, ch, A, h0, needv, pend=()):
    c = sorted([n for n in notes if ch['tree'][lam(A['ow'], n)] <= h0 and n not in pend], key=lambda n: -n['v'])
    o = []
    s = 0
    for n in c:
        o.append(n)
        s += n['v']
        if s >= needv:
            return o


def planP(ins, ad, net):
    return dict(
        ins=list(ins),
        outs=[('own', sum(x['v'] for x in ins) - 500 - net, 0, None), ('pay', 500, ad, None)],
        cap=0,
        pub=0,
        quo=[0],
    )


a = b = 0
for _ in range(100):
    ch = chain(0)
    Q = acct(rn)
    P = acct(rn)
    ad = addr(Q, b'd')
    ns = [coin(rn, ch, P, 300, 10), coin(rn, ch, P, 300, 11), coin(rn, ch, P, 900, 85)]
    S = []
    for h0 in (80, 88):  # both Hellos pass the anchor test at tip 100, before any approval
        lay = layout(0, [(0, 0), (1, 1)], 'open', [-10, 10], D=200, h0=h0)
        pl = planP(pick(ns, ch, P, h0, 510), ad, 10)
        S.append((lay, pl, sess(rn, [Q, P], [mkplan(rn, ch, Q, 1, -10, True, 2), pl], lay, tip=100)))
    tx = [run(*s[2], rn, ch, 100)[0] for s in reversed(S)]
    a += all(mine(t, ch, 101) for t in tx)
    # new layout read as new request: pending notes skipped
    ch = chain(0)
    ns = [coin(rn, ch, P, 900, 10), coin(rn, ch, P, 900, 11)]
    pend = []
    tx = []
    for D in (200, 208):
        lay = layout(0, [(0, 0), (1, 1)], 'open', [-10, 10], D=D, h0=88)
        pl = planP(pick(ns, ch, P, 88, 510, pend), ad, 10)
        pend += pl['ins']
        tx.append(run(*sess(rn, [Q, P], [mkplan(rn, ch, Q, 1, -10, True, 2), pl], lay, tip=100), rn, ch, 100)[0])
    b += all(mine(t, ch, 101) for t in tx)
print('without the retry rule: stale session both mined', a, '; new layout both mined', b)
c = c2 = d = 0
for _ in range(100):
    ch = chain(0)
    Q = acct(rn)
    P = acct(rn)
    ad = addr(acct(rn), b'd')
    lay = layout(0, [(0, 1), (2, 2)], 'open', [-600, 600], D=200, h0=88)
    pq = mkplan(rn, ch, Q, 2, -600, True, 3, pays=[(500, ad, None)], nin=3)
    Ss, rho = sess(rn, [Q, P], [pq, mkplan(rn, ch, P, 1, 600, False, 3)], lay, tip=100)
    D_, cs, ops, *_x = build(Ss[0], rho)
    sn = (1, cs[0], ops[1]['out'], ops[1]['mu'])
    Ds = [draft(s, rho) for s in Ss]
    c += not fails(
        lambda: press(Ss[1], rho, Ds, rn, lambda s: sum(v for _, v in s['seen']) == 1000, [sn, sn], ('seentwice',))
    )
    c2 += not fails(lambda: press(Ss[1], rho, Ds, rn, None, [sn, sn]))
    from collections import Counter

    ct = Counter(f for k in range(12) for f in build(Ss[0], [rho[0], (rn.randbytes(32), 0)])[1][0][0])
    d += {f for f in ct if ct[f] > 1} == {nf(Q['nk'], Q['pol'], x) for x in pq['ins']}
print(
    'one output shown twice: without the rule',
    c,
    ', with it',
    c2,
    '; all real nf from seen cell, 12 rosters, no press',
    d,
)
e = 0
for _ in range(100):
    ch = chain(0)
    A = acct(rn)
    ad = addr(acct(rn), b'd')
    lay = layout(0, [(0, 1)], 'open', [0])
    pl = mkplan(rn, ch, A, 2, 0, True, 2, nin=2)
    S, hl = hello(A, b'h' * 32, pl, lay, 0, b'z' * 32)
    p2 = dict(pl, ins=pl['ins'] + [(ad, (200, b'i'))])
    S2 = dict(S, plan=p2)
    x, y = build(S, [hl])[1], build(S2, [hl])[1]
    e += x != y and x[0][2] == y[0][2] and any(u == v for u, v in zip(x, y))
print('token outside the plan: same hello, other sh, a cell repeats', e)
xp = 4000
ok = []
for h in range(1500, 4000, 8):
    ch = chain(0)
    A = acct(rn)
    ad = addr(acct(rn), b'd')
    rid = (xp, b'i')

    def go(D):
        Ss, rho = sess(
            rn,
            [A],
            [mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, ad, rid)], toks=[(ad, rid)], nin=1)],
            layout(0, [(0, 0)], 'open', [0], D=D, h0=0),
        )
        return valid(run(Ss, rho, rn, ch, h + 10)[0], ch, h + 11)

    hh = h // 8 * 8
    if not fails(lambda: go(min(xp, hh + 1216))):
        ok.append(hh)
print('deadline span', ok[0], ok[-1], ok[-1] - ok[0])
# A seen line at an index that is even or negative names the same output again, or the signer's own.
ch = chain(0)
Q, P, ad = acct(rn), acct(rn), addr(acct(rn), b'd')
lay = layout(0, [(0, 1), (2, 2)], 'open', [-600, 600], D=200, h0=88)
pq = mkplan(rn, ch, Q, 2, -600, True, 3, pays=[(500, ad, None)], nin=3)
Ss, rho = sess(rn, [Q, P], [pq, mkplan(rn, ch, P, 1, 600, False, 3, pays=[(70, ad, None)])], lay, tip=100)
Ds = [draft(s, rho) for s in Ss]
line = lambda S, a: (a, build(S, rho)[1][0], build(S, rho)[2][1]['out'], build(S, rho)[2][1]['mu'])
for nm, sn in (
    ('one output at 1 and 0', [line(Ss[0], 1), line(Ss[0], 0)]),
    ('one output at 1 and -5', [line(Ss[0], 1), line(Ss[0], -5)]),
    ('own payment at -1', [line(Ss[1], -1)]),
):
    r = [not fails(lambda: press(Ss[1], rho, Ds, rn, None, sn, mu)) for mu in (('seenplace',), ())]
    print('seen lines,', nm, ': signed without the test of the index', r[0], ', with it', r[1])
