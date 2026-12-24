# Lemma 6 (copies of the record and of cache files), and the tokens' note format and one-reference rule
from model import *

rn = random.Random(9)
rb = lambda: rn.randbytes(32)
sg = lambda x: (x + (1 << 63)) % M - (1 << 63)


def deal(mode, net):
    ch = chain(1)
    As = [acct(rn), acct(rn, 2, 3), acct(rn)]
    lay = layout(1, [(0, 0), (1, 1), (2, 2)], mode, net)
    pl = [mkplan(rn, ch, As[p], 1, net[p], p == 0, 3) for p in range(3)]
    return (ch, As, pl, lay, *sess(rn, As, pl, lay))


def answer(f):
    try:
        return f()
    except (No, KeyError):
        return 'refused'


# a call on any saved state gives the record's answer, or a refusal that follows from the roster and the parameters
n = same = told = ans = 0
for _ in range(300):
    mode = rn.choice(('open', 'blind'))
    ch, As, pl, lay, S, r1 = deal(mode, [-7, 3, 4])
    p = rn.randrange(3)
    q = (p + 1) % 3
    s2, h2 = hello(As[q], rb(), pl[q], lay, q, rb())
    worlds = [
        (S, r1),
        ([s2 if i == q else x for i, x in enumerate(S)], [h2 if i == q else x for i, x in enumerate(r1)]),
    ]
    Ds = [[draft(x, r) for x in Ss] for Ss, r in worlds]
    ap = [[press(x, r, D, rn) for x in Ss] for (Ss, r), D in zip(worlds, Ds)]
    ms = [
        {i: mask(x, a[i], r, D)[p] for i, x in enumerate(Ss) if i != p} if mode == 'blind' else {}
        for (Ss, r), D, a in zip(worlds, Ds, ap)
    ]
    for _ in range(40):
        w = rn.randrange(2)
        i, j, k, l = (w if rn.random() < 0.8 else 1 - w for _ in range(4))
        rho = worlds[i][1]
        sigs = {x: y for x, y in ap[k][p].items() if rn.random() < 0.9}
        saved = rn.choice((dict(S[p]), cache(S[p], worlds[w][1])))
        HOST['par'] = 'build 1' if rn.random() < 0.9 else 'build 2'
        call = rn.choice(
            (
                lambda X: draft(X, rho),
                lambda X: mask(X, sigs, rho, Ds[j]) if mode == 'blind' else draft(X, rho),
                lambda X: release(X, sigs, rho, Ds[j], ms[l], 88, b't', ch, 100),
            )
        )
        a, b = answer(lambda: call(saved)), answer(lambda: call(S[p]))
        n += 1
        ans += a != 'refused'
        if 'file' in saved and i != w:
            told += a == 'refused'
        else:
            same += a == b and (HOST['par'] == 'build 1' or a == 'refused')
        HOST['par'] = 'build 1'
print(
    'calls on saved states',
    n,
    '; answered',
    ans,
    '; equal to the record',
    same,
    '; file refused another roster',
    told,
    '; other',
    n - same - told,
)
# a file that does not test its session id: the third party swaps in its own key for the honest peer's, and reads the
# net on the old approval
for mu in ((), ('anysid',)):
    w = 0
    for _ in range(100):
        v = rn.randrange(10**9)
        ch, As, pl, lay, S, rho = deal('blind', [-v, v, 0])
        Ds = [draft(x, rho) for x in S]
        apr = press(S[1], rho, Ds, rn)
        file = cache(S[1], rho)

        def attack():
            f0, h0 = hello(As[2], rb(), pl[0], lay, 0, rb())
            r2 = [h0] + rho[1:]
            dk = {0: kg(F(f0['r0'], 'kg'))[1], 2: kg(F(S[2]['r0'], 'kg'))[1]}
            out = {q: enc(rho[1][1], rb()) for q in dk}
            D2 = [dict(Ds[0], ct={1: out[0][0]}), draft(file, r2, mu), dict(Ds[2], ct={1: out[2][0]})]
            seals = mask(file, apr, r2, D2, mu)
            ctx = H('ctx', sidof(lay, r2), D2)
            psi = lambda q, *t: xor(F(out[q][1], ctx, q, 1, *t), F(dec(dk[q], D2[1]['ct'][q]), ctx, 1, q, *t))
            return sg(unsiv(psi(2, 'z', 1), seals[2]) - I(psi(0, 'r')) + I(psi(2, 'r'))) == v

        w += not fails(attack)
    print('file resumed under another roster', mu, 'reads the net', w, '/100')
for mu in ((), ('anypar',)):
    ch, As, pl, lay, S, rho = deal('open', [0, 0, 0])
    a = draft(S[0], rho)
    HOST['par'] = 'build 2'
    print(
        'record resumed by another build',
        mu,
        'gives a second draft for one roster:',
        not fails(lambda: draft(S[0], rho, mu) != a),
    )
    HOST['par'] = 'build 1'


# one code across an upgrade of the note format
def solo(ch, A, pl, mu=()):
    return run(*sess(rn, [A], [pl], layout(0, [(0, 0)], 'open', [0])), rn, ch, 100, mu=mu)[0]


for mu in ((), ('anyfmt',)):
    w = 0
    for _ in range(50):
        ch = chain(0)
        A = acct(rn)
        ad = addr(acct(rn), 1)
        rid = (1000, rb(), 1)
        pay = lambda: mine(solo(ch, A, mkplan(rn, ch, A, 1, 0, True, 1, [(50, ad, rid)], [(ad, rid)], 1), mu), ch, 101)
        assert pay()
        HOST['fmt'] = 2
        w += not fails(pay)
        HOST['fmt'] = 1
    print('request paid again after a change of format', mu, w, '/50')
# a cancel with two references: the banner is the payer's, and the token is the other account's
for mu in ((), ('tworefs',)):
    w = 0
    for _ in range(50):
        ch = chain(0)
        A, A2 = acct(rn), acct(rn)
        ad = addr(acct(rn), 1)
        rid = (1000, rb())
        pay = solo(ch, A, mkplan(rn, ch, A, 1, 0, True, 1, [(50, ad, rid)], [(ad, rid)], 1))

        def cancel():
            N = rb()[:24]
            ins = [(A, coin(rn, ch, A, 500), 500), (A2, token(A2, ad, rid), 0)]
            f = [nf(X['nk'], X['pol'], x) for X, x, _ in ins]
            o = [outp(X, ('own', v), f[j], N, j) for j, (X, _, v) in enumerate(ins)]
            c = (f, [x[1] for x in o], N, rb())
            sc = (0, 1, 176, 10)
            ops = {
                j: dict(n=x, tok=(ad, rid) if j else None, out=('own', v, 0, None), ref=j)
                for j, (_, x, v) in enumerate(ins)
            }
            scr, *sigs = device(A, 0, [dig(c)], 0, {0: c}, sc, ops, (), rb(), mu, A2)
            act = [
                dict(t=1, lv=X['lv'], nk=X['nk'], n=x, o=o[j][0], sc=sc, sw=1, row=(0, X['ak'][0], sigs[j]))
                for j, (X, x, _) in enumerate(ins)
            ]
            return scr['cancel'] == [code(ad, rid)] and mine(
                dict(c=[c], L={}, w={0: dict(act=act, op={})}, h=88, s=0, pub=0), ch, 101
            )

        w += not fails(cancel) and mine(pay, ch, 102)
    print('canceled on the screen, and the payment is still mined', mu, w, '/50')
