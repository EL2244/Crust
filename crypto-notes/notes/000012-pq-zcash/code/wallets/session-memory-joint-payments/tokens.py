# repeated releases, cancels, anchors and request codes
from model import *

rn = random.Random(11)


# proof bytes: hash of a seed that omits the signature digest, any own bytes of the prover and the witness. Q finishes
# twice on P's one release.
def prf(S, rho, rel, tau, h, ownb):
    r = build(S, rho)[3]
    return {i: H('pf', F(r, 'coin', tau, h, i), ownb, repr(rel[2][i])) for i in rel[2]}


c = [0, 0, 0]
for _ in range(100):
    ch = chain(0)
    As = [acct(rn), acct(rn)]
    a = rn.randint(1, 2)
    m = a + rn.randint(1, 2)
    lay = layout(0, [(0, a - 1), (a, m - 1)], 'open', [-3, 3])
    pl = [mkplan(rn, ch, As[0], a, -3, True, m), mkplan(rn, ch, As[1], m - a, 3, False, m)]
    Ss, rho = sess(rn, As, pl, lay)
    Ds = [draft(S, rho) for S in Ss]
    ap = [press(S, rho, Ds, rn) for S in Ss]
    tau = rn.randbytes(16)
    R_ = lambda p, apr: release(Ss[p], apr, rho, Ds, {}, 88, tau, ch, 100)
    rP = R_(0, ap[0])
    pP = prf(Ss[0], rho, rP, tau, 88, rn.randbytes(32))

    def fin(apr, ob):
        rQ = R_(1, apr)
        tx = finish([rP, rQ], Ds, 88)
        assert valid(tx, ch, 101)
        return (tx['c'], tx['L'], tx['s']), {**pP, **prf(Ss[1], rho, rQ, tau, 88, ob)}

    def show(x, y):
        return x[0] == y[0] and sorted(i for i in x[1] if x[1][i] != y[1][i]) == list(range(a, m))

    c[0] += show(fin(ap[1], rn.randbytes(32)), fin(ap[1], rn.randbytes(32)))
    c[1] += show(fin(ap[1], b''), fin(ap[1], b''))
    x, y = fin(ap[1], b''), fin(press(Ss[1], rho, Ds, rn), b'')
    c[2] += x[0] == y[0] and x[1] != y[1] and all(x[1][i] == y[1][i] for i in range(a))
print(
    'same version, changed proofs = Q run: own bytes', c[0], ' no own bytes', c[1], ' no own bytes + second press', c[2]
)


# is a cancel ever refused while a pay approval can run?
def solo(ch, A, pl, D, tip, mu=()):
    Ss, rho = sess(rn, [A], [pl], layout(0, [(0, 0)], 'open', [0], D=D, h0=0))
    return run(Ss, rho, rn, ch, tip, mu=mu)[0]


xp = 4000
hs = []
for tip in range(1600, 4000, 8):
    ch = chain(0)
    A = acct(rn)
    Bb = acct(rn)
    ad = addr(Bb, b'd')
    rid = (xp, b'i')
    h = (tip - 10) // 8 * 8
    live = False
    for hp in range(h, h - 56, -8):
        try:
            tx = solo(
                ch,
                A,
                mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, ad, rid)], toks=[(ad, rid)], nin=1),
                min(xp, hp + 1216),
                hp + 10,
            )
            live |= valid(tx, ch, tip + 1)
        except No:
            pass
        if live:
            break
    can = any(
        not fails(
            lambda: valid(solo(ch, A, mkplan(rn, ch, A, 1, 0, True, 1, toks=[(ad, rid)], nin=1), D, tip), ch, tip + 1)
        )
        for D in (h + 112, h + 64, min(xp, h + 112))
    )
    if live and not can:
        hs.append(tip)
print('tips with live pay, no honest cancel:', len(hs) * 8, 'blocks')
# is a stale h0 accepted by Hello/Release?
ok = hon = 0
for _ in range(50):
    ch = chain(0)
    As = [acct(rn), acct(rn)]
    lay = layout(0, [(0, 0), (1, 1)], 'open', [0, 0], D=10096, h0=8)
    pl = [mkplan(rn, ch, As[0], 1, 0, True, 2), mkplan(rn, ch, As[1], 1, 0, False, 2)]
    ok += not fails(lambda: valid(run(*sess(rn, As, pl, lay, tip=10000), rn, ch, 10000)[0], ch, 10001))
    lay['h0'] = rn.choice((9976, 9984))
    hon += valid(run(*sess(rn, As, pl, lay, tip=10000), rn, ch, 10000)[0], ch, 10001)
print('h0=8 at tip 10000 accepted', ok, '/50; newest-two h0 runs', hon)
# cancel token beside a pay to another payee: Out ownership test (held nf or dummy(N,1)), rid nowhere on chain
n = s = bad = s2 = 0
for _ in range(200):
    ch = chain(0)
    A = acct(rn)
    ad = addr(acct(rn), b'd')
    a2 = addr(acct(rn), b'e')
    rid = (200, b'i')
    pl = mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, a2, None)], toks=[(ad, rid)], nin=1)
    tx = solo(ch, A, pl, 176, 100)
    assert mine(tx, ch, 101)
    f = tx['c'][0]
    n += 1
    s += f[0][1] not in (nf(A['nk'], A['pol'], pl['ins'][0]), nf(A['nk'], A['pol'], dummy(A, f[2], 1)))
    bad += fails(
        lambda: solo(
            ch,
            A,
            mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, a2, None)], toks=[(ad, (200, b'j'))], nin=1),
            176,
            100,
            mu=('badord',),
        )
    )
    A = acct(rn)
    pl = mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, ad, rid)], toks=[(ad, rid)], nin=1)
    tx = solo(ch, A, pl, 176, 100)
    assert mine(tx, ch, 101)
    f = tx['c'][0]
    s2 += f[0][1] not in (
        nf(A['nk'], A['pol'], pl['ins'][0]),
        nf(A['nk'], A['pol'], dummy(A, f[2], 1)),
        nf(A['nk'], A['pol'], token(A, ad, rid)),
    )
print('free order refused by device', bad, '; guarded pay unattributable under Out', s2)
print('record not attributable', s, '/', n)
# same code, two accounts
d = 0
for _ in range(50):
    ch = chain(0)
    ad = addr(acct(rn), b'd')
    rid = (200, b'i')
    d += all(
        mine(
            solo(ch, A, mkplan(rn, ch, A, 1, 0, True, 1, pays=[(500, ad, rid)], toks=[(ad, rid)], nin=1), 176, 100),
            ch,
            101,
        )
        for A in (acct(rn), acct(rn))
    )
print('one code, two banners, both mined', d, '/50')
