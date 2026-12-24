# malicious peers, the private points of Lemma 7, forks, relays, cancels under another account
from model import *
import itertools

rn = random.Random(4)


def comps(m, k):
    for c in itertools.combinations(range(1, m), k - 1):
        c = (0,) + c + (m,)
        yield [(c[i], c[i + 1] - 1) for i in range(k)]


# one honest party, all peers hostile (junk digests, any split of z with sum 0): released witnesses are valid
ok = tot = 0
for _ in range(1500):
    g = rn.randint(0, 3)
    k = 2 if g == 0 else rn.randint(2, 3 if g == 1 else 4)
    m = rn.randint(k, 6)
    rs = [x for x in comps(m, k) if len(cross(dict(m=m, g=g, run=x))) == k * (k - 1) // 2]
    if not rs:
        continue
    run_ = rn.choice(rs)
    ch = chain(g)
    As = [acct(rn, *sorted((1, rn.randint(1, 2)))) for _ in range(k)]
    net = [rn.randrange(-(10**12), 10**12) for _ in range(k)]
    pl = [mkplan(rn, ch, As[p], b - a + 1, net[p], p == 0, m) for p, (a, b) in enumerate(run_)]
    lay = layout(g, run_, 'blind')
    Ss, rho = sess(rn, As, pl, lay)
    Ds = [draft(S, rho) for S in Ss]
    p = rn.randrange(k)
    for q in range(k):
        if q != p:
            Ds[q] = dict(
                Ds[q],
                dg=[rn.randbytes(32) for _ in Ds[q]['dg']],
                ct={x: enc(rho[x][1], rn.randbytes(8))[0] for x in Ds[q]['ct']},
            )
    ap = press(Ss[p], rho, Ds, rn)
    *_, kk, z, fl = opn(Ss[p], ap, rho, Ds)
    o = [q for q in range(k) if q != p]
    zz = {q: rn.getrandbits(64) for q in o}
    zz[o[0]] = (zz[o[0]] - z - sum(zz.values())) % M
    cs, L, w, s = release(Ss[p], ap, rho, Ds, {q: siv(kk(q, 'z', q), zz[q]) for q in o}, 88, b't', ch, 100)
    lo = run_[p][0]
    tot += 1
    ok += all(
        R(
            dict(
                i=i,
                m=m,
                h=88,
                phi=2 * m * B,
                pub=Ds[0]['pub'],
                sh=shof(Ds),
                nf=cs[i - lo][0],
                cm=cs[i - lo][1],
                L={e: l for e, l in L.items() if i in (e[1], (e[1] + e[0]) % m)},
            ),
            w[i],
            ch['tree'],
            g,
        )
        for i in w
    )
print('valid witnesses under hostile messages', ok, '/', tot)
# every name with a hidden key has a point no other name or term evaluates (symbolic, exhaustive)
keys = ['h1', 'h2', 's1', 's2']
names = [
    (ks, v) for J in (1, 2, 3) for ks in itertools.product(keys, repeat=J) for v in 'ab' if any(x[0] == 'h' for x in ks)
]
for idx in (1, 0):
    pts = lambda n: [(x, i if idx else 0, tuple(n[0][:i] + n[0][i + 1 :]), n[1]) for i, x in enumerate(n[0])]
    cnt = {}
    for n in names:
        for t in pts(n):
            cnt[t] = cnt.get(t, 0) + 1
    print(
        'index in point',
        idx,
        'names',
        len(names),
        'without private point',
        sum(cnt[[t for t in pts(n) if t[0][0] == 'h'][0]] > 1 for n in names),
    )
# a retry rule that judges "pending" at the newest anchor: an old approval is ended by a spend at height c; which forks
# keep block h0 and drop c?
g8 = lambda T: (T - 10) // 8 * 8
bad = [(T - c + 1) for T in range(200, 208) for h0 in (g8(T), g8(T) - 8) for c in range(150, T + 1) if h0 < c <= g8(T)]
print('pending judged at the newest anchor: cases', len(bad), 'fork depths', sorted(set(bad)))
# open mode: a relay that saw hellos, drafts, tau and layout finds the partition in the mined links
hit = 0
for _ in range(200):
    m = rn.randint(2, 5)
    run_ = rn.choice(list(comps(m, 2)))
    ch = chain(0)
    As = [acct(rn), acct(rn)]
    lay = layout(0, run_, 'open', [-3, 3])
    pl = [mkplan(rn, ch, As[p], b - a + 1, [-3, 3][p], p == 0, m) for p, (a, b) in enumerate(run_)]
    Ss, rho = sess(rn, As, pl, lay)
    tx, Ds, ap, _ = run(Ss, rho, rn, ch, 100, b't')
    sid = sidof(lay, rho)
    y = H('y', H('ctx', sid, Ds), [a % M for a in lay['net']], 88, b't')
    e = (1, run_[0][1])
    hit += tx['L'][e] == H('lk', F(rho[0][0], 'salt', y, e), (1 << 62) - 3, CL)
print('relay opens the cross link', hit, '/200')
# tokens differ per account: a cancel under another account shows the same line and leaves the payment alive; one under
# the payer's account stops it
for who in ('another account', 'the same account'):
    n = 0
    for _ in range(50):
        ch = chain(0)
        A, P = acct(rn), acct(rn)
        B_ = acct(rn) if who == 'another account' else A
        ad = addr(P, 1)
        rid = (1000, rn.randbytes(16))
        lay = layout(0, [(0, 0)], 'open', [0])
        pay = run(
            *sess(rn, [A], [mkplan(rn, ch, A, 1, 0, True, 1, pays=[(50, ad, rid)], toks=[(ad, rid)], nin=1)], lay),
            rn,
            ch,
            100,
        )[0]
        sc = []
        can = run(
            *sess(rn, [B_], [mkplan(rn, ch, B_, 1, 0, True, 1, toks=[(ad, rid)], nin=1)], lay),
            rn,
            ch,
            100,
            users=[lambda s: sc.append(s) or 1],
        )[0]
        assert sc[0]['cancel'] == [code(ad, rid)] and mine(can, ch, 101)
        n += mine(pay, ch, 102)
    print('cancel under', who, ': payment still mined', n, '/50')
# a list of drafts with one too many or too few is refused
ch = chain(0)
As = [acct(rn), acct(rn)]
lay = layout(0, [(0, 0), (1, 1)], 'open', [-3, 3])
Ss, rho = sess(rn, As, [mkplan(rn, ch, As[p], 1, [-3, 3][p], p == 0, 2) for p in (0, 1)], lay)
Ds = [draft(S, rho) for S in Ss]
for X, good in (Ds, True), (Ds + Ds[1:], False), (Ds[:1], False):
    assert fails(lambda: opn(Ss[0], press(Ss[0], rho, X, rn), rho, X)) != good
