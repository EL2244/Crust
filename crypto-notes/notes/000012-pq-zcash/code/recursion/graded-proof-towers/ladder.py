# The nested quantum bound of Section 8, in log2 units.
# Levels: G top or seal, B batch, K wallet proof, H history proof. ev: S supply integrity, A theft. ci = 0: callers of
# the hash; 1: of the cipher.
# A step costs g0 / 2^sc (the BLAKEs at most g0 / 2^ar2); em: a background call costs em steps, or the counted circuits
# EC if em = 0.
# The bound rounds up in three places: k is 1, 3, 2, 2 at the four levels, delta_0 + delta_u is taken as 2 delta_0, and
# 1 + 2^-18 stands for 1 + 2^-20.
from tables import tab, tab2, SH, g0, NU, E, p, fm
from math import sqrt, log2 as lg, ceil

NAMES = dict(
    top500='close: a top of 500 payments',
    top6000='close: a top of 6,000 payments',
    batch='close: batches, per payment',
    seal='close: a seal, per payment',
    redo='close: redone rounds of wallet proofs, per payment',
    tickets="make a top's tickets",
    wallet='make a wallet proof',
    history='make a history proof',
    test_top='test a relayed top or seal',
    test_header='test all the proofs under a header',
    test_batch='test a batch',
    test_payment="test a payment's two wallet proofs",
    dec_batch='decode a batch',
    dec_tops="decode a block's tops",
    dec_seals="decode a block's seals",
    dec_one='decode one top or seal',
    dec_wallet='decode a wallet proof',
    dec_history='decode a history proof',
)
# the counts of ../graded-proof-towers-proofs/load_counts.py, plus 0.3 and rounded up
CHARGE = dict(
    top500=(24.3, 43.8),
    top6000=(25.9, 45.6),
    batch=(16.4, 38.2),
    seal=(16.7, 37.8),
    redo=(22.7, None),
    tickets=(23.7, None),
    wallet=(20.4, 39.6),
    history=(28.1, 45.3),
    test_top=(15.2, 36.4),
    test_header=(18.5, 41.1),
    test_batch=(14.2, 34.4),
    test_payment=(10.8, 33.0),
    dec_batch=(None, 44.7),
    dec_tops=(None, 47.4),
    dec_seals=(None, 50.0),
    dec_one=(None, 47.6),
    dec_wallet=(None, 40.2),
    dec_history=(None, 44.0),
)
EC = dict(G=522240, B=153600, K=634560, H=153600)
KK = dict(G=1, B=3, K=2, H=2)
PR = (0.152, 1, 2)
# blocks in 50 years; blocks that may be picked (R4); payments in a full block
NB = 24.3
PICK = NB + lg(9 / 8)
FULL = lg(13443)
# L: padded length of a relayed proof; Pg, Pt: prices of the pair and of the relay tree (Pt = None: no tickets), with ng
# and nk calls behind them;
# Pc: price of tickets on wallet proofs; W: headers; jt: gates that a junk proof costs per gate sent; ln: nonce searches
# per relayed wallet proof;
# rp: proofs of each payment; ar: gates to test a payment, less 0.3; cap: honest gates; bat: batches in a block; more:
# bits added to every load of gates; col: constant of the collision bound.
D0 = dict(
    top=1,
    ev='S',
    e=(132, 136, 136, 160),
    closes=32,
    size=500,
    L=19.6,
    Pg=37 / 3 - 1,
    ng=9,
    Pt=20.44,
    Pc=None,
    W=31,
    jt=None,
    ln=0,
    rp=32,
    ar=CHARGE['test_payment'][1] - 0.3,
    more=0,
    ar2=0.415,
    capH=24,
    col=3.6,
    cap=94.4,
    bat=96,
    t2=1,
)


def amp(T, ci, sc, em, dl, o, info=None):
    C = {k: (E(a) if a else 0, E(b + o['more']) if b else 0) for k, (a, b) in CHARGE.items()}
    g = {k: E(v - (max(sc, o['ar2']) if k != 'K' else sc)) for k, v in g0.items()}
    t = E(T) * g['K']
    au = o['ev'] == 'A'
    # attempts, and payments in them
    closes = E(NB) * o['closes']
    slots = closes * o['size']
    # wallet proofs made; payments on the picked chain
    made = o['rp'] * E(NB) * 2 * o['size']
    picked = E(PICK + FULL)
    q0 = t / g['G'] + 355 * E(20.5)
    star = lambda P, n: E(P) / 1.062 - n
    tick = o['Pt'] is not None
    nk, Ck = C['test_top']
    if o['top']:
        c, t1 = C['top%d' % o['size']]
        c, t1 = 4 * c * closes, t1 * closes
        X = E(PICK) * C['dec_tops'][1] * o['bat'] / 96
    else:
        c, t1 = 4 * C['seal'][0] * slots, C['seal'][1] * slots
        X = E(PICK) * C['dec_seals'][1]
    # a seal covers at most 1,024 payments
    if tick:
        c += (closes * (8 if o['size'] > 500 and not o['top'] else 1) + 64 * E(NB)) * C['tickets'][0]
    if o['Pc'] is not None:
        c += made * E(15.9)  # a pair of type (27) on each wallet proof
    if o['jt']:
        c += t * E(o['jt'] - 20.9)
        t1 += t * E(o['jt'])
    if o['W'] is not None:
        c += E(o['W']) * C['test_header'][0]
        t1 += E(o['W']) * C['test_header'][1]
    V = [['G', o['e'][0], c, t1, C['dec_one'][1] if au else X]]
    if o['top']:
        n = 1 if au else E(PICK) * o['bat']
        V.append(
            [
                'B',
                o['e'][1],
                4 * C['batch'][0] * slots + n * C['test_batch'][0],
                C['batch'][1] * slots + n * C['test_batch'][1],
                n * C['dec_batch'][1],
            ]
        )
    J = t / E(20.2)
    if o['Pc'] is not None:
        J = min(t / E(o['L']), q0 / star(o['Pc'], 0))
    tests = J + picked
    V.append(
        [
            'K',
            o['e'][2],
            4 * made * C['wallet'][0] + tests * C['test_payment'][0] + J * o['ln'] * E(14.33) + slots * C['redo'][0],
            made * C['wallet'][1] + tests * E(o['ar'] + 0.3 + o['more']),
            (2 if au else picked) * C['dec_wallet'][1],
        ]
    )
    if not au:
        V.append(['H', o['e'][3], made / 2 * C['history'][0], made / 2 * C['history'][1], picked * C['dec_history'][1]])
    st = []
    mem = 0
    for (h, e, c, t1, t2), d in zip(V, dl):
        q = t / g[h]
        cj = 0
        if h == 'G' and tick:
            cj = q0 * max(E(o['ng']) / star(o['Pg'], E(o['ng'])), nk / star(o['Pt'], nk))
        Q = q + c + cj
        mu = max(ceil(lg(Q)), 20)
        r = sqrt((q + 1) * (c + cj + (q if h == 'G' else 0)))
        eta = KK[h] * Q * p
        if mu > 100:
            return 1e9
        d0 = 2 * sqrt(32 * NU[h]) * min(Q, q + r)
        d1 = (4 * q + 4.3 * r) * sqrt(eta)
        ph = (
            2 * d0
            + d1
            + (1 + 2 * (d0 + d1 + sqrt(eta))) * (2 * q + sqrt(Q)) * sqrt(E(-e) * (1 + (E(-18) if NU[h] else 0)))
            + E(-50)
        )
        rr = 2 * mu + d
        ar_ = (mu, *SH[h][ci][:2], rr, SH[h][ci][2], o['capH'] if h == 'H' and mu > 62 else 30)
        s, th, mm = (tab2(*ar_) if o['t2'] else tab(*ar_))[:3]
        s += E(12)  # a margin of 2^12 gates a step
        mem = max(mem, mm)
        st.append((d0, ph, (6 if SH[h][ci][2] else 3) * Q * E(-rr / 2)))
        ee = em * g[h] if em else EC[h]
        k = (s + ee) / g[h] if ci else max(1 + E(th + 2) / g[h], s / g[h])
        if h == 'G' and (tick or o['Pc'] is not None):
            ro = max(E(o['ng']) * s / star(o['Pg'], E(o['ng'])), (Ck + nk * s) / star(o['Pt'], nk)) if tick else 0
            k = max(k, 1 + E(th + 2) / g[h] + 2 * s / E(o['L']))
            t1 += ro * q0
        if info is not None:
            info.append(
                (
                    h,
                    round(lg(q), 1),
                    round(lg(c + cj + 1), 1),
                    mu,
                    rr,
                    round(lg(s), 2),
                    round(lg(k), 2),
                    round(ph * ph, 3),
                )
            )
        t = k * t + s * c + t1 + t2
    q = t / g['B']
    t += E(o['cap'])
    P = o['col'] * p * ((t / g['B']) ** 3 + (t / E(16.22 - max(sc, o['ar2']))) ** 3)
    if info is not None:
        info.append(('col', round(lg(t / g['B']), 1), round(lg(P), 1)))
    if au:  # the signer: honest code as cs calls, 2^30 keys at 2^64 signatures each
        cs = E(80)
        et = 2 * (q + cs) * p
        sg = (
            2 * q * (E(-o['e'][3] / 2) + E(-176 / 2) + ci * sqrt(E(30 + 64) * p))
            + ci * ((4 * q + 4.3 * sqrt(q * cs)) * sqrt(et) + 3 * q * E(-192 / 2))
            + sqrt(cs * E(-o['e'][3]) + ci * E(-57.4))
        ) ** 2
        P += sg
        if info is not None:
            info.append(('sig', round(lg(q), 1), round(sg, 3)))
    if info is not None:
        info.append(('qubits', round(mem, 1)))
    for d0, ph, d5 in st[::-1]:
        P = (d0 + sqrt((sqrt(P) + d5) ** 2 + ph * ph)) ** 2
    return P


def best(T, ci, sc, em, o, grid):
    n = 2 + o['top'] + (o['ev'] == 'S')
    dl = [grid[1]] * n
    b = amp(T, ci, sc, em, dl, o)
    for _ in range(2):
        for i in range(n):
            for d in grid:
                x = dl[:i] + [d] + dl[i + 1 :]
                v = amp(T, ci, sc, em, x, o)
                if v < b:
                    b, dl = v, x
    return b, dl


G1 = (10, 14, 18, 24)


def bits(ci, sc, em=1, info=None, tgt=1.0, **k):
    o = dict(D0, **k)
    G = tuple(x + int(-lg(tgt)) for x in G1)
    if best(20, ci, sc, em, o, G)[0] > tgt:
        return None
    lo, hi = 20, 72
    for _ in range(14):
        m = (lo + hi) / 2
        if best(m, ci, sc, em, o, G)[0] <= tgt:
            lo = m
        else:
            hi = m
    if info is not None:
        amp(lo, ci, sc, em, best(lo, ci, sc, em, o, G)[1], o, info)
    return lo


def flo(sc, em=1, T=30, **k):
    return lg(best(T, 1, sc, em, dict(D0, **k), (14, 24, 36, 50, 70))[0])
