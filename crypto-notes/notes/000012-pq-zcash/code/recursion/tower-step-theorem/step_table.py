# Rows of quantum bits under one gate budget: "function callers, cipher callers (log2 floor at 2^30)".
# n = log2 of items in 50 years (31.6, 38.2, 39.8, 47.2 for 1, 100, 300, 50,000 payments a second); a step costs g0 /
# 2^sc.
# Modes: plain (provers run in full), mask (simulators, coded evidence), idle (no honest load). J = log2 of relayed
# calls.
from step_bounds import *

LAD = ('leaf', 'seal', 'tower')
# loc=1 charges no decoding: for theft the game picks only the few lists that lead to one spend.
KIND = {
    'flat': (dict(), b0),
    'history': (dict(below='history', e=(132, 132, 132, 140)), b2),
    'signer': (dict(below='signer', loc=1), bS(127)),
}


def show(st, bot, sc, em=0, on=0):
    return ', '.join(
        f2(sol(lambda T: chain(T * u / E(sc), st(ci), bot, sc, em, on))) for ci in (0, 1)
    ) + ' (%.2f)' % lg(chain(E(30) * u / E(sc), st(1), bot, sc, em, on))


# 2^30 further checks
checks = lambda nm, s: (
    s
    if nm == 'leaf'
    else [
        dict(
            s[0],
            C=s[0]['C'] + E(30 + CHECK[nm.replace('tower', 'top')][1]),
            h=s[0]['h'] + E(30 + CHECK[nm.replace('tower', 'top')][2]),
        )
    ]
    + s[1:]
)


def row(nm, mode='plain', sc=0, em=0, on=0, n=38.2, J=50, **k):
    if mode == 'mask':
        k.update(mask=1, coded=1)
    return show(lambda ci: checks(nm, steps(nm, ci, n, relayK=J, relayH=J, on=on, **k)), b0, sc, em, on)


def below(nm, kind, mode, sc, J=50):  # one more oracle level under the leaf
    k, bot = KIND[kind]
    k = dict(k, mu=(66, 67, 68))
    if mode == 'mask':
        k.update(mask=1, coded=1)

    def st(ci):
        s = steps(nm, ci, 38.2, relayK=J, relayH=J, **k)
        if mode == 'idle':
            s0 = steps(nm, ci, 38.2, relayK=None, relayH=None, **k)
            s = [dict(a, C=a['C'] - b['C'], h=a['h'] - b['h']) for a, b in zip(s, s0)]
        return checks(nm, s)

    return show(st, bot, sc)


for nm in LAD:
    print(
        nm,
        'g0, 0.9 g0, /2, /4',
        [row(nm, sc=s) for s in (0, 0.152, 1, 2)],
        'cipher, e = 2, 4 g0 at g0, /4',
        [row(nm, sc=s, em=m).split()[1] for s in (0, 2) for m in (2, 4)],
    )
    print(
        nm,
        'online',
        [row(nm, sc=s, on=1) for s in (0, 2)],
        '2^17 R qubits',
        row(nm, cap=17, mu=(66, 68, 68)),
        'rounds 136',
        row(nm, e=(136,) * 4, mu=(67, 68, 68)),
    )
    print(
        nm,
        '1, 300, 50,000 a second',
        [row(nm, n=n) for n in (31.6, 39.8, 47.2)],
        'masked g0, /4',
        [row(nm, 'mask', s) for s in (0, 2)],
        '50,000',
        row(nm, 'mask', n=47.2),
    )
    for k in ('history', 'signer'):
        print(nm, k, {m: [below(nm, k, m, s) for s in (0, 2)] for m in ('idle', 'plain', 'mask')})
    print(
        nm,
        'J = 56: flat',
        row(nm, J=56),
        'history',
        [below(nm, 'history', m, 0, 56) for m in ('plain', 'mask')],
        'signer, masked',
        below(nm, 'signer', 'mask', 0, 56),
    )


# plain gates: one sorted list at 11a+n+20 gates an entry; the last table plain or with swap gates; no load
def plain(t, lv, ram):
    tot = 0
    for i, (o, a, n) in enumerate(lv):
        T = t / E(g0[o])
        tot += 4 * T * T * E(-132)
        t = 6 * t if i == len(lv) - 1 and ram else t + (11 * a + n + 20) * (T + 1) ** 2
    return tot + col(t / E(15.85))


for ram in (0, 1):
    print(
        'plain gates,',
        'all but the last table' if ram else 'all tables',
        [
            f2(sol(lambda T: plain(T * u, lv + [('K', 1336, 1600)], ram), hi=70))
            for lv in ([], [('G', 1024, 512)], [('G', 1024, 512), ('H', 774, 512)])
        ],
    )


# seal over leaves, round error 2^-e and n-bit digests at both levels, s = 1.6 g0 under G and 6 g0 under K, no load;
# budget in priced calls of G; a, b = prices over g0 of both BLAKEs and of Keccak-f
def wide(T, e, n, a, b):
    cg, ck = 1 + 1.6 / a, 1 + 6 / b
    pn = E(-n)
    f = lambda R: 2 * R * E(-e / 2) + 8.3 * R**1.5 * sqrt(pn)
    t2 = cg * T * a * E(g0['G'])
    q2 = t2 / (b * u)
    return f(T) ** 2 + (f(q2) + 2 * q2 * sqrt(32 * E(-max(264, n + 8)))) ** 2 + col(ck * t2 / (a * E(g0['H'])), pn)


print(
    'wider digests, first price, /4',
    [
        (e, n, [fm(sol(lambda T: wide(T, e, n, a, b))) for a, b in ((0.75, 0.9), (0.25, 0.25))])
        for e, n in ((140, 256), (170, 256), (180, 288), (196, 400))
    ],
)
# at g0/4, the masked ladders at 50,000 payments a second; then theft at 100 a second, with a signer error of 2^-140
print('masked, 50,000 a second, /4', [(nm, row(nm, 'mask', 2, n=47.2)) for nm in LAD[1:]])
KIND['signer'] = (KIND['signer'][0], bS(140))
print('signer error 2^-140, g0, /4', [(nm, [below(nm, 'signer', 'plain', s) for s in (0, 2)]) for nm in LAD])


# Proposition 4 with the ledger's hash kept at 32 bytes
def wide32(T, e, n, a, b):
    t3 = (1 + 6 / b) * (1 + 1.6 / a) * T * E(g0['G'] - g0['H'])
    return wide(T, e, n, a, b) - col(t3, E(-n)) + col(t3)


print(
    "wider digests, the ledger's hash at 32 bytes",
    [
        (e, n, [fm(sol(lambda T: wide32(T, e, n, a, b))) for a, b in ((0.75, 0.9), (0.25, 0.25))])
        for e, n in ((180, 288), (196, 400))
    ],
)


# The masked rows again, with the terms of Theorem 2 at each simulated level: delta_h in the distance from valid states
# and twice outside the root (once more for the tests that B leaves out), P_ab under the root, and every attempt charged
# its cap in delta_h and Phi. Block proofs: four attempts of 2^30.5 calls, failure rate 2^-32.4, Proposition 6 of the
# masked seal, one proof for every 2^13.9 items. Wallet proofs: six attempts of four times the mean number of calls.
def hidden(o, n, T, C):
    if o == 'G':
        m = 4 * E(n - 13.9)
        C += m * E(30.5)
        ab = m / 4 * E(-4 * 32.4) + 1341 * sqrt(2 * m * (T + C) * p)
        a, b = 4, 7
    else:
        m = 6 * E(n)
        C += 24 * ld('leaf', 'c', n)
        ab = m * E(-124)
        a, b = 4.1, 13
    return C, 2 * (16 + 4) * m * sqrt(T * p) + a * T * sqrt(m * p) + sqrt((16 + b) * m * C * p), ab


worst = [0, 0]


def chain_h(t, st, bottom, sc, n, sim, note=0):
    L = []
    for d in st:
        o, g = O[d['o']], E(d['g'] - sc)
        T, C, dh, ab = t / g, d['C'], 0, 0
        er = (6 if d['two'] else 3) * (T + C) * E(-d['lp'] / 2)
        if d['o'] in sim:
            C, dh, ab = hidden(d['o'], n, T, C)
            if note:
                worst[:] = max(worst[0], dh), max(worst[1], ab)
        Ph = Db(o, T, C, d['e']) + dh * (1 + 2 * (2 * T + sqrt(C)) * sqrt(eps(o, d['e'])))
        L.append((Ph, dl0(o, T, C) + 2 * dh, er, ab))
        c = (g + d['s']) / g if d['ci'] else max(1 + d['rd'] / g, d['s'] / g)
        t = c * t + d['s'] * d['C'] + d['h'] + (min(d['X'], d['chi'] * t) if d['chi'] else d['X'])
    P = bottom(t, sc)
    for Ph, out, er, ab in L[::-1]:
        P = (out + sqrt((er + sqrt(P)) ** 2 + Ph * Ph + ab)) ** 2
    return P


def masked(nm, kind, sc, n, on):
    k, bot = KIND[kind]
    sim = ('G' if kind == 'flat' else 'GK') if on else ''
    st = lambda ci: checks(nm, steps(nm, ci, n, relayK=50, relayH=50, mask=1, coded=1, **k))
    r = []
    for ci in (0, 1):
        x = sol(lambda T: chain_h(T * u / E(sc), st(ci), bot, sc, n, sim))
        chain_h(E(x or 30) * u / E(sc), st(ci), bot, sc, n, sim, 1)
        r.append(f2(x))
    return ', '.join(r) + ' (%.2f)' % lg(chain_h(E(30) * u / E(sc), st(1), bot, sc, n, sim))


KIND['signer'] = (KIND['signer'][0], bS(127))
CASES = [(nm, 'flat', sc, n) for nm in LAD[1:] for sc in (0, 2) for n in (38.2, 47.2)]
CASES += [(nm, k, sc, 38.2) for nm in LAD for k in ('history', 'signer') for sc in (0, 2)]
print(
    'masked rows with delta_h, P_ab and capped calls: entries that move',
    [(c, masked(*c, 0), masked(*c, 1)) for c in CASES if masked(*c, 0) != masked(*c, 1)],
    'largest delta_h 2^%.1f, P_ab 2^%.1f' % tuple(ceil(10 * lg(x)) / 10 for x in worst),
)
# One attempt: the union bound on P_ab, at the rates 2^-32.4 for a seal and 2^-21 for a wallet proof.
print(
    'one attempt, log2 of the union bound on P_ab: seals over 2^24.3 blocks %.1f, 2^38.2 wallet proofs %.1f (vacuous)'
    % (24.3 - 32.4, 38.2 - 21)
)
