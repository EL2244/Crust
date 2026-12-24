# proof seeds, unbound masks, positions, bytes, layouts, windows
from model import *
from fractions import Fraction as Fr
import itertools

rn = random.Random(3)


# second press of ONE signer under a repeated (h,tau): which proofs of the run change
def prf(S, rho, rel, tau, h, sd):
    r = build(S, rho)[3]
    return {i: H('pf', F(r, 'coin', tau, h, i, sd), repr(rel[2][i])) for i in rel[2]}


part = [0, 0]
whole = [0, 0]
n = 200
for _ in range(n):
    t = rn.randint(1, 4)
    ch = chain(0)
    As = [acct(rn), acct(rn, t, t + 1)]
    m = 1 + rn.randint(2, 3)
    lay = layout(0, [(0, 0), (1, m - 1)], 'open', [-3, 3])
    pl = [mkplan(rn, ch, As[0], 1, -3, True, m), mkplan(rn, ch, As[1], m - 1, 3, False, m)]
    Ss, rho = sess(rn, As, pl, lay)
    Ds = [draft(S, rho) for S in Ss]
    ap = [press(S, rho, Ds, rn) for S in Ss]
    tau = rn.randbytes(16)
    a2 = dict(ap[1])
    ix = rn.choice(sorted(a2))
    a2[ix] = press(Ss[1], rho, Ds, rn)[ix]
    for b in (0, 1):
        x, y = [
            prf(
                Ss[1],
                rho,
                release(Ss[1], a, rho, Ds, {}, 88, tau, ch, 100),
                tau,
                88,
                H('sg', sorted(a.items())) if b else 0,
            )
            for a in (ap[1], a2)
        ]
        d = sum(x[i] != y[i] for i in x)
        part[b] += 0 < d < len(x)
        whole[b] += d == len(x)
print(
    'proofs of a run after a second press: coins without signature digest partial',
    part[0],
    'whole',
    whole[0],
    '; with digest partial',
    part[1],
    'whole',
    whole[1],
    'of',
    n,
)
# masks = xor of halves, not bound to ciphertexts: J forged inbound ciphertexts read v
for J in (8, 14, 20):
    ok = 0
    for _ in range(2000):
        v = rn.randrange(-(1 << 54), 1 << 54)
        A = rn.getrandbits(64)
        Bs = [rn.getrandbits(64) for _ in range(J)]
        z = [(v - (A ^ b)) % M for b in Bs]
        kn = val = 0
        m63 = (1 << 63) - 1
        for j in range(1, J):
            P = Bs[0] & ~Bs[j] & m63
            N = Bs[j] & ~Bs[0] & m63
            d = ((z[0] + Bs[0] - z[j] - Bs[j]) % M) >> 1
            w = (d + N) & m63
            val |= (w & P) | (~w & N)
            kn |= P | N
        g = (z[0] + (val ^ Bs[0])) & m63
        g -= (1 << 63) * (g >= 1 << 62)
        ok += kn == m63 and g == v
    print('forged ciphertexts', J, 'read', ok, '/2000 bound on failure', 63 / 2 ** (J - 1))
# positions
pl = list(itertools.permutations(range(4), 2))
print(
    'solo chance',
    Fr(sum(a // 2 != b // 2 and (a // 2, b // 2) == (c // 2, d // 2) for a, b in pl for c, d in pl), len(pl) ** 2),
)
# bytes; c is the envelope: ML-KEM-512, 768, 1024 (ciphertext + 48), then the diversified KEM (an input)
b = lambda m, c: 1 + 128 * m + (40 + c) * m + 576 * m + 17 + 32 * (m - 1)
for c in (816, 1136, 1616, 1488):
    print(
        'c',
        c,
        'bodies',
        [b(m, c) for m in (1, 2, 3, 4)],
        'no memo',
        [b(m, c) - 528 * m for m in (1, 2, 3)],
        'two solo',
        2 * b(1, c),
        'step',
        b(2, c) - b(1, c),
    )
for c, adr in ((816, 899), (1136, 1283), (1616, 1667), (1488, 1507)):
    print(
        'c',
        c,
        'seen line: cell',
        744 + c,
        'address',
        adr,
        'seed, value, text',
        32 + 8 + 512,
        'total',
        744 + c + adr + 552,
    )
for g in (1, 2, 3):
    print('extra link bytes g', g, [(m, 32 * (len(edges(m, g)) - (m - 1))) for m in (1, 2, 3, 4, 5, 6, 7, 16)])
for k in (2, 3, 5, 7):
    print(
        'session bytes a one-cell party, k',
        k,
        'open',
        32 + 96,
        'blind (ML-KEM-512, 768, 1024)',
        [32 + ek + 96 + (k - 1) * (ct + 40) for ek, ct in ((800, 768), (1184, 1088), (1568, 1568))],
    )


# complete layouts
def comps(m, k):
    for c in itertools.combinations(range(1, m), k - 1):
        c = (0,) + c + (m,)
        yield [(c[i], c[i + 1] - 1) for i in range(k)]


for g in range(4):
    for k in range(2, 9):
        r = [
            (
                m,
                sum(len(cross(dict(m=m, g=g, run=x))) == k * (k - 1) // 2 for x in comps(m, k)),
                sum(1 for _ in comps(m, k)),
            )
            for m in range(k, 15)
        ]
        print(
            'graph',
            g,
            'k',
            k,
            [x for x in r if x[1]][:3],
            '.. largest m',
            max([x[0] for x in r if x[1]], default=None),
            'all layouts' if all(x[1] == x[2] for x in r) else '',
        )
# windows
g8 = lambda T: (T - 10) // 8 * 8
print(
    'life newest',
    sorted({g8(T) + 64 - T for T in range(100, 200)}),
    'older',
    sorted({g8(T) - 8 + 64 - T for T in range(100, 200)}),
    'stays allowed',
    sorted({max(U for U in range(T, T + 40) if g8(T) in (g8(U), g8(U) - 8)) - T for T in range(100, 200)}),
)
# every mode and graph, random honest runs incl. k=1
ok = tot = 0
for _ in range(300):
    g = rn.randint(0, 3)
    mode = rn.choice(('open', 'blind'))
    k = rn.randint(1, 3) if mode == 'open' else (2 if g == 0 else rn.randint(2, 3))
    m = rn.randint(k, 6)
    run_ = rn.choice(list(comps(m, k)))
    net = [rn.randrange(-(10**9), 10**9) for _ in range(k - 1)]
    net.append(-sum(net))
    ch = chain(g)
    As = [acct(rn) for _ in range(k)]
    pl = [mkplan(rn, ch, As[p], b_ - a + 1, net[p], p == 0, m) for p, (a, b_) in enumerate(run_)]
    tot += 1
    ok += valid(run(*sess(rn, As, pl, layout(g, run_, mode, net)), rn, ch, 100)[0], ch, 101)
print('honest runs', ok, '/', tot)
