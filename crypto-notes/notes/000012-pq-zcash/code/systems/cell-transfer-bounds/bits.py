"""Evaluate Theorem E of notes/systems/cell-transfer-bounds.md.

A figure is log2 of the T at which a bound reaches 1 (or 1/2), rounded down.
Every heuristic step is taken to lose nothing, and one-wayness has the value
that it has for a random function.
"""
from math import exp, factorial, floor, log2, sqrt

# All parameters are base-2 logarithms.
P1 = dict(
    eps=132, field=192,              # round error of a proof; field of the fold
    proof=256, other=256,            # proof and aggregation digests; the rest
    sig_eps=132, sig_digest=256, sig_key=256, seed=256,
    pos_cell=24, pos_merge=26.5,     # hash positions in one proof
    tx_cell=31, tx_merge=34,         # allowances for one extraction (work.py)
    honest=28,                       # honest work per cell
    core=80, inverter=85, cells=40)  # the core's calls; the inverter's; cells on the chain
WIDE = dict(P1, pos_merge=29, tx_merge=37, core=83, inverter=87)
PD = dict(WIDE, eps=199, field=256, proof=360, other=328,
          sig_eps=195, sig_digest=352, sig_key=256, seed=256)
P2 = dict(WIDE, eps=264, field=320, proof=400, other=392,
          sig_eps=262, sig_digest=392, sig_key=304, seed=296)

KEYS, BUILDS, RUNS, RUNS_PER_KEY = 2.0**30, 2.0**10, 2.0**66, 2.0**64
SIG_POS, SIG_CLASSES, SIG_CALLS = 2**14, 2**7, 2**10   # upper bounds
ANY = 2.0**300
COLUMNS = (None, ANY, 2.0**40, 2.0**62)   # None is a classical attacker


def rise(a, d):
    """(a + d)^1.5 - a^1.5, without cancellation."""
    b = a + d
    return d * (b + sqrt(a * b) + a) / (sqrt(b) + sqrt(a))


def kap(T, D, Tc, eps, p, cN):
    """Lemma 3 of tower-quantum-theorem; Lemma D of tower-theorem if classical."""
    Tb = T + Tc
    if D is None:
        return Tb * eps + Tb**2 * p / 2
    q, e = Tb * p, sqrt(Tc * eps)
    w, om = Tc * sqrt(q), Tc * q + 2 * sqrt(q * Tc * T)
    u = min(T * sqrt(6 * eps) + 2 / 3 * sqrt(6 * p) * rise(Tc, T),
            sqrt(min(D, T) * T) * (sqrt(6 * eps) + sqrt(cN * q)))
    return (u + min(sqrt((4 * e + 2 * w) * u) + 3.45 * (e + w),
                    2 * sqrt(e * u) + 4.24 * e + sqrt(om)))**2


def kap_sharp(T, D, Tc, eps, p, cN):
    """Theorem 2 of one-layer-fold-quantum, for quantum attackers of any depth."""
    Tb = T + Tc
    own = sqrt(2 * eps + 4 * eps**2) * (T + sqrt(Tc))
    return 8 / 9 * Tb**3 * p + (own + sqrt(4 * Tb**3 * p / 3))**2 + 2 * Tc * p


def col(T, D, Tc, p):
    """Lemma 3C of tower-quantum-theorem, with both densities p."""
    Tb = T + Tc
    if D is None:
        return Tb * p + Tb**2 * p / 2
    e = sqrt(Tc * (p + Tb * p))
    u = min(T * sqrt(6 * p) + 2 / 3 * sqrt(6 * p) * rise(Tc, T),
            sqrt(min(D, T) * T * (6 * p + 12 * Tb * p)))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


def one_way(T, D, Tc, P):
    """Lemma O(ii) of preimage-proof-signature, at the budget of Theorem E(b)."""
    guess = 2.0**-P['sig_key']
    e = 2 * KEYS * guess
    rest = (2 * Tc + 2.0**P['inverter'] + 1) * e + 2 * KEYS**2 * guess
    if D is None:
        return 4 * T * e + rest
    return (2 * sqrt(min(7 * D + 1, 4 * T) * 4 * T * e) + sqrt(rest))**2


def signature(T, D, Tc, ow, P):
    """Theorem A(b) and Lemma F of preimage-proof-signature.

    Terms below e^-256, and the factor 1 + 2^-50 on sqrt(P), are left out."""
    eps, p = 2.0**-P['sig_eps'], 2.0**-P['sig_digest']
    Tb, names = T + Tc, KEYS * BUILDS * RUNS_PER_KEY
    ec = (2.0**(-P['sig_key'] / 2) + sqrt(KEYS * BUILDS * p))**2
    ez = RUNS * 2.0**-min(512, P['sig_digest'] + 128)
    bad = (RUNS * RUNS_PER_KEY * (2.0**-257 + p / 2) + Tc * (ec + ez + RUNS * p)
           + (KEYS * BUILDS)**2 * p
           + RUNS**2 * (SIG_POS * 2.0**-512 + SIG_CLASSES * p * 2.0**-115))
    selections = exp(SIG_POS * names**2 * p / 2)
    if D is None:
        return (ow + selections * (Tb * eps + Tb**2 * p / 2) + 4 * Tb * names * p
                + T * (ec + ez + RUNS * p) + bad)
    D = min(D, T)
    e2, d = 2 * eps + 4 * eps**2, eps + Tb * p
    link = 3 * p * (1 + sqrt(6 * Tb * p))**2 * (SIG_POS + 2 * SIG_CLASSES)
    r = min(Tc * sqrt(3 * p * Tb),
            sqrt(3 * SIG_POS * Tc * Tb * p) + Tb * sqrt(45 * SIG_POS * Tc * p * d))
    a = sqrt(e2 * Tc) + min(
        T * sqrt(e2) + sqrt(4 * p / 3) * Tb**1.5,
        T * sqrt(e2) + T * sqrt(3 * p * Tb) + r,
        sqrt(e2 * D * T) + sqrt(link * D * Tb * min(Tb / 2, T)) + r)
    pairs = min(8 / 9 * Tb**3 * p, 6 * Tb * p * (sqrt(D * T) + sqrt(Tc))**2)
    sequential = ((1 + d) * sqrt(8) / (3 * p) * rise(eps, Tb * p)
                  + sqrt(Tb * d / (1 - d)))**2
    ks = min(sequential, pairs + a**2)
    delta = 2 * sqrt(D * T) * (sqrt(ec) + sqrt(ez)) + 2 * sqrt(T * RUNS * p)
    targets = ((2 * sqrt(D * T) + sqrt(Tc))**2 + 3 * Tb) * names * p
    return (delta + sqrt(ow + selections * ks + targets + 2 * Tc * p + bad))**2


def terms(T, D, L, n, P, level=kap):
    """The terms of Theorem E, for an event that names n leaves."""
    eps, p = 2.0**-P['eps'], 2.0**-P['proof']
    Tc = (2.0**(P['honest'] + P['cells'])
          + n * (2.0**P['tx_cell'] + L * 2.0**P['tx_merge']))
    R = Tc + 2.0**P['core']
    Dk, Db = (None, None) if D is None else (D + L, D + L + 1)
    K = sum(count * level(T, Dk, Tc, eps, p, 13 * 2**P[size] + 12 * 2**10)
            for count, size in ((1, 'pos_cell'), (L, 'pos_merge')))
    fold = kap(T, Db, Tc + 2**17, 191 * 2.0**-P['field'], p,
               2**11 * (13 * 64**2 + 12)) if L else 0
    ow = one_way(T, Db, Tc, P)
    sig = signature(T, Db, Tc + 2 * n * SIG_CALLS, ow, P)
    e1 = 2.0**(30 - P['seed'])
    rest = sig + R * e1 + 2.0**(64 - P['seed'])            # Lemma V
    forge = (T * e1 + rest if D is None
             else (2 * sqrt(min(Db, T) * T * e1) + sqrt(rest))**2)
    return dict(K=K, FOLD=fold, COL=col(T, Db, R, 2.0**-P['other']),
                Forge=forge, OW=ow)


def bound(name, L=12, P=P1, level=kap):
    """The bound on an event, or one term of the bound on burn."""
    everything = 2.0**P['cells']
    n, used = {
        'supply': (everything, 'K FOLD COL'),
        'recorded twice': (1, 'K FOLD COL'),
        'authority': (2**11, 'K FOLD COL Forge'),
        'burn': (everything, 'K FOLD COL Forge'),
    }.get(name, (everything, name))

    def f(T, D):
        t = terms(T, D, L, n, P, level)
        return sum(t[x] for x in used.split())
    return f


def bits(f, D, target=1):
    lo, hi = 0, 200
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid, D) < target else (lo, mid)
    return floor(10 * lo - 1e-6) / 10


def row(label, f, target=1, columns=COLUMNS):
    print(f'{label:44}' + ''.join(f'{bits(f, D, target):11.1f}' for D in columns))


EVENTS = ('supply', 'recorded twice', 'authority', 'burn')
print(' ' * 44 + ''.join(f'{x:>11}' for x in
                         ('classical', 'quantum', 'D = 2^40', 'D = 2^62')))
for target in (1, 0.5):
    print(f'\nThe bound reaches {target}')
    for L in (12, 0):
        for name in EVENTS:
            only_col = (L, name) == (0, 'recorded twice')
            row(f'  L = {L}, {name}', bound('COL' if only_col else name, L), target)

print('\nSingle terms, L = 12, all cells named')
row('  K, round errors', bound('K', P=dict(P1, proof=600)))
row('  K, proof digests', bound('K', P=dict(P1, eps=600)))
for name in ('FOLD', 'COL', 'Forge', 'OW'):
    row('  ' + name, bound(name))

print('\nBurn, L = 12, one parameter changed')
row('  round error 2^-135', bound('burn', P=dict(P1, eps=135)))
row('  2^48 cells', bound('burn', P=dict(P1, cells=48)))

print('\nBurn, L = 12, wider parameters')
for label, P in (('PD', PD), ('P2', P2), ('P2 with 384-bit digests',
                 dict(P2, proof=384, other=384, sig_digest=384))):
    for target in (1, 0.5):
        row(f'  {label}, at {target}', bound('burn', P=P), target)

print('\nQuantum, L = 12, with Theorem 2 of one-layer-fold-quantum in K')
for name in EVENTS:
    row('  ' + name, bound(name, level=kap_sharp), columns=(ANY,))

print('\nlog2 of the quantum bound at T = 0, L = 12')
for name in EVENTS:
    print(f'  {name:42}{log2(bound(name)(0, ANY)):11.1f}')

print('\nlog2 of the generic cost of five-way matches on 3(c + 17) bits')
for c in (5, 8):
    b = 3 * (c + 17)
    print(f'  c = {c}: 28 matches, classical {(4 * b + log2(28 * factorial(5))) / 5:.1f};'
          f' one match, quantum {b * 15 / 31:.1f}')

print('\nWith more honest work per cell')
for h, L in ((32, 12), (32, 0), (44.5, 12)):
    for name in EVENTS:
        if (L, name) != (0, 'recorded twice'):
            row(f'  2^{h}, L = {L}, {name}', bound(name, L, P=dict(P1, honest=h)))
