# Nested quantum bound of a tower of proofs under one gate budget (log2 units).
# Levels: G top or seal (BLAKE2b), B batch (BLAKE3), K leaf (Keccak-f), H history proof (BLAKE3).
# lad lists, top down: level, round error, table error, honest calls, honest gates, decoding gates, cap flag.
# ci = 0: callers of the hash; 1: callers of the cipher. g0: textbook gate count of one hash call.
# sc: a guess that each of the attacker's steps costs at least g0 / 2^sc gates (one number, or one for each level).
# em: price of a background call (0: one step; a number: that many g0; a dict: gates for each level). k2 = 1: two
# untagged leaf shapes.
from math import sqrt, log2, ceil

p = 2.0**-256
E = lambda x: 2.0**x


def sh(l, mu, l0, th, t1, A, K):
    lk = lambda a, w: 2 * a + 3 * w
    w2 = A * (mu + t1) + K
    return 2 * (
        ceil(max(l - l0, 0) / 64) * lk(64, l0)
        + ceil(min(l, l0) / 64) * lk(64, w2)
        + A * lk(mu + t1, mu + th)
        + min(l, l0)
        + 2 * (l0 + w2 + mu + th)
    )


g0 = dict(G=17.65, B=15.85, K=17.22, H=15.85)
S = dict(G=(17.48, 17.73), B=(17.32, 18.42), K=(18.0, 19.1), H=(18.67, 18.67))  # hash, cipher
TH = dict(G=10, B=10, K=12, H=12)
# NU: the densities nu of the oracles' slices; KK: the factors in eta = KK Q p (notes/recursion/short-proof-tower.md,
# Sections 2, 3 and 5)
NU = dict(G=0, B=E(-248), K=E(-264), H=E(-204))
KK = dict(G=1, B=3, K=1, H=1)
# blocks, items, look-up factor, squeeze slack, decoding cap under G
NB = 24.3
NI = 38.2
D0 = 2
SQ = 18
CAP = 8
# Loads, as log2 (for each item, for each block): calls c, other gates t1, decoding t2, and calls and gates to simulate
# a masked proof.
# ../../recursion/short-proof-tower-recording/loads.py counts them.
LOAD = dict(
    seal=dict(c=(15.1, 24.5), t1=(36.6, 44.6), t2=(33.5, 42.5), cs=(13.8, 23.4), ts=(31.2, 39.8)),
    top=dict(c=(12.9, 24.3), t1=(32.2, 43.5), t2=(30.7, 41.5), cs=(11.3, 23.4), ts=(27.8, 40.0)),
    batch=dict(c=(15.1, 24.9), t1=(36.9, 46.8), t2=(34.2, 44.1)),
    leaf=dict(c=(19.7, None), t1=(39.2, None), t2=(39.9, None), cs=(17.0, None), ts=(32.6, None)),
    history=dict(c=(23.5, None), t1=(42.1, None), t2=(40.9, None)),
)
GRADED = dict(
    seal=LOAD['seal'],
    top=dict(c=(12.9, 24.3), t1=(32.3, 43.5), t2=(30.8, 41.5)),
    batch=dict(c=(15.6, 25.4), t1=(37.0, 46.9), t2=(34.5, 44.4)),
    leaf=dict(c=(20.4, None), t1=(39.3, None), t2=(39.9, None)),
    history=dict(c=(25.1, None), t1=(44.0, None), t2=(42.7, None)),
)
# One check, as log2: bits sent (at least), calls, other gates. For batches and leaves PER_CALL is the gates for each
# call.
CHECK = dict(seal=(18.7, 14.9, 35.1), top=(19.0, 14.9, 36.1), batch=(21.0, 13.8, 34.0), leaf=(18.2, 9.4, 31.6))
PER_CALL = dict(batch=20.2, leaf=22.2)


def ld(level, what, n=None):
    a, b = LOAD[level][what]
    return E((NI if n is None else n) + a) + (E(NB + b) if b else 0)


XH = None  # if set, log2 of the gates charged for decoding a history proof, for each item


def lad(depth, hist, tops=1, k2=0):
    L = []
    if depth > 1:
        u = ('seal', 'top')[depth - 2]
        L.append(
            (
                'G',
                132,
                146,
                tops * ld(u, 'c') + E(30 + CHECK[u][1]),
                tops * ld(u, 't1') + E(30 + CHECK[u][2]),
                ld(u, 't2'),
                1,
            )
        )
    if depth == 3:
        L.append(
            (
                'B',
                132,
                146,
                ld('batch', 'c') + E(50),
                ld('batch', 't1') + E(50 + PER_CALL['batch']),
                ld('batch', 't2'),
                0,
            )
        )
    L.append(
        ('K', 132 - k2, 146, ld('leaf', 'c') + E(50), ld('leaf', 't1') + E(50 + PER_CALL['leaf']), ld('leaf', 't2'), 0)
    )
    if hist:
        L.append(('H', 140, 170, ld('history', 'c'), ld('history', 't1'), E(NI + XH) if XH else ld('history', 't2'), 0))
    return L


STEPS = {}  # log2 of the steps Q at each level in the last evaluation


def amp(T, depth, hist, ci, sc, em=0, **k):
    if not isinstance(sc, dict):
        sc = dict.fromkeys(g0, sc)
    if em and not isinstance(em, dict):
        em = {o: em * E(g0[o]) for o in g0}
    t = E(T + 17.22 - sc['K'])
    st = []
    for o, e, lp, c, t1, t2, cap in lad(depth, hist, **k):
        g = E(g0[o] - sc[o])
        s = E(S[o][ci])
        q = t / g
        Q = q + c
        STEPS[o] = log2(Q)
        r = sqrt((q + 1) * c)
        eta = (KK[o] + (k.get('k2', 0) if o == 'K' else 0)) * Q * p
        d0 = D0 * sqrt(32 * NU[o]) * min(Q, q + r)
        d1 = (4 * q + 4.3 * r) * sqrt(eta)
        ph = (
            d0 + d1 + (1 + 2 * (d0 + d1 + sqrt(eta))) * (2 * q + sqrt(c)) * sqrt(E(-e) * (1 + (E(-SQ) if NU[o] else 0)))
        )
        last = o == 'H' or (o == 'K' and not hist)
        st.append((d0, ph, (6 if NU[o] and (ci or last) else 3) * Q * E(-lp / 2)))
        t = (
            ((s + (em[o] if em else g)) / g if ci or last else max(1 + E(TH[o] + 2) / g, s / g)) * t
            + s * c
            + t1
            + (min(t2, E(CAP) * t) if cap else t2)
        )
    P = 8 / 3 * p * ((t / E(15.85 - sc['B'])) ** 3 + hist * (t / E(16.22 - sc['K'])) ** 3)
    for d0, ph, dt in st[::-1]:
        P = (d0 + sqrt((sqrt(P) + dt) ** 2 + ph * ph)) ** 2
    return P


def bits(*a, **k):
    if amp(0, *a, **k) > 1:
        return 'void'
    lo, hi = 0, 80
    for _ in range(50):
        m = (lo + hi) / 2
        if amp(m, *a, **k) <= 1:
            lo = m
        else:
            hi = m
    amp(lo, *a, **k)
    return '%.3f' % (int(lo * 1000) / 1000)  # rounded down


flat = lad


def graded(eh):
    """Graded errors: top or seal 132, batch 136, each leaf shape 136, history eh; the loads GRADED; leaf table at mu = 68, rho = 2^-152; history table at mu = 72."""
    global lad, LOAD
    LOAD = GRADED
    S['K'] = (18.02, 19.17)
    S['H'] = (18.68, 18.68)

    def lad(depth, hist, tops=1, k2=0):
        return [
            (o, {'G': 132, 'B': 136, 'K': 136 - k2, 'H': eh}[o], 152 if o == 'K' else lp, c, t1, t2, cap)
            for o, e, lp, c, t1, t2, cap in flat(depth, hist, tops, k2)
        ]
