# The bounds of bits.py, written separately in 150-digit decimal arithmetic and rounded to three decimals.
# C0 is the game's cap on honest calls (2^77, and 2^31 per part), plus 2^83 mining calls at wider digests.
from decimal import Decimal as Dc, getcontext

getcontext().prec = 150
two = Dc(2)
P = lambda x: two ** Dc(str(x))
sq = lambda x: x.sqrt()
h = lambda x: x * sq(x)


def col(T, D, C, p, e0):
    D = min(D, T)
    B = T + C
    q = e0 + B * p
    u = min((1 + q) * (T * sq(2 * e0) + 2 * sq(2 * p) * (h(B) - h(C)) / 3), sq(D * T * (3 * e0 + 6 * B * p)))
    e = sq(C * q)
    return (u + Dc('2.06') * sq(e * u) + Dc('4.74') * e) ** 2


def E(T, D, C, e, p, m, ms=1, Lw=0, sl=None, show=False):
    D = min(D, T)
    B = T + C
    d = e + B * p
    q = B * p
    o = {}
    k = 3 * p * (1 + sq(6 * B * p)) ** 2
    lk = lambda c: sq(k * c * D * T * (C + T / 2))
    e2 = lambda x: 2 * x + 4 * x * x
    o['b'] = ((1 + d) * 2 * sq(two) / (3 * p) * (h(d) - h(e)) + sq(B * d / (1 - d))) ** 2
    u = T * sq(3 * d)
    x = sq(C * e)
    o['c'] = (u + 2 * sq(x * u) + Dc('4.24') * x + sq(C * q + 2 * sq(q * C * T))) ** 2
    rho = 2 * sq(2 * ms * p) * (h(B) - h(T)) / 3
    c = col(T, D, C, p, Dc(0))
    o['d'] = c + (T * sq(e2(e)) + x + rho + 2 * sq(3 * ms * p) * (h(B) - h(C)) / 3) ** 2
    own = lambda y: sq(e2(y) * D * T) + sq(y * C) + rho
    if Lw:
        a = own(e) + (1 + sq(Lw * ms * T * p)) * lk(3 * ms)
    else:
        a = own(e) + lk(m)
        if sl:
            e0, N, ht = sl
            a += D * sq(k * ht * N * T) * (own(e0) + lk(3 * N)) + k * N * T * sq(D * B) / 2
    o['e'] = c + a * a
    if show:
        return {z: round(float(v.ln() / two.ln()), 1) for z, v in o.items()}
    return min(o.values())


def solve(f, th=1):
    lo, hi = 30.0, 160.0
    for _ in range(24):
        m = (lo + hi) / 2
        if f(P(m)) < th:
            lo = m
        else:
            hi = m
    return round(lo, 3)


def tot(T, D, e, n, na, F, w, L=14, NP=40):
    wide = n > 256
    N = P(29 if wide else 25.2)
    C = (L + 2) * P(NP + (35 if wide else 31))
    C0 = P(77) + P(31 + NP) + (P(83) if wide else 0)
    D = (P(D) + L + 1) if D else T
    s = Dc(0)
    pa = P(-na)
    if '1' in w:
        s += E(T, D, P(63), P(-e), P(-n), N + 2048)
    if 't' in w:
        s += L * E(T, D, C, P(-e), P(-n), N + 2048) + E(T, D, C, P(-e), P(-n), P(24) + 2048)
    if 'f' in w:
        s += E(T, D, C + P(14), 63 * P(-F), P(-min(n, na)), 0, 16, P(14))
    if 'c' in w:
        s += col(T, D, C + C0, pa, 2 * pa)
    if 'h' in w:
        s += col(T, D, C + C0, 182 * pa, 364 * pa)
    if 'a' in w:  # Theorem 1 of the device bound
        e1, e2, e3 = P(-226), P(-216), P(-127.99)
        f = (C + C0 + P(77)) * (e1 + e2) + (C + P(77)) * (e2 + e3) + P(-64) + P(-80)
        s += (2 * sq(min(D, T) * T) * (sq(e1) + sq(e2) + sq(e3)) + sq(f)) ** 2
    return s


cols = [
    (128, 256, 256, 192, 0),
    (128, 256, 256, 192, 62),
    (128, 256, 256, 192, 40),
    (132, 256, 256, 192, 0),
    (132, 256, 256, 192, 62),
    (132, 256, 256, 192, 40),
    (256, 384, 384, 320, 0),
    (264, 392, 384, 320, 0),
    (197, 360, 360, 256, 62),
]
for nm, w, k in [
    ('layer', '1', {}),
    ('fold', 'f', {}),
    ('c1', 'c', {}),
    ('c1+c2', 'ch', {}),
    ('L0', 'tc', dict(L=0)),
    ('L10', 'tfc', dict(L=10)),
    ('L14', 'tfc', {}),
    ('blk14', 'tfch', {}),
    ('2^48', 'tfc', dict(NP=48)),
]:
    print(nm, [solve(lambda T: tot(T, D, e, n, na, F, w, **k)) for e, n, na, F, D in cols], flush=True)
for nm, w in (('theft alone', 'a'), ('burning with theft, L14', 'tfca'), ('blocking with theft, L14', 'tfcha')):
    print(nm, [solve(lambda T: tot(T, D, 132, 256, 256, 192, w)) for D in (0, 62, 40)])
print(
    '197,360 any depth',
    solve(lambda T: tot(T, 0, 197, 360, 360, 256, '1')),
    solve(lambda T: tot(T, 0, 197, 360, 360, 256, 'tfc')),
)
for s in [(133, 256, 256, 192), (262, 392, 392, 320), (263, 392, 392, 320), (264, 392, 386, 320), (262, 400, 400, 320)]:
    print(s, [solve(lambda T: tot(T, 0, *s, w), th) for w in ('tfc', 'tfch') for th in (1, Dc('.5'))])
for t in (20, 35, 40, 42, 45, 50):
    print(t, E(P(t), P(t), P(75), P(-132), P(-256), P(25.2), show=True))
print(
    'slack',
    solve(lambda T: E(T, P(62), P(63), P(-192.3), P(-336), P(14.4), sl=(P(-160), P(29), 128))),
    solve(lambda T: E(T, P(62), P(63), P(-192.3), P(-336), P(29) + 2048)),
    solve(lambda T: E(T, P(62), P(63), P(-193), P(-352), P(25.5) + 2048)),
    [(n, solve(lambda T: E(T, P(62), P(63), P(-192.3), P(-n), P(29) + 2048))) for n in (350, 351, 352)],
)
