# closed form by numerical integration (no sampling): share of payments that do not fit under half steps
import math
from math import erf, log, exp, sqrt

E = 32768 * 75.0


def gam(a, x):
    if x <= 0:
        return 0.0
    s = t = 1 / a
    n = 0
    while t > 1e-17 * s:
        n += 1
        t *= x / (a + n)
        s += t
    return s * exp(-x + a * log(x) - math.lgamma(a))


def cdf(l, t, Y):
    if t <= 0:
        return 0.0
    t = min(t, Y)
    F = {
        'LN': lambda t: 0.5 * (1 + erf((log(t / 600) - 3.0) / 3.61 / sqrt(2))),
        'LG': lambda t: gam(19.28, 1.61 * log(t)) if t > 1 else 0.0,
        'PA': lambda t: 1 - (1 + t / 600) ** -0.172,
        'LU': lambda t: max(0, log(t / 14400)),
    }[l]
    return F(t) / F(Y)


def sh(l, e, K, M=400):
    Y = e * E
    fr = co = wo = f3 = 0
    for j in range(M):
        u = (j + 0.5) / M
        z = cdf(l, (1 - u) * E, Y)
        o = 1 - cdf(l, (K + 1 - u) * E, Y) if e > K else 0.0
        m = 1 - z - o
        fr += o * o + 2 * o * m
        co += o
        wo += o + min(o, m)
        # three real inputs at n=3 (best placement): misfit iff no input can sit alone with the other two fitting
        f3 += o**3 + 3 * o * o * m
    return [100 * x / M for x in (fr, co, wo, f3)]


print('two-input payments, %: free, common, worst coupling; (3 inputs n=3 free)  -- halve for the 1-or-2 mix')
for K, e1 in ((64, 128), (128, 256), (256, 512), (512, 1022)):
    for l in ('LN', 'LG', 'PA', 'LU'):
        end = sh(l, e1, K)
        st = max(1, K // 32)
        es = range(K + 1, e1 + 1, st)
        ms = [sh(l, e, K, 60) for e in es]
        mean = [sum(x[i] for x in ms) / len(ms) for i in range(4)]
        print(
            K,
            l,
            'end',
            [round(x, 2) for x in end],
            'mix',
            [round(x / 2, 3) for x in end[:3]],
            'mean mix',
            [round(x / 2, 3) for x in mean[:3]],
        )
# proof bytes by K: half steps (w), full steps (t; rounded at K = 512); uploads in KB
w = {64: 109932, 128: 125900, 256: 157836, 512: 221708}
t = {128: 124620, 256: 155276, 512: 216600}
print({k: round(v / 1e3 + 31.2, 1) for k, v in w.items()}, {k: round(v / 1e3 + 31.2, 1) for k, v in t.items()})
r = (t[512] - t[128]) / 384
print(
    'B a step',
    r,
    'full steps K64',
    round((t[128] - 64 * r) / 1e3 + 31.2, 1),
    'K1022',
    round((t[512] + 510 * r) / 1e3 + 31.2, 1),
    'K192',
    round((t[128] + 64 * r) / 1e3 + 31.2, 1),
    'K384',
    round((t[256] + 128 * r) / 1e3 + 31.2, 1),
)
for K, g0 in ((64, 195), (128, 377), (256, 741), (512, 1469), (1022, 13 + 2044 * 1.422)):
    for lab, g in (
        ('h19', g0),
        ('h20', g0 + 2 * K / 16),
        ('h20+1/64', g0 + 2 * K / 16 + 2 * K / 64 + 1),
        ('h20+2/64', g0 + 2 * K / 16 + 4 * K / 64 + 1),
    ):
        c = math.ceil((144 + 2 * g) / 136)
        ck = 40 * c + 905 + 0.09 * K + 357
        print(
            K,
            lab,
            round(g),
            'cols',
            c,
            'slack groups',
            round((136 * c - 144) / 2 - g, 1),
            'Check',
            round(ck),
            'j',
            math.ceil(ck / 64),
        )
