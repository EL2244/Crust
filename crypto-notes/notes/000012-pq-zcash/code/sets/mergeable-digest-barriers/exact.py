# 60-digit evaluation of the bounds at the tuned parameters, and the birthday search for sums of few terms
from mpmath import mp, mpf, binomial, log, e, exp, ceil

mp.dps = 60


def th(B, r, d):
    B, r, d = map(mpf, (B, r, d))
    a = 1 / r + d
    a0 = B ** (a - 1)
    k = (1 - a0**r) / (1 - a0)
    x = k * (a * (B - 1) - B**a + 1) / (B ** (r * a) - 1 - r * a * (B - 1))
    return x / (1 + x)


def e1(n, t, B, l):
    t = mpf(t)
    s = mpf(0)
    p = (1 - t) ** n
    for m in range(n + 1):
        s += p * min(1, mpf(2) ** l / mpf(B) ** m)
        p = p * (n - m) / (m + 1) * t / (1 - t)
    return s


def cost_disjoint(n, N, l, B, r, d, t, q=0):
    assert mpf(t) <= th(B, r, d), th(B, r, d)
    d = mpf(d)
    N0 = n * B * q
    g = 1 - e1(n, t, B, l)
    h = g / (1 + d)
    x = g * d / 50
    M2 = ceil(d / e * (N / h) ** (1 / d))
    M1 = ceil((N0 + N) / (e * x))
    tt = x / (2 * N)
    T = (M1 + M2 + 1) * N + (N0 + N) / (tt * x) + (N0 + 2 * N if q else 0)
    p = g - ((N0 + N) / (e * M1) + N0 / (e * M2) + 2 * N * tt + x + N * (d / (e * M2)) ** d)
    f = 4 * n if q else 1
    return [float(v) for v in (th(B, r, d), log(T, 2), p, log(f * T / p, 2))]


# the table of longest states, at the parameters that bounds.py finds; the last value must be below lambda
import ast, os

for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bounds.out')):
    if ln.startswith('disjoint sets, longest state'):
        lam, lN, t = ln.split(None, 4)[4].split(None, 2)
        l, _, B, r, d, th_ = ast.literal_eval(t)[:6]
        z = cost_disjoint(8190, 2 ** int(lN), l, B, str(r), str(d), str(th_))
        assert z[3] < int(lam)
        print('longest state', lam, lN, l, z)
# a 32-byte state at N = 2^14, and a 32-byte sum of 4,095 terms by the first bound of Theorem 5
N = 2**14
d = mpf('0.57')
assert mpf('0.0346') <= th(2, '3.4', d)
M2 = ceil(d / e * (2 * N) ** (1 / d))
T = (37 * N + M2 + 1) * N + mpf(N) * 200 * N * 100
print(
    '32-byte state',
    float(log(T, 2)),
    float(1 - 1 / (37 * e) - mpf('0.02') - N * (d / (e * M2)) ** d - e1(8190, '0.0346', 2, 256)),
)


def e2(n, t, B, l):
    t = mpf(t)
    s = mpf(0)
    p = (1 - t) ** n
    for m in range(n + 1):
        if m == 0 or p < mpf(10) ** -20:
            s += p
        else:
            w = mpf(B) ** -m
            tail = mpf(0)
            a = mpf(0)
            for j in range(m, 0, -1):
                tail += w
                a += min(1, 2**l * tail)
                w = w * j / (m - j + 1) * (B - 1)
            s += p * a / m
        p = p * (n - m) / (m + 1) * t / (1 - t)
    return s


n, N, B, d = 4095, 2**13, 32, mpf('0.341')
assert mpf('0.0462') <= th(B, '1.9', d)
N0 = n * B * 256
M2 = ceil(d / e * (10 * N) ** (1 / d))
T = (37 * (N0 + N) + M2 + 1) * N + mpf(N0 + N) * 20000 * N + N0 + 2 * N
print(
    '32-byte sum',
    float(log(T, 2)),
    float((1 - 1 / (37 * e) - N0 / (e * M2) - mpf('0.02') - N * (d / (e * M2)) ** d - e2(n, '0.0462', B, 256)) / 2),
)
for a in [
    (5, 10, 85, 2**45, '1.14', '0.0565', '0.1157'),
    (16, 32, 131, 2**27, '1.19', '0.061', '0.2178'),
    (48, 96, 256, 2**20, '1.23', '0.067', '0.2655'),
    (186, 186 * 256, 256, 192, '1.49', '0.1615', '0.1848'),
    (639, 639 * 65536, 256, 12, '1.88', '0.2865', '0.1178'),
    (4095, 8190, 7899, 801, '1.4', '0.1301', '0.2095'),
    (86, 172, 384, 2**17, '1.26', '0.074', '0.2729'),
    (94, 94 * 16, 256, 8192, '1.33', '0.109', '0.2041'),
    (345, 345 * 4096, 256, 48, '1.65', '0.2225', '0.1352'),
]:
    print(a, cost_disjoint(*a, q=256))


def cost_oneshot(n, q, s):
    qv = (n + 1) * q
    z = n * q + qv
    g = 1 - mpf(q // (s + 1)) / n
    K = sum(binomial(q, i) for i in range(s + 1))
    xi = g / 6
    Kp = ceil(K / xi * log(1 / xi))
    M = ceil(3 * (q + Kp * (q + qv)) / (e * g))
    ze = g / 1000
    t = g / (2000 * (n + 1) * z)
    T = (n + 1 + 2 * M) * q + 2 * q / (t * ze) + Kp * (q + qv)
    su = (g - 2 * n * z * t - (q + Kp * (q + qv)) / (e * M) - 2 * xi - ze) / 2 - z * t
    return float(log(2 * T / su, 2)), float(su)


for a in [(1, 104, 104), (3, 110, 36), (4, 123, 30), (15, 254, 16), (63, 731, 11), (511, 3935, 7), (4094, 23020, 5)]:
    print(a, cost_oneshot(*a))
# birthday search: longest broken sum of n terms
for n in (4, 5, 16, 47, 48, 128):
    best = 0
    for l in range(1, 400):
        R = ceil(2 ** (mpf(l) / 2 + 1)) + 1
        B = ceil(2 ** (mpf(l + 3) / n))
        pc = 1 - exp(-R * (R - 1) / 2 ** (l + 1)) - R * R / (2 * B**n)
        T = R * 2 * n + n * B * 256
        PA = pc * 2 / (n * B)
        if log(T / (PA / 4), 2) < 128:
            best = (l, float(pc))
    print('birthday', n, best)
for k in (4, 5):
    l = k * mpf('115.9') - log(mp.factorial(k), 2)
    print('query-free sum', k, float(l), float(l / 8))
C = binomial(133, 66)
for T in (1, 2**128):
    Tp = T + 4096 * 201 + 1
    print(
        'two-message opening, balance bound over T/2^128:',
        float(((T + 1) / C + mpf(Tp) ** 2 / 2**257) / (mpf(T) / 2**128)),
    )
