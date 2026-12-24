# retune.py levels.out : best bits at the points under the plain form (degree R + nu, fold (n/j + D + 2)/q + eta, Theta
# = a + R j - 1) and under the sharp form (degree R + nu - 1), a, j, D retuned; floats
import re, sys
from math import log2, sqrt, floor, ceil

n = 0
out = []
for s in open(sys.argv[1]):
    m = re.match(r'n(\d+) .*lk\[(.*?)\]', s)
    if m:
        n = int(m[1])
        lk = [*map(int, m[2].split(','))]
    m = re.match(r' +L(\d) R(\d) N(\d+) k(\d+) t(\d+) g(\d+),(\d+) a', s)
    if not m:
        continue
    l, R, N, k, t, gq, gf = map(int, m.groups())
    gf -= 4
    nu = lk[l] + 4
    best = {0: N, 1: N}
    a0 = int(sqrt(N * (k - 1))) + 1
    for e in range(0, 400):
        a = a0 + int(1.03**e)
        J = N * (a - k + 1) // (a * a - N * (k - 1))
        for D in range(8, 2**gf // 2, max(1, 2**gf // 512)):
            Y = (
                lambda d: 2**gf
                - D
                - 2
                - sum(2 ** ((3 * log2(J / D) + (R + 3) * log2(d) - 128 * R) / i + 128) for i in range(1, R + 1))
            )
            y = Y(R + nu)
            if y >= 2:
                best[0] = min(best[0], a + R * ceil(N / y) - 1)
            y = Y(R + nu - 1)
            if y < 2:
                continue
            j = max(0, ceil((N - a + 1) / floor(y)) - 1)
            best[1] = min(best[1], a + (R - 1) * j - 1)
    f = lambda T, t: -log2(2 ** (t * log2(T / N) + 128) + 1) + 128 + gq
    out.append((f(best[0], t), f(best[1], t), f(best[1], t - 1), n, l))
for x in sorted(out)[:4]:
    print('plain form %.3f  sharp form retuned %.3f  (t-1: %.3f) format %d level %d' % x)
print(
    'levels',
    len(out),
    'below 132 in plain form',
    sum(x[0] < 132 for x in out),
    't-1 passes in sharp form',
    [(x[3], x[4]) for x in out if x[2] >= 132],
)
