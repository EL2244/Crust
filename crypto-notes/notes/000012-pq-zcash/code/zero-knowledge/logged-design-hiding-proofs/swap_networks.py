# Rows, size and calls of the pile proof on one-row switches; then routing of random permutations. Seconds are from
# assumed unit costs.
import random
from math import ceil, log2

random.seed(1)
W = lambda N: sum(ceil(log2(i)) for i in range(1, N + 1))  # switches of an arbitrary-size Waksman network
B = lambda N: (1 << ceil(log2(N))) // 2 * (2 * ceil(log2(N)) - 1)  # full Benes on the next power of two


def P(n, lift, seam, net=B):
    r = n * (16 + 12 + 4 * lift + 16 + 5.7 + 17 * lift + seam * 19.8) + net(2 * n) * (1 + seam) + net(max(n, 2)) + 20
    g = r / 64
    return (
        round(r),
        round(92.5 + 0.0836 * g),
        round(40 * ceil((144 + 2 * g) / 136) + 905 - 21 + g / 33),
        round(0.115 + g * 0.000275, 2),
        62 + 60 * 6 + 6,
    )


print('n: rows, KB, Check calls, modelled s, stub B')
for n in (16, 32, 64, 128, 256, 512, 910, 1024):
    print(n, 'Benes', P(n, 0, 0), 'Waksman', P(n, 0, 0, W)[:2], '| lift', P(n, 1, 0)[:3], '| seam', P(n, 0, 1)[:3])


# looping algorithm, tested on random permutations
def route(p):
    n = len(p)
    if n == 2:
        return [p[0]]
    inv = [0] * n
    for i, x in enumerate(p):
        inv[x] = i
    s = [None] * n
    for i in range(0, n, 2):
        j = i
        while s[j] is None:
            s[j] = 0
            k = inv[p[j] ^ 1]
            s[k] = 1
            j = k ^ 1
    h = [[0] * (n // 2), [0] * (n // 2)]
    o = [0] * (n // 2)
    for i in range(n):
        h[s[i]][i // 2] = p[i] // 2
        if s[i] == 0:
            o[p[i] // 2] = p[i] & 1
    return [[s[2 * i] for i in range(n // 2)], route(h[0]), route(h[1]), o]


def run(c, x):
    sw = lambda b, u, v: (u ^ (u ^ v) * b, v ^ (u ^ v) * b)
    if len(x) == 2:
        return list(sw(c[0], *x))
    a = [sw(b, x[2 * i], x[2 * i + 1]) for i, b in enumerate(c[0])]
    u, v = run(c[1], [t[0] for t in a]), run(c[2], [t[1] for t in a])
    return [z for i, b in enumerate(c[3]) for z in sw(b, u[i], v[i])]


ok = 0
for n in (2, 4, 8, 64, 2048):
    for _ in range(20):
        p = list(range(n))
        random.shuffle(p)
        x = [random.getrandbits(512) for _ in p]
        y = run(route(p), x)
        ok += all(y[p[i]] == x[i] for i in range(n))
print('routed', ok, 'of 100')
