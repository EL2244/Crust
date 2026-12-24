# The key reader of the encrypted witness over GF(65521). The prover may hold many openings of C (collisions for free).
# Claim: Pr[accepted, reader empty, opening = first opening on an independent tape] <= 2^(-b tau).
import random

p = 65521


def run(R, b, tau, K, kind, k, slopes):
    G = {}
    log = [[] for _ in range(tau)]

    def q(i, j, v):
        if (i, j, v) not in G:
            G[i, j, v] = R.getrandbits(b)
            log[i].append((j, v))
        return G[i, j, v]

    shown = []
    val = []
    for i in range(tau):
        got = None
        order = list(range(K))
        if kind == 'shuffle':
            R.shuffle(order)
        for r in order:
            j = 1 + r if kind != 'samej' else 1
            if kind == 'junk':
                q(i, 100 + r, R.randrange(p))
            if q(i, j, (k + j * slopes[i][r]) % p) == 0:
                got = (j, r)
                break
        if got is None and kind == 'resume':  # go on honestly on the first line
            j = K + 1
            while q(i, j, (k + j * slopes[i][0]) % p):
                j += 1
            got = (j, 0)
        if got is None:
            return None
        shown.append((got[0], (k + got[0] * slopes[i][got[1]]) % p))
        val.append(got[1])
    read = any(
        j != a and (j * u - a * v) * pow(j - a, -1, p) % p == k for i, (a, u) in enumerate(shown) for j, v in log[i]
    )
    return tuple(val), read


R = random.Random(2)
worst = 0
n = 0
for b, tau in ((1, 2), (2, 2), (1, 4), (2, 3)):
    for K in (1, 2, 4, 16):
        for kind in ('order', 'shuffle', 'samej', 'junk', 'resume'):
            N = 20000
            same = dev = 0
            k = R.randrange(p)
            sl = [R.sample(range(p), K) for _ in range(tau)]
            for _ in range(N):
                h = run(R, b, tau, K, kind, k, sl)
                if h is None or h[1]:
                    continue
                t = None
                while t is None:
                    t = run(R, b, tau, K, kind, k, sl)
                if t[0] == h[0]:
                    same += 1
                else:
                    dev += 1
            e = 2.0 ** (-b * tau)
            z = (same / N - e) / (e * (1 - e) / N) ** 0.5
            worst = max(worst, z)
            n += 1
            print(
                b,
                tau,
                K,
                kind,
                'unread, listed %.4f bound %.4f; unread, caught %.4f' % (same / N, e, dev / N),
                flush=True,
            )
print('cases', n, 'largest excess in standard deviations %.2f' % worst)
