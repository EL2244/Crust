# Coset leaf over GF(8): exact mean of chi^2(h(u+Ts,s) || h(y)) over all Hankel keys T and all u in K^2,
# against the bound (|Sigma|-1)/|V|; also the mean over T of the worst u, and the value at T = 0.
import itertools, random
from collections import Counter


def mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1:
            r ^= a << i
    for i in (4, 3):
        if r >> i & 1:
            r ^= 0b1011 << (i - 3)
    return r


M = [[mul(a, b) for b in range(8)] for a in range(8)]
A = list(itertools.product(range(8), repeat=2))


def run(sigma, l, name):
    V = [(a, b) for a in range(8) for b in range(1 << (l - 3))]
    m = (1 << sigma) - 1
    rnd = random.Random(1)
    f = {
        'random': lambda u, s: rnd.randrange(m + 1),
        'project': lambda u, s: u[0] & m,
        'linear': lambda u, s: (u[0] ^ u[1] ^ s[0]) & m,
        'product': lambda u, s: M[u[0]][u[1]] & m,
        'zero test': lambda u, s: (u[0] == 0) + 2 * (u[1] == s[1]),
    }[name]
    h = {(u, s): f(u, s) for u in A for s in V}
    P = {z: c / len(h) for z, c in Counter(h.values()).items()}
    mean = worst = 0
    for t in itertools.product(range(8), repeat=3):
        T = [(s, M[t[0]][s[0]] ^ M[t[1]][s[1]], M[t[1]][s[0]] ^ M[t[2]][s[1]]) for s in V]
        c = []
        for u in A:
            Q = Counter(h[(u[0] ^ a, u[1] ^ b), s] for s, a, b in T)
            c.append(sum((Q[z] / len(V) - p) ** 2 / p for z, p in P.items()))
        mean += sum(c) / 64 / 512
        worst += max(c) / 512
        if not any(t):
            plain = sum(c) / 64
    b = (len(P) - 1) / len(V)
    assert mean <= b + 1e-12
    print(
        f'sigma {sigma} l {l} {name:9} mean {mean:.4f} bound {b:.4f} ratio {mean/b:.3f} worst u {worst:.4f} ratio {worst/b:.2f} T=0 {plain:.3f}'
    )


for sigma in (2, 3):
    for l in (6, 5):
        # the zero test has two bits
        for name in ('random', 'project', 'linear', 'product') + ('zero test',) * (sigma == 2):
            run(sigma, l, name)
