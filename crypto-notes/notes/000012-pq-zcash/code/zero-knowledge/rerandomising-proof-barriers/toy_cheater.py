import random


# The cheater on a toy scheme. An input lists q oracle values: q-1 at private points and one at a shared point.
# Rerand spot-checks one of them (there is no separate input check), then outputs the values at a few random shared
# points and the end of a hash chain. Check_out reads those again.
def mk(base):
    t = {}

    def H(p):
        if p in base:
            return base[p]
        if p not in t:
            t[p] = random.getrandbits(40)
        return t[p]

    return H


def chain(H, d, log):
    v = 0
    for i in range(d):
        p = ('c', i, v)
        log.add(p)
        v = H(p)
    return v


def prove(H, P):
    pts = [('s', random.getrandbits(60)) for _ in range(P['q'] - 1)] + [('g', random.randrange(P['S']))]
    return [(p, H(p)) for p in pts]


def rer(H, o, P, log):
    p, v = random.choice(o)
    log.add(p)
    if H(p) != v:
        return None
    g = [('g', random.randrange(P['S'])) for _ in range(P['a'])]
    log.update(g)
    return [(x, H(x)) for x in g], chain(H, P['d'], log)


def chk(H, o2, P, log):
    # verifies the copied values
    if o2 is None:
        return False
    for x, v in o2[0]:
        log.add(x)
        if H(x) != v:
            return False
    return chain(H, P['d'], log) == o2[1]


def pub(H, o, P):
    log = set()
    chk(H, rer(H, o, P, log), P, log)
    return log


def cheat(P, M, N, runs):
    G = mk({})
    J = random.randint(1, M)
    I = random.randint(1, N)
    k = {}
    for j in range(J - 1):
        H = mk(dict(k))
        o = prove(H, P)
        S = set()
        for _ in range(runs):
            S |= pub(H, o, P)
        for p in S:
            k[p] = G(p)
    H = mk(dict(k))
    o = prove(H, P)
    tau = {}
    for _ in range(I - 1):
        for p in pub(H, o, P):
            tau[p] = H(p)
    TG = lambda p: tau[p] if p in tau else G(p)
    return chk(G, rer(TG, o, P, set()), P, set())


random.seed(7)
q = 4
a = 3
d = 2
T = a + d + 1  # distinct points per public run
N = 8 * q
M = 8 * (q + T)
print(
    'q',
    q,
    'T',
    T,
    'N',
    N,
    'M',
    M,
    'bound with N-1 runs per session',
    (q + T) / M + q / N,
    'bound with 1 run',
    (q + (N - 1) * T) / M + q / N,
)
for S in (10, 30, 100, 300, 1000, 3000, 10000, 100000):
    P = dict(q=q, a=a, d=d, S=S)
    n = 1500
    one = 1 - sum(cheat(P, M, N, 1) for _ in range(n)) / n
    many = 1 - sum(cheat(P, M, N, N - 1) for _ in range(n)) / n
    print('shared points', S, 'reject: 1 run', round(one, 3), 'N-1 runs', round(many, 3), flush=True)
