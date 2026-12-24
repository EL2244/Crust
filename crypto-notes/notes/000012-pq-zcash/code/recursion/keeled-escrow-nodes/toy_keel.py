# Toy keel over GF(p). The node's proof is ideal (D is fixed when "committed"); the tree under G is real, and the
# extractor Vis list-decodes its query log by brute force.
import hashlib, random, itertools

# att: the cheat; mut: the rule switched off (pin, absorbing the data, absorbing the cap)
random.seed(1)
p = 10007
k = 3
N = 16
c = 2
t = 4
A = 8


def enc(B):
    return [sum(b * pow(x + 1, i, p) for i, b in enumerate(B)) % p for x in range(N)]


def ev(B, z):
    return sum(b * pow(z, i, p) for i, b in enumerate(B)) % p


def interp(pts):
    B = [0] * len(pts)
    for i, (x, y) in enumerate(pts):
        num = [1]
        d = 1
        for j, (u, _) in enumerate(pts):
            if j != i:
                num = [(a - u * b) % p for a, b in zip([0] + num, num + [0])]
                d = d * (x - u) % p
        s = y * pow(d, -1, p) % p
        B = [(a + s * b) % p for a, b in zip(B, num)]
    return B


class O:
    def __init__(s):
        s.log = []
        s.k = random.random()

    def __call__(s, *a):
        h = hashlib.sha256(repr((s.k, a)).encode()).hexdigest()[:16]
        s.log.append((a, h))
        return h


def tree(G, f, only=None):
    L = [[G(4, i, f[i]) if only is None or i in only else '%016x' % random.getrandbits(64) for i in range(N)]]
    for l in (3, 2):
        L.append([G(l, i, L[-1][2 * i], L[-1][2 * i + 1]) for i in range(2**l)])
    return L


def pos(h):
    r = random.Random(h)
    return [4 * j + r.randrange(4) for j in range(t)]


def vis(log, Y, z, y, pin=True):
    d = {(a[0], a[1], h): a[2:] for a, h in log if a[0] in (2, 3, 4)}
    cur = Y
    for l in (2, 3):
        cur = [x for i, h in enumerate(cur) for x in d.get((l, i, h), (None, None))]
    f = [d.get((4, i, h), (None,))[0] for i, h in enumerate(cur)]
    S = set()
    for T in itertools.combinations([i for i in range(N) if f[i] is not None], k):
        B = tuple(interp([(i + 1, f[i]) for i in T]))
        if sum(a == b for a, b in zip(enc(B), f)) >= A:
            S.add(B)
    S = sorted(b for b in S if not pin or ev(b, z) == y)
    return S[0] if S else None


def run(att, mut):
    G = O()
    rb = lambda: [random.randrange(p) for _ in range(k)]
    D = rb()
    f = enc(D)
    if att == 'two':
        D2 = rb()
        g = enc(D2)
        f = [f[i] if i % 2 else g[i] for i in range(N)]
    if att == 'far':
        f = [f[i] if i % 4 < 1 else random.randrange(p) for i in range(N)]
    if att == 'data':
        f = [random.randrange(p) for _ in range(N)]
    L = tree(G, f)
    Y = L[-1]
    coin = lambda D, Y: int(G('z', repr(D) if mut != 'data' else '', repr(Y) if mut != 'cap' else ''), 16) % p
    z = coin(D, Y)
    pre = list(G.log)
    y = ev(D, z)
    P = pos(G('p', z, y))
    # data chosen after the challenges (two positions)
    if att == 'data':
        P = P[:2]
        D = interp([(i + 1, f[i]) for i in P if i + 1 != z] + [(z, y)])
    if att == 'cap':
        Y = tree(G, f, set(P))[-1]
        pre = list(G.log)  # cap chosen after the challenges
    acc = coin(D, Y) == z and all(enc(D)[i] == f[i] for i in P)  # the verifier recomputes the challenge
    return int(acc and vis(pre, Y, z, y, mut != 'pin') != tuple(D))


for att, mut, n in (
    ('none', '', 200),
    ('two', '', 3000),
    ('two', 'pin', 3000),
    ('far', '', 20000),
    ('data', '', 300),
    ('data', 'data', 300),
    ('cap', '', 300),
    ('cap', 'cap', 300),
):
    print(att, 'without ' + mut if mut else 'all rules', 'accept&Vis wrong', sum(run(att, mut) for _ in range(n)) / n)
print('bound far', (7 / 16) ** 4, 'exact', 0.25**4)
