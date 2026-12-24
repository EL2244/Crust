# Ring members that each send a certified reply ('word' below) per slot. Toy random oracle with call log. Ideal
# many-time keys are modelled by a small hash tree (depth D, Lamport nodes).
import hashlib, random, itertools

n = 24  # bits of a name (toy); Naor strings 3n
D = 8


class O:
    def __init__(s):
        s.log = None

    def __call__(s, bits, *a):
        k = repr(a)
        if s.log is not None:
            s.log.add(k)
        return int.from_bytes(hashlib.shake_128(k.encode()).digest(bits // 8 + 1), 'big') >> 8 + 0 & ((1 << bits) - 1)


f = O()


def bits(x, l):
    return [(x >> i) & 1 for i in range(l)]


# Lamport one-time node keyed by (sk,addr): signs an n-bit digest
def okey(sk, ad):
    P = f(n, 'P', sk, ad)
    xs = [[f(n, 'x', sk, ad, i, b) for b in (0, 1)] for i in range(n)]
    ys = [[f(n, 'y', P, i, b, xs[i][b]) for b in (0, 1)] for i in range(n)]
    return P, xs, ys, f(n, 'pk', P, tuple(map(tuple, ys)))


def osign(sk, ad, msg):
    P, xs, ys, pk = okey(sk, ad)
    d = bits(f(n, 'd', P, msg), n)
    return (P, [xs[i][d[i]] for i in range(n)], [ys[i][1 - d[i]] for i in range(n)])


def over(sig, msg):
    P, op, ot = sig
    d = bits(f(n, 'd', P, msg), n)
    ys = []
    for i in range(n):
        y = f(n, 'y', P, i, d[i], op[i])
        ys.append((y, ot[i]) if d[i] == 0 else (ot[i], y))
    return f(n, 'pk', P, tuple(ys))


# node signs its two children; leaf node signs msg (a function of leaf for certificates)
def tsign(sk, tag, leaf, msg):
    path = bits(leaf, D)
    out = []
    for l in range(D):
        ad = (tag, tuple(path[:l]))
        ch = tuple(okey(sk, (tag, tuple(path[:l]) + (b,)))[3] for b in (0, 1))
        out.append((ch, osign(sk, ad, ch)))
    out.append((None, osign(sk, (tag, tuple(path)), msg)))
    return out


def tver(root, leaf, msg, sig):
    path = bits(leaf, D)
    cur = root
    for l in range(D):
        ch, s = sig[l]
        if over(s, ch) != cur:
            return False
        cur = ch[path[l]]
    return over(sig[D][1], msg) == cur


G = lambda s: f(3 * n, 'G', s)


class Acct:
    def __init__(s, R):
        s.sk = R.getrandbits(128)
        s.hk = R.getrandbits(128)
        f.log = set()
        s.pk = okey(s.sk, ('c', ()))[3]
        s.G = f.log
        f.log = None  # the whole prefix of the device

    def word(s, t):  # later device word, function of (sk,t)
        kd = okey(s.sk, ('k', t))[3]
        Y = f(n, 'h', kd) ^ f(n, 'pad', s.hk, t)
        return Y, tsign(s.sk, 'c', t, (t, Y))

    def plan(s, ring, u, t, R):  # reads no device word after founding
        com = []
        w = []
        for j in range(len(ring)):
            row = []
            wr = []
            if j == u:
                rho = R.getrandbits(128)
                pad = bits(f(n, 'pad', s.hk, t), n)
                for l in range(n):
                    r = f(3 * n, 'r', rho, l)
                    z = R.getrandbits(64)
                    row.append((r, G(z) ^ (r if pad[l] else 0)))
                    wr.append((z, z))
            else:
                for l in range(n):
                    z0, z1 = R.getrandbits(64), R.getrandbits(64)
                    row.append((G(z0) ^ G(z1), G(z0)))
                    wr.append((z0, z1))
            com.append(row)
            w.append(wr)
        return (tuple(ring), t, com), w

    def tail(s, x, w, m, words):
        ring, t, com = x
        kd = okey(s.sk, ('k', t))[3]
        sig = osign(s.sk, ('k', t), m)  # one message a slot
        op = [[w[j][l][b] for l, b in enumerate(bits(words[j][0] ^ f(n, 'h', kd), n))] for j in range(len(ring))]
        return kd, sig, words, op


def V(x, m, s):
    ring, t, com = x
    kd, sig, words, op = s
    if over(sig, m) != kd:
        return False
    h = f(n, 'h', kd)
    for j, pk in enumerate(ring):
        Y, c = words[j]
        if not tver(pk, t, (t, Y), c):
            return False
        for l, b in enumerate(bits(Y ^ h, n)):
            r, cm = com[j][l]
            if G(op[j][l]) ^ (r if b else 0) != cm:
                return False
    return True


R = random.Random(1)
k = 2
S = 2**D
A = [Acct(R) for _ in range(k)]
ring = [a.pk for a in A]
plans = {(u, t): A[u].plan(ring, u, t, R) for u in range(k) for t in range(S)}  # ALL proofs first
cells = {}
for t in range(S):
    words = [a.word(t) for a in A]
    for u in range(k):
        x, w = plans[u, t]
        s = A[u].tail(x, w, ('m', u, t), words)
        f.log = set()
        assert V(x, ('m', u, t), s)
        cells[u, t] = f.log
        f.log = None
Q = max(len(a.G) for a in A)
v = max(map(len, cells.values()))
r = min(len(cells[u, t] & A[u].G) for u in range(k) for t in range(S))
for t1, t2 in itertools.permutations(range(S), 2):
    a = [len(cells[u, t1] & cells[u, t2]) for u in range(k)]
    b = [len(cells[u, t1] & cells[1 - u, t2]) for u in range(k)]
    assert set(a) == set(b) and len(set(a)) == 1
print(
    'uses per account',
    S,
    'Q',
    Q,
    'v',
    v,
    'r',
    r,
    'overlaps of same and cross pairs at slots t1 != t2 are equal for all',
    S * (S - 1),
    'pairs',
)
print(
    'the rate bound reads same-cross >= r^2/Q - v/(N-1) =',
    round(r * r / Q, 2),
    '- v/(N-1); positive once N >',
    int(v * Q / r / r) + 1,
    '; v grows as log N only',
)
# a host key at place u fails (binding place)
x, w = plans[0, 3]
words = [a.word(3) for a in A]
ev = Acct(R)
s = ev.tail(x, w, 'steal', words)
print('host-made key accepted?', V(x, 'steal', s))
N = S
same = sum(len(cells[u, a] & cells[u, b]) for u in range(2) for a, b in itertools.permutations(range(N), 2)) / (
    2 * N * (N - 1)
)
cross = sum(len(cells[0, a] & cells[1, b]) for a in range(N) for b in range(N)) / N / N
print(
    'mean same - cross',
    round(same - cross, 3),
    '; rate bound of Theorem 6(a), which does not apply as tails read other devices',
    round(r * r / Q - v / (N - 1), 3),
    '; v*eps at eps=1/N',
    round(v / N, 3),
)
