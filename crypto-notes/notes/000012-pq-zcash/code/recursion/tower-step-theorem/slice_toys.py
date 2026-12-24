# toys: coupling of slice world and ideal cipher (exact enumeration), look-up step (operator norm), fingerprint product
# (exhaustive coins)
import itertools, numpy as np, random
from fractions import Fraction as Fr
from collections import defaultdict


def coupling(N, V):
    # exact law of (g, marks, f, E0, E)
    lawE = defaultdict(Fr)
    lawf = defaultdict(Fr)
    diff = defaultdict(Fr)
    perms = list(itertools.permutations(range(N)))
    inj = list(itertools.permutations(range(N), V))
    for g in inj:
        fs = [((), Fr(1))]
        for i in range(V):
            nf = []
            for f, w in fs:
                nf.append((f + (g[i],), w * (1 - Fr(i, N))))
                for j in range(i):
                    nf.append((f + (g[j],), w * Fr(1, N)))
            fs = nf
        gi = {y: i for i, y in enumerate(g)}
        for E0 in perms:
            E = list(g)
            for x in range(V, N):
                s = E0[x]
                while s in gi:
                    s = E0[gi[s]]
                E.append(s)
            E = tuple(E)
            assert len(set(E)) == N
            E0i = {y: x for x, y in enumerate(E0)}
            Ei = {y: x for x, y in enumerate(E)}
            for f, w in fs:
                w = w / len(inj) / len(perms)
                lawE[E] += w
                lawf[(f, E0)] += w
                for x in range(N):
                    if (f[x] if x < V else E0[x]) != E[x]:
                        diff[(E, '+', x)] += w
                for y in range(N):
                    b = f.index(y) if y in f else E0i[y]
                    if b != Ei[y]:
                        diff[(E, '-', y)] += w
    assert len(set(lawE.values())) == 1 and len(lawE) == len(perms)
    assert len(set(lawf.values())) == 1 and len(lawf) == N**V * len(perms)
    return max(v / lawE[k[0]] for k, v in diff.items()), Fr(V, N)


for N, V in ((4, 2), (4, 3), (5, 2), (5, 3)):
    print('coupling', N, V, 'max point chance', *coupling(N, V))


def lookup(N, V):
    # cell cut to span{y, rest uniform, bot}; S is 1 on the rest
    a = np.array([1 / np.sqrt(N), np.sqrt((N - 1) / N), -1.0])
    S3 = np.eye(3) - np.outer(a, a)
    SS = np.array([[1.0]])
    for _ in range(V):
        SS = np.kron(SS, S3)
    lab = np.array([min([i for i, c in enumerate(t) if c == 0] + [V]) for t in itertools.product(range(3), repeat=V)])
    best = 0
    for sg in itertools.product((1, -1), repeat=V):
        I = np.diag(np.array(list(sg) + [1])[lab].astype(float))
        best = max(best, np.linalg.norm(SS @ I @ SS - I, 2))
    # orthogonal answers: I xors the label into a register; worst case over characters is covered by signs
    return best


for N, V in ((64, 1), (256, 2), (1024, 4), (4096, 6), (2**16, 6)):
    x = lookup(N, V)
    print('look-up', N, V, 'norm^2/nu %.2f (bound 32)' % (x * x * N / V))


# fingerprint over GF(2^4): exhaustive coins, random slot tables
def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a & 16:
            a ^= 0x13
    return r


M = [[mul(a, b) for b in range(16)] for a in range(16)]
random.seed(1)
worst = 0
eq = 0
for _ in range(4000):
    N = 4
    sl = [(random.randrange(3), random.randrange(3)) for _ in range(N)]
    bits = [random.randrange(2) for _ in range(N)]
    n = random.randint(1, N)
    li = [random.choice([(a, b) for a in range(3) for b in range(3) if a or b]) for _ in range(n)]
    c = 0
    for g in range(16):
        for de in range(16):
            l = 1
            for (lo, hi), b in zip(sl, bits):
                l = M[l][g ^ (lo ^ M[de][hi] if b else 0)]
            r = 1
            for lo, hi in li:
                r = M[r][g ^ lo ^ M[de][hi]]
            for _ in range(N - n):
                r = M[r][g]
            c += l == r
    same = sorted(li) == sorted(x for x, b in zip(sl, bits) if b and x != (0, 0))
    if same:
        assert c == 256
        eq += 1
    else:
        worst = max(worst, c / 256)
print('fingerprint equal', eq, 'worst false', worst, 'bound', 4 / 16)
# controls: zero item listed free; non-bit b scales
print(
    'control zero item',
    all(M[g][g ^ 1] == M[g ^ 0][g ^ 1] for g in range(16)),
    'non-bit',
    all((g ^ M[2][1 ^ M[de][1]]) == (g ^ 2 ^ M[de][2]) for g in range(16) for de in range(16)),
)
