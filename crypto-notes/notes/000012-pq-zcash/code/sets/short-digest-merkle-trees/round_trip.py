# Bit-level round trip: commit, open q points, decode from the wire, recompute the cap. SHAKE256 as oracle.
import hashlib, random, math, bisect

n0, h, f, q = 5, 12, 3, 4
sig = [230 - j for j in range(h + 1)]
c = [3] * 6 + [2] * 6 + [1]
b = [4, 4, 3, 2] + [0] * 9


def Ev(j, z):
    x = 0
    for i in range(c[j]):
        x ^= int.from_bytes(hashlib.shake_256(b'salt' + bytes([j, i]) + z).digest(32), 'big')
    x >>= 256 - b[j] - sig[j]
    return (x >> sig[j]) == 0, x & ((1 << sig[j]) - 1)


E = lambda L, R, nu: L.to_bytes(32, 'big') + R.to_bytes(32, 'big') + nu.to_bytes(8, 'big')
blk = lambda j: n0 * 2**j >> (f if j > h - f else 0)
kap = lambda j: sig[j] - math.ceil(math.log2(blk(j)) + 1e-9)
rice = lambda g, k: '1' * (g >> k) + '0' + (format(g & ((1 << k) - 1), '0%db' % k) if k else '')
pts = [x.to_bytes(4, 'big') + hashlib.sha256(b'%d' % x).digest() for x in range(n0 * 2**h)]
cur = [Ev(h, z)[1] for z in pts]
up = [None] * (h + 1)
for j in range(h, 0, -1):
    up[j] = {}
    nx = []
    for s in range(0, len(cur), blk(j)):
        a = sorted(cur[s : s + blk(j)])
        for L, R in zip(a[::2], a[1::2]):
            nu = 0
            while not (r := Ev(j - 1, E(L, R, nu)))[0]:
                nu += 1
            up[j][L] = (R, nu, r[1])
            up[j][R] = (L, nu, r[1])
            nx.append(r[1])
    cur = nx
cap = sorted(cur)
ex = []
nb = []


def prove(X):
    A = sorted(Ev(h, pts[x])[1] for x in X)
    w = ''
    mg = []
    for j in range(h, 0, -1):
        B = []
        for i, d in enumerate(A):
            s, nu, p = up[j][d]
            if s in A:
                if s < d:
                    continue
                mg.append(format(j, '06b') + format(i * q + A.index(s), '05b'))
            else:
                t = str(int(s > d)) + rice(abs(s - d), kap(j))
                w += t
                ex.append(len(t) - sig[j] + math.log2(blk(j)))
            if b[j - 1]:
                t = rice(nu, b[j - 1] - 1)
                w += t
                nb.append(len(t) - b[j - 1])
            B.append(p)
        A = sorted(B)
    return format(len(mg), '03b') + ''.join(mg) + w + ''.join(format(d, '0%db' % sig[0]) for d in cap if d not in A)


def verify(P, w, places=True):
    if set(w) - {'0', '1'}:
        return None
    p = [0]

    def rd(k):
        p[0] += k
        return int(w[p[0] - k : p[0]] or '0', 2)

    def ur(k):
        u = 0
        while rd(1):
            u += 1
            if u > 255:
                raise ValueError('quotient')
        return u << k | rd(k)

    mg, seen = {}, set()
    for _ in range(rd(3)):
        j = rd(6)
        i, k = divmod(rd(5), q)
        # a place names two computed digests, and no digest is in two places
        if places and (not 1 <= j <= h or i >= k or {(j, i), (j, k)} & seen):
            return None
        seen |= {(j, i), (j, k)}
        mg[j, i] = k
    A = sorted(Ev(h, z)[1] for z in P)
    for j in range(h, 0, -1):
        B = []
        skip = {k for (l, i), k in mg.items() if l == j}
        if places and max(skip, default=0) >= max(len(A), 1):
            return None
        for i, d in enumerate(A):
            if i in skip:
                continue
            if (j, i) in mg:
                s = A[mg[j, i]]
            else:
                sg = rd(1)
                g = ur(kap(j))
                s = d + g if sg else d - g
            if not 0 <= s < 1 << sig[j]:
                return None
            ok, y = Ev(j - 1, E(min(d, s), max(d, s), ur(b[j - 1] - 1) if b[j - 1] else 0))
            if not ok:
                return None
            B.append(y)
        A = sorted(B)
    A += [rd(sig[0]) for _ in range(n0 - len(A))]
    return sorted(A) if p[0] == len(w) else None


random.seed(1)
bad = 0
for _ in range(3000):
    X = random.sample(range(len(pts)), q)
    w = prove(X)
    assert verify([pts[x] for x in X], w) == cap
    i = random.randrange(len(w))
    w2 = w[:i] + '10'[int(w[i])] + w[i + 1 :]
    try:
        bad += verify([pts[x] for x in X], w2) == cap
    except ValueError:
        pass
print(
    '3000 round trips ok; bit-flipped proofs accepted',
    bad,
    'gap overhead %.3f (bound 2.474) nonce overhead %.3f (bound 1.542)' % (sum(ex) / len(ex), sum(nb) / len(nb)),
)
# A header that makes each computed digest its own sibling drops them all, and the cap is then sent whole.
w = format(q, '03b') + ''.join(format(h, '06b') + format(i * q + i, '05b') for i in range(q))
w += ''.join(format(d, '0%db' % sig[0]) for d in cap)
P = [b'not in the tree %d' % i for i in range(q)]
on, off = verify(P, w) == cap, verify(P, w, False) == cap
assert not on and off
signed = format(q, '03b') + ''.join(format(h, '06b') + format(-1 - (q - 1) * (i + 1), '05b') for i in range(q))
assert verify(P, signed + w[len(signed) :]) is None  # places with a sign are not bits
print('foreign points under a header of self-siblings: accepted', on, '; without the test of places', off)
