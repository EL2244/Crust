# Stand-alone check of the stamp tree lemmas and the fee ladder (BLAKE2s, tag in personalisation).
import hashlib, random, math, statistics as st

NB = 32


def H(tag, *a):
    return hashlib.blake2s(b''.join(a), person=tag.encode().ljust(8, b'\0'), digest_size=NB).digest()


def inp(t):
    k = t[0]
    return (
        ('leaf', t[1]) if k == 'L' else ('node', root(t[1]) + root(t[2])) if k == 'N' else ('toll', t[1] + root(t[2]))
    )


def root(t):
    return t[1] if t[0] == 'C' else H(*inp(t))


class Coll(Exception):
    pass


def same(i, j):
    if i != j:
        assert H(*i) == H(*j)
        raise Coll


def prune(t, keep, ad=''):
    k = t[0]
    if k == 'C':
        return t
    if k == 'L':
        return t if ad in keep else ('C', root(t))
    if k == 'T':
        a = prune(t[2], keep, ad + 't')
        r = ('T', t[1], a)
        return ('C', root(r)) if a[0] == 'C' else r
    a, b = prune(t[1], keep, ad + '0'), prune(t[2], keep, ad + '1')
    r = ('N', a, b)
    return ('C', root(r)) if a[0] == b[0] == 'C' else r


def occ(t, ad='', tl=()):
    k = t[0]
    if k == 'L':
        return [(ad, t[1], tl)]
    if k == 'C':
        return []
    if k == 'T':
        return occ(t[2], ad + 't', tl + (t[1],))
    return occ(t[1], ad + '0', tl) + occ(t[2], ad + '1', tl)


# marked trees for Trim: ('K',side,A,B) is a Node that keeps only one side
def up(q):
    k = q[0]
    return q if k in 'LC' else ('T', q[1], up(q[2])) if k == 'T' else ('N', up(q[-2]), up(q[-1]))


def dn(q):
    k = q[0]
    return (
        q
        if k in 'LC'
        else ('T', q[1], dn(q[2])) if k == 'T' else ('N', dn(q[1]), dn(q[2])) if k == 'N' else dn(q[2 + q[1]])
    )


def untrim(q, P):  # P: path opening with root(P)=root(dn q); returns path opening with root(up q)
    k = q[0]
    if k == 'C':
        return P
    if k == 'K':
        r = untrim(q[2 + q[1]], P)
        o = ('C', root(up(q[3 - q[1]])))
        return ('N', r, o) if q[1] == 0 else ('N', o, r)
    same(inp(dn(q)), inp(P))
    if k == 'L':
        return P
    if k == 'T':
        return ('T', q[1], untrim(q[2], P[2]))
    return (
        ('N', untrim(q[1], P[1]), ('C', root(up(q[2]))))
        if P[2][0] == 'C'
        else ('N', ('C', root(up(q[1]))), untrim(q[2], P[2]))
    )


def trace(lines, P):
    i = len(lines) - 1
    while True:
        g, r = lines[i]
        assert root(P) == g and len(occ(P)) == 1
        if r[0] == 'use':
            return r[1], P
        if r[0] == 'join':
            same(('node', lines[r[1]][0] + lines[r[2]][0]), inp(P))
            s = 0 if P[2][0] == 'C' else 1
            P = P[1 + s]
            i = r[1 + s]
        elif r[0] == 'toll':
            same(('toll', r[1] + lines[r[2]][0]), inp(P))
            P = P[2]
            i = r[2]
        else:
            P = untrim(r[1], P)
            i = r[2]


R = random.Random(1)
rb = lambda n: bytes(R.getrandbits(8) for _ in range(n))


def mark(t):  # random marking + cutting of a full tree; returns (marked pruned, trimmed full)
    k = t[0]
    u = R.random()
    if u < 0.2 or k == 'L':
        return (('C', root(t)) if u < 0.6 else t), t
    if k == 'T':
        a, b = mark(t[2])
        return ('T', t[1], a), ('T', t[1], b)
    (a, a2), (b, b2) = mark(t[1]), mark(t[2])
    if u < 0.55:
        s = R.getrandbits(1)
        return ('K', s, a, b), (a2, b2)[s]
    return ('N', a, b), ('N', a2, b2)


def stamp(l):
    if l == 0:
        x = rb(8)
        t = ('L', x)
        return dict(l=0, t=t, x=x)
    ch = [stamp(R.randrange(l)) for _ in range(R.randint(1, 3))]
    L = [(root(c['t']), ('use', i)) for i, c in enumerate(ch)]
    F = [c['t'] for c in ch]
    for _ in range(R.randint(1, 6)):
        u = R.random()
        a = R.randrange(len(L))
        b = R.randrange(len(L))
        if u < 0.5:
            t = ('N', F[a], F[b])
            r = ('join', a, b)
        elif u < 0.7:
            tt = rb(4) + bytes([l])
            t = ('T', tt, F[a])
            r = ('toll', tt, a)
        else:
            q, t = mark(F[a])
            r = ('trim', q, a)
            assert root(up(q)) == L[a][0] and root(dn(q)) == root(t)
        L.append((root(t), r))
        F.append(t)
    return dict(l=l, t=F[-1], lines=L, ch=ch)


def run(n):
    leaves = coll = 0
    for _ in range(n):
        s = stamp(R.randint(1, 4))
        oc = occ(s['t'])
        for ad, x, tl in R.sample(oc, min(5, len(oc))):
            P = prune(s['t'], {ad})
            c = s
            steps = 1
            try:
                while c['l']:
                    i, P = trace(c['lines'], P)
                    t2 = occ(P)[0][2]
                    assert (
                        tl[len(tl) - len(t2) :] == t2
                        and all(t[-1] == c['l'] for t in tl[: len(tl) - len(t2)])
                        and occ(P)[0][1] == x
                    )
                    tl = t2
                    c = c['ch'][i]
                    steps += 1
                same(inp(P), ('leaf', c['x']))
                assert steps <= s['l'] + 1 and tl == ()
                leaves += 1
            except Coll:
                coll += 1
    return leaves, coll


print('trace-back, 32-byte digests (leaves traced, collisions):', run(3000))


# cut bound, exhaustive
def cnt(S, lo, n):
    if not (S >> lo) & ((1 << n) - 1):
        return 1
    return 0 if n == 1 else cnt(S, lo, n // 2) + cnt(S, lo + n // 2, n // 2)


def bound(h, a):
    m = (a - 1).bit_length()
    return 2**m - a + a * (h - m)


for h in (1, 2, 3, 4):
    N = 2**h
    mx = {}
    for S in range(1, 2**N):
        a = bin(S).count('1')
        mx[a] = max(mx.get(a, 0), cnt(S, 0, N))
    assert all(mx[a] == bound(h, a) <= min(N - a, a * math.log2(N / a) + 1e-9, N // 2) for a in mx)
    print('N', N, 'worst case equals bound for every a')
N = 1024
for b in (1, 10, 100, 256, 512, 768, 924, 1014, 1023):
    f = lambda key: st.mean(cnt(sum(1 << i for i in sorted(range(N), key=key)[b:]), 0, N) for _ in range(200))
    print(
        'drop',
        b,
        'random %.1f noise16 %.1f noise128 %.1f worst %d'
        % (
            f(lambda i: R.random()),
            f(lambda i: i + R.gauss(0, 16)),
            f(lambda i: i + R.gauss(0, 128)),
            bound(10, N - b),
        ),
    )
# ladder: binding lemma with 1-byte digests, exhaustive over (j,w'): every violation exhibits a collision on the two
# chains
NB = 1
K = 8


def chain(j, w):
    ins = []
    for l in range(j - 1, -1, -1):
        ins.append(('lad', bytes([l]) + w))
        w = H(*ins[-1])
    return w, ins


ok = viol = 0
for _ in range(200):
    k = R.randint(0, K)
    e = ('E', rb(8) + bytes([k]))
    E = H(*e)
    w0, i1 = chain(k, E)
    ws = {k: E}
    for l in range(k - 1, -1, -1):
        ws[l] = H('lad', bytes([l]) + ws[l + 1])
    for j in range(K + 1):
        for w in range(256):
            w = bytes([w])
            z, i2 = chain(j, w)
            if z != w0:
                continue
            if j <= k and w == ws[j]:
                ok += 1
                continue
            S = {e, *i1, *i2}
            assert len({H(*s) for s in S}) < len(S)
            viol += 1
print('ladder, 1-byte digests: honest rungs', ok, 'other accepted pairs', viol, 'all with a collision on the chains')
