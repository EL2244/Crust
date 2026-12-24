# switch with two coins in F=GF(2^128): a false claim that passes for a 31-dimensional space of sigma
import random

MK = (1 << 128) - 1
M1 = int.from_bytes(b'\1' * 256, 'big')
M3 = int.from_bytes(b'0' * 256, 'big')


def sp(a):
    return int.from_bytes(bin(a)[2:].encode(), 'big') & M1


def mul(a, b):
    c = int((sp(a) * sp(b) & M1 | M3).to_bytes(256, 'big'), 2)
    for _ in (0, 1):
        h = c >> 128
        c = (c & MK) ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return c


def fr(a, n=1):
    for _ in range(n):
        a = mul(a, a)
    return a


def inv(a):
    r = 1
    for _ in range(127):
        a = mul(a, a)
        r = mul(r, a)
    return r


def X(l):
    r = 0
    for a in l:
        r ^= a
    return r


def solve(vs, t):
    B = {}
    for i, a in enumerate(vs):
        m = 1 << i
        while a and a.bit_length() in B:
            q = B[a.bit_length()]
            a ^= q[0]
            m ^= q[1]
        if a:
            B[a.bit_length()] = (a, m)
        elif t is None:
            return m
    m = 0
    while t and t.bit_length() in B:
        q = B[t.bit_length()]
        t ^= q[0]
        m ^= q[1]
    return None if t else m


random.seed(3)
rf = lambda: random.getrandbits(128)
fn = lambda a, j: fr(a, j % 128)
a = rf()
Xk = a ^ fr(a, 64)
nd = [fn(Xk, 64 - j) for j in range(64)]
t = rf()
D = rf()
lam = []
for j in range(32):
    u = v = 1
    for k in range(64):
        if k != j:
            u = mul(u, t ^ nd[k])
            v = mul(v, nd[j] ^ nd[k])
    lam.append(mul(u, inv(v)))
for tries in range(1, 9):
    V = [rf() for _ in range(31)]
    A = [1]
    for b in V:
        e = X(mul(c, fr(b, j)) for j, c in enumerate(A))
        A = [fr(p) ^ mul(e, q) for p, q in zip([0] + A, A + [0])]
    la = [mul(lam[j], fn(A[j], -j)) for j in range(32)]
    cols = []
    for i in range(128):
        r = fn(1 << i, -31)
        acc = 0
        for j in range(31, -1, -1):
            acc ^= mul(la[j], r)
            r = fr(r)
        cols.append(acc)
    c = solve(cols, D)
    if c:
        break
dy = [fn(mul(c, A[j]), -j) for j in range(32)]
assert X(map(mul, lam, dy)) == D
f = lambda s: X(fr(mul(s, y), j) for j, y in enumerate(dy))
print(
    'two-coin switch in F: tries',
    tries,
    'sigma in V pass',
    sum(f(X(b for b in V if random.getrandbits(1))) == 0 for _ in range(20)),
    '/20; outside',
    sum(f(rf()) == 0 for _ in range(20)),
    '/20',
)
