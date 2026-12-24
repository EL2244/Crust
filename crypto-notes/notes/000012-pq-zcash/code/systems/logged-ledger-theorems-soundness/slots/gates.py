# gates.py: the list of gates of Section S2, written from the table there, on the arithmetic of the chain's numpy Check
import os, importlib.util
import numpy as np
spec = importlib.util.spec_from_file_location('group_check', os.path.dirname(os.path.abspath(__file__)) + '/../../logged-design/chain/payment/check.py')
gc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gc)
M, bm, xr, kb, U, ONE = gc.M, gc.bm, gc.xr, gc.kb, np.uint16, gc.ONE
ZE = np.array([gc.ki(1 << b) for b in range(128)])          # beta_0 .. beta_127
RC = [gc.bits(np.frombuffer(gc.le(c), np.uint8)) for c in gc.RC[12:]]

quarters = lambda y: [xr(M(y[16 * e:16 * e + 16], ZE[::8])) for e in range(4)]
join = lambda y, a, b: xr(np.array([M(y[n], ZE[n % 8]) for n in range(a, b + 1)]))
eight = lambda f: xr(np.array([M(f(u), ZE[u]) for u in range(8)]))
def rate_and_capacity(y):
    flat = y.reshape(1600, 8)
    return [xr(M(flat[16 * i:16 * i + 16], ZE[:16])) for i in range(68)] + [xr(M(flat[1088 + 128 * i:1216 + 128 * i], ZE)) for i in range(4)]

def gates(v):
    x = v[:1600].reshape(25, 64, 8)
    kappa = [xr(np.array([v[1600 + i] * RC[3 * i + n][:, None] for i in range(4)])) for n in range(3)]
    def add(a, k): a = a.copy(); a[0] ^= k; return a
    fw = add(gc.chi(gc.lin(add(gc.chi(gc.lin(add(x, kappa[0]))), kappa[1]))), kappa[2])
    iv = x ^ M(x[gc.n1] ^ ONE, gc.chi(x)[gc.n2]); bk = gc.lini(iv)
    four = lambda y: [q for r in ((0, 7), (8, 15), (16, 23), (24, 24)) for q in quarters(join(y, *r))]
    g = rate_and_capacity(fw) + rate_and_capacity(bk) + four(gc.lin(fw))
    g += [q for r in ((0, 1), (2, 3), (4, 7), (8, 15), (16, 16), (17, 23), (24, 24)) for q in quarters(join(fw, *r))] + four(iv) + four(bk)
    g += quarters(M(v[1620], eight(lambda u: bk[u] ^ bk[8 + u]))) + quarters(M(v[1621], eight(lambda u: bk[u] ^ bk[4 + u])))
    g += quarters(eight(lambda u: M(x[u], x[8 + u]))) + [M(v[1620], v[1621]), M(v[1622], v[1623])]
    a, b = join(x, 0, 7), join(x, 8, 15)
    prime = lambda o: xr(np.array([M(x[o + u], M(ZE[u], ZE[u])) for u in range(8)]))
    return np.array(g + quarters(M(prime(0), b) ^ a) + quarters(M(prime(8), a) ^ b))

from_bits = lambda lanes: kb(gc.bits(np.asarray(lanes, np.uint64).view(np.uint8)))
symbols = lambda s: np.concatenate([kb(s[:17].view(U)), s[17:].view(U).reshape(4, 8)])

MASK = 2**64 - 1
def permute(state):      # Keccak-p[1600, 12]
    a = [int(x) for x in state]
    rol = lambda x, r: (x << r | x >> 64 - r) & MASK
    for c in gc.RC[12:]:
        p = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        b = [0] * 25
        for (x, y), r in gc.RHO.items(): b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y] ^ p[(x - 1) % 5] ^ rol(p[(x + 1) % 5], 1), r)
        a = [b[i] ^ ~b[gc.n1[i]] & b[gc.n2[i]] for i in range(25)]
        a[0] ^= c
    return np.array(a, np.uint64)

def packed(rows, mu, point):
    """sum of beta_j X^p b_jp(s) at X = w(point), where s = X^2 + X if mu = 2 and X if mu = 1; row number mu j + p"""
    x = gc.WB[point:point + 1]; s = bm(x, x) ^ x if mu == 2 else x
    basis, t = gc.xs(s, 1664, bm, np.ones(1, U))[:, 0], 0
    for g, r in enumerate(rows): t ^= int(bm(bm(xr(basis * gc.bits(r.view(np.uint8))), U(1 << g // mu)), x[0] if g % mu else U(1)))
    return t

def degree3(z):      # values at t = 1..5 of a polynomial with no constant term: its divided differences of orders 5 and 4 vanish
    for n in 5, 4:
        s = 0 * ONE
        for t in range(1, n + 1):
            d = U(t)
            for u in range(1, n + 1): d = bm(d, U(t ^ u)) if u != t else d
            s = s ^ bm(z[t - 1], gc.EX[65535 - gc.LG[d]])
        if s.any(): return False
    return True
