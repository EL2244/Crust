#!/usr/bin/env python3
# python3 randomness-graupel-known-draws.py   (about a minute)
# Graupel with no secret key under the draws of a batch (Table B of proofs/resets-graupel.md): known strings give the unlock strings and the noise of R3.
# T - 1 parties are corrupt, two honest signers run each step once, and no string repeats. The share of one honest signer on the signing-key row is
# the phase times a fraction, plus a term that the corrupt shares give. So the low byte of the summed response shows how both shares were rounded.
# This fixes c (eps s1 + q e) modulo a prime of the denominator, for the error e of the row and eps = q round(Q/q) - Q. Further signer sets give
# further primes, and s1 follows once the modulus is far above e.
# Model: the moduli Q and q, Noisy and its table are those of the specification, and challenges have 49 signs. The ring of the opening key is cut to
# degree 256, which holds one polynomial of s1. The share of the nonce is uniform, pads toward corrupt parties are left out, since these are known,
# and so are v and the lock, since known unlock strings open each response.
# Control: the draws read the coin key, and the adversary gets the unlock strings, as the lock gives them on an accepted attempt.
import itertools, math
from fractions import Fraction

from _graupel_ring256 import *

def ratio(S, C, h):                # the weight of the phase in the share of h
    v = Fraction(1)
    for j in S:
        if j != h: v *= Fraction(j, j - h)
    for c in C: v *= Fraction(c - h, c)
    return v
def plan(N, C, want):              # signer sets, each of which adds one odd prime to the modulus
    hon = [i for i in range(1, N + 1) if i not in C]; opts = []
    for h1, h2 in itertools.combinations(hon, 2):
        for out in [None] + list(C):
            S = tuple(sorted([h1, h2] + [c for c in C if c != out])); b = ratio(S, C, h1).denominator
            while b % 2 == 0: b //= 2
            opts.append((b, S, h1, h2))
    B, steps = 1, []
    while B < want:
        c = [(math.lcm(B, b)//B, len(S), S, h1, h2) for b, S, h1, h2 in opts]
        c = [x for x in c if x[0] > 1 and all(x[0] % d for d in range(2, x[0]))]
        if not c: break
        p, _, S, h1, h2 = min(c); steps.append((p, S, h1, h2)); B *= p
    return steps, B
class System:                      # elimination modulo p
    def __init__(s, p): s.p, s.piv = p, {}
    def add(s, row, y):
        r = np.r_[row % s.p, y % s.p].astype(np.int64)
        for c, v in s.piv.items():
            if r[c]: r = (r - r[c]*v) % s.p
        nz = np.nonzero(r[:-1])[0]
        if len(nz) == 0: return r[-1] == 0
        c = nz[0]; r = r*pow(int(r[c]), -1, s.p) % s.p
        for d in s.piv:
            if s.piv[d][c]: s.piv[d] = (s.piv[d] - s.piv[d][c]*r) % s.p
        s.piv[c] = r; return True
def run(seed, T, N, C, sig, keyed, want, cap=400):
    rng = np.random.default_rng(seed); rb = rng.bytes; M = q << 8
    ok = [int(x) for x in rng.integers(0, 2, n) - rng.integers(0, 2, n)]; s1 = [int(x) for x in rng.integers(-4, 5, n)]
    co = [unif(rb(32), Q, n) for _ in range(T - 1)]
    sh = {i: [(ok[t] + sum(co[d][t]*pow(i, d + 1, Q) for d in range(T - 1))) % Q for t in range(n)] for i in range(1, N + 1)}
    ck = {i: rb(32) if keyed else b'' for i in sh}; pk = {(a, b): rb(32) for a in sh for b in sh if a < b}
    D = (2*Q + q)//(2*q); eps = q*D - Q; c1 = unif(rb(32), Q, n)
    c0 = sub([(D*s + int(e)) % Q for s, e in zip(s1, rng.normal(0, sig, n).round())], mul(c1, ok))
    def cmul(c, a):
        out = [0]*n
        for t, v in enumerate(c):
            if v:
                for k in range(n):
                    out[(k + t) % n] += v*a[k]*(1 if k + t < n else -1)
        return [x % Q for x in out]
    steps, Ball = plan(N, C, want); eta = [0]*n; B = 1; used = []
    for p, S, h1, h2 in steps:
        rows = {i: add(sc(lag(S, i, 0), mul(c1, sh[i])), c0 if i == S[0] else [0]*n) for i in S}     # shares of the signing-key row
        nu = ratio(S, C, h1); full = nu.denominator; nuq = nu.numerator*pow(full, -1, Q) % Q
        kn = [0]*n
        for c in C: kn = add(kn, sc(lag([0] + list(C), c, h1), sh[c]))
        K1row = add(sc(lag(S, h1, 0), mul(c1, kn)), sc(((h1 == S[0]) - nuq) % Q, c0))              # the known term
        XCrow = [0]*n
        for c in S:
            if c in C: XCrow = add(XCrow, rows[c])
        g = System(p); cnt = 0
        while len(g.piv) < n:
            cnt += 1
            if cnt > cap: return None, used + [cap], B
            fresh = {i: rb(48) for i in (h1, h2)}; view = rb(64); c = [0]*n
            for t in rng.choice(n, 49, replace=False): c[t] = int(rng.choice([-1, 1]))
            tot, shown = [0]*n, {}
            for i in (h1, h2):                                                             # R3 at the honest signers
                y = unif(rb(32), q, n); z = Noisy(PRF(ck[i], 'draw', i, fresh[i], 'z', view), cmul(c, rows[i]), M, 611 << 43, 55, centre_exact)
                pad = unif(PRF(pk[h1, h2], 'pad-z', view), M, n); uk = PRF(ck[i], 'draw', i, fresh[i], 'unlock', view)[:32]
                msg = [(256*a + b + (1 if i == h1 else -1)*u + w) % M for a, b, u, w in zip(y, z, pad, unif(G('mask-z', view, i, uk), M, n))]
                tot = [(a + b) % M for a, b in zip(tot, msg)]; shown[i] = uk
            # the adversary: the sum, the strings, the public row and the corrupt shares
            for i in (h1, h2): tot = [(a - w) % M for a, w in zip(tot, unif(G('mask-z', view, i, shown[i] if keyed else PRF(b'', 'draw', i, fresh[i], 'unlock', view)[:32]), M, n))]
            n1, n2 = (noise(PRF(b'', 'draw', i, fresh[i], 'z', view), 611 << 43, n) for i in (h1, h2)); cache.clear()
            K1, XC = cmul(c, K1row), cmul(c, XCrow); ce0 = [cen(x, Q) for x in cmul(c, eta)]
            ca = np.array(c); iq = pow(Q, -1, full)
            for k in range(n):
                fit = []
                for xi in range(p):
                    t = (-nu.numerator*iq*(ce0[k] + B*xi)) % full
                    a1 = ((K1[k]*M << 55)//Q + (256*t << 55)//full); a2 = -((XC[k]*M << 55)//Q) - a1
                    if (((a1 + n1[k] + (1 << 54)) >> 55) + ((a2 + n2[k] + (1 << 54)) >> 55) - tot[k]) % 256 == 0: fit.append(xi)
                if len(fit) == 1 and len(g.piv) < n:
                    row = np.r_[ca[k::-1], -ca[:k:-1]]
                    g.add(row, fit[0])
        used.append(cnt); eta = [e + B*int(g.piv[t][-1]) for t, e in enumerate(eta)]; B *= p
    qi = pow(q, -1, B)
    got = [min(range(-4, 5), key=lambda s: abs(cen((e - eps*s)*qi % B, B))) for e in eta]
    return sum(a == b for a, b in zip(got, s1)), used, B

C7, C17 = (3, 5, 6, 7, 9, 10), tuple(x for x in range(1, 26) if x not in (1, 2, 4, 8, 10, 11, 16, 20, 23))
bad = 0
for name, T, N, C, keyed, want, good in (('no key', 7, 10, C7, False, 6000, True), ('no key', 17, 25, C17, False, 30000, True), ('no key', 3, 5, (3, 5), False, 10**9, False),
                                         ('control: the coin key', 7, 10, C7, True, 6000, False), ('control: the coin key', 17, 25, C17, True, 30000, False)):
    for seed, key, sig in ((1, 'dealt', 4.53), (2, 'generated', (25.92*T)**.5)):
        right, used, B = run(seed, T, N, C, sig, keyed, want, 100 if keyed else 400); bad += (right == n) != good
        print('%-21s %2d of %2d, errors of a %-9s key: %3d responses, modulus %5d, %s' % (name, T, N, key, sum(used), B, 'no full system' if right is None else '%d of 256 values of s1' % right), flush=True)
print('pass' if not bad else 'FAIL')
