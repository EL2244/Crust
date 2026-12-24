#!/usr/bin/env python3
"""The one-round protocol for T > 2 f0, over the field of 2^127 - 1 elements, with SHAKE256 as oracles.
Prints: runs (correctness, false replies, repeated and unequal requests), the number of oracle calls against the formula,
the effect of the length of commitments, the costs, binding across contexts, and the examples of concrete bounds.  The context of a commitment is the server; item 5 adds the session.  Standard library only."""
import hashlib, itertools, random
from fractions import Fraction
from math import comb, log2, prod
Q = 2**127 - 1; calls = [0]; rng = random.Random(7)
def H(n, *a): calls[0] += 1; return hashlib.shake_256(repr(a).encode()).digest(n)
def F(key, lab): return int.from_bytes(H(32, 'H1', 0, key, lab), 'big') % Q
def com(c, x, w, n): return H(n, 'H1', 1, c, x, w)
def H2(i, s, pw): y = H(32, 'H2', i, s, pw); return y[:16], y[16:]
inv = lambda x: pow(x % Q, -1, Q)
beta = lambda S, k: prod(i * inv(i - k) for i in S if i != k) % Q
phi = lambda A, k: prod(1 - k * inv(i) for i in A) % Q
def share(x, deg, pts): c = [x] + [rng.randrange(Q) for _ in range(deg)]; return {k: sum(v * k**m for m, v in enumerate(c)) % Q for k in pts}

class Server:
    def __init__(s, k, par, st): s.k, s.par, s.st, s.cnt = k, par, st, 0
    def value(s, S, gam, x):
        k = s.k; sk, pk, C, ka, mu = s.st; lab = (S, gam)
        a = sum(phi(A, k) * F(key, lab) for A, key in ka.items())
        z = sum(F(mu[i], lab) if i > k else -F(mu[i], lab) for i in S if i != k)
        return (beta(S, k) * (sk + a * (pk - x)) + z) % Q
    def serve(s, S, gam, x, w):
        N, T, f0, B, n = s.par
        if len(S) != T or any(a >= b for a, b in zip(S, S[1:])) or not set(S) <= set(range(1, N + 1)) or s.k not in S: return None
        if len(gam) != T or not 0 <= x < Q or gam[S.index(s.k)] != com(s.k, x, w, n) or s.cnt >= B: return None
        s.cnt += 1; return s.value(S, gam, x), s.st[2]

def setup(par, pw):
    N, T, f0, B, n = par; srv = range(1, N + 1); s = rng.randrange(Q); C, K = H2('id', s, pw)
    ss, pp = share(s, T - 1, srv), share(pw, f0, srv)
    ka = {A: rng.getrandbits(128) for A in itertools.combinations(srv, f0)}; mu = {e: rng.getrandbits(128) for e in itertools.combinations(srv, 2)}
    return K, {k: Server(k, par, (ss[k], pp[k], C, {A: v for A, v in ka.items() if k not in A}, {i: mu[min(i, k), max(i, k)] for i in srv if i != k})) for k in srv}
def request(par, S, x): w = {k: rng.getrandbits(128) for k in S}; return tuple(com(k, x[k], w[k], par[4]) for k in S), w
def recover(par, sv, S, pw, shift=0):
    x = share(pw, par[2], S); gam, w = request(par, S, x); rep = [sv[k].serve(S, gam, x[k], w[k]) for k in S]
    if None in rep or len({c for _, c in rep}) != 1: return None
    C, K = H2('id', (sum(r for r, _ in rep) + shift) % Q, pw); return K if C == rep[0][1] else None

sizes = [(3, 3, 1), (4, 3, 1), (5, 3, 1), (5, 5, 2), (7, 5, 2), (9, 7, 3)]
print('1. Runs (10 each): right password returns K; wrong password or shifted sum returns nothing; oracle calls of one set-up and one session')
for N, T, f0 in sizes:
    par = (N, T, f0, 10, 32); ok = bad = 0
    for _ in range(10):
        S = tuple(sorted(rng.sample(range(1, N + 1), T))); calls[0] = 0; K, sv = setup(par, 5); ok += recover(par, sv, S, 5) == K; q = calls[0]
        bad += recover(par, sv, S, 6) is not None; bad += recover(par, sv, S, 5, 1) is not None
    print('   %d of %d, f0 = %d: right %d/10, accepted wrongly %d/20, calls %d, formula 2 + T(C(N-1,f0) + T + 1) = %d' % (T, N, f0, ok, bad, q, 2 + T * (comb(N - 1, f0) + T + 1)))

print('2. Requests of a client of the adversary (3 of 4, f0 = 1, no corrupt server, right password, 20 runs)')
same = uneq = mixed = 0
for _ in range(20):
    par = (4, 3, 1, 10, 32); K, sv = setup(par, 5); S = (1, 2, 3); x = share(5, 1, range(1, 5)); gam, w = request(par, S, x)
    r1 = [sv[k].serve(S, gam, x[k], w[k]) for k in S]; same += r1 == [sv[k].serve(S, gam, x[k], w[k]) for k in S]
    g2 = gam[:2] + (com(3, x[3], 1, 32),)
    r2 = [sv[k].serve(S, gam, x[k], w[k])[0] for k in (1, 2)] + [sv[3].serve(S, g2, x[3], 1)[0]]
    uneq += H2('id', sum(r2) % Q, 5)[1] == K
    S2 = (1, 2, 4); g3, w3 = request(par, S2, x)
    r3 = [r1[0][0], r1[1][0], sv[4].serve(S2, g3, x[4], w3[4])[0]]; mixed += H2('id', sum(r3) % Q, 5)[1] == K
print('   a repeated request gets the same answers: %d/20; unequal lists of commitments give K: %d/20; unequal sets give K: %d/20' % (same, uneq, mixed))

print('3. Length of commitments (3 of 3, f0 = 1, no corrupt server, 1000 passwords, five answers, 10 runs)')
def collide(k, n, cap):
    seen = {}
    for w in range(cap):
        for x in (0, 1):
            g = com(k, x, w, n)
            if g in seen and seen[g][0] != x: return g, {seen[g][0]: seen[g][1], x: w}
            seen[g] = (x, w)
for n in (3, 32):
    col = collide(1, n, 20000); col = col and {1: col, 2: collide(2, n, 20000), 3: (com(3, 0, 0, n), {0: 0})}; win = 0
    for _ in range(10 if col else 0):
        par = (3, 3, 1, 10, n); pw = rng.randrange(2, 1000); K, sv = setup(par, pw); S = (1, 2, 3); gam = tuple(col[k][0] for k in S)
        r0 = {k: sv[k].serve(S, gam, 0, col[k][1][0]) for k in S}; a = {k: (r0[k][0] - sv[k].serve(S, gam, 1, col[k][1][1])[0]) * inv(beta(S, k)) % Q for k in (1, 2)}
        a0 = (2 * a[1] - a[2]) % Q; t = sum(r for r, _ in r0.values()) % Q
        win += [p for p in range(1000) if H2('id', (t - a0 * p) % Q, p)[0] == r0[1][1]] == [pw]
    print('   commitments of %d bits: ' % (8 * n) + ('two openings found within 40000 calls for each of two servers; the view fixes the password: %d/10' % win if col else 'no two openings within 40000 calls, no run'))

print('4. Costs for a server: keys, PRF calls for an answer; bytes of request and reply (id 16, S 2, commitments 32, other values 16)')
for N, T, f0 in sizes: print('   %d of %d, f0 = %d: %d keys, %d calls, %d + %d bytes' % (T, N, f0, comb(N - 1, f0) + N - 1, comb(N - 1, f0) + T - 1, 16 + 2 + 32 * T + 16 + 16, 32))
size = lambda T, v: 16 + 2 + 2 * v * T + 4 * v                                # values of v bytes, commitments of 2v
assert all(size(T, 16) == 82 + 32 * T and size(T, 32) == 146 + 64 * T for T in (3, 5, 7))
print('   one attempt at T = 3: %d; with an ML-KEM-768 ciphertext, a nonce and two tags: %d; with 32-byte values and 64-byte commitments: %d (%d more)' % (size(3, 16), size(3, 16) + 1088 + 16 + 2 * 16, size(3, 32), size(3, 32) - size(3, 16)))

print('5. Binding across contexts (3 of 3, f0 = 1, no corrupt server, B = 2, 1000 passwords, context = (server, number t of the session), 20 runs)')
forms = {'H1(1, x + t, w), binding under each single context only': lambda k, t, x, w: H(32, 'H1', 1, (x + t) % Q, w),
         'H1(1, c, x, w)': lambda k, t, x, w: H(32, 'H1', 1, (k, t), x, w)}
for name, cm in forms.items():
    served = win = 0
    for _ in range(20):
        par = (3, 3, 1, 2, 32); pw = rng.randrange(1000); K, sv = setup(par, pw); S = (1, 2, 3)
        def ask(k, t, gam, x, w):                                             # lines 2 and 3 with the test under the context (k, t)
            if gam[S.index(k)] != cm(k, t, x, w) or sv[k].cnt >= par[3]: return None
            sv[k].cnt += 1; return sv[k].value(S, gam, x)
        w = {k: rng.getrandbits(128) for k in S}; gam = tuple(cm(k, 1, 0, w[k]) for k in S)
        r0 = {k: ask(k, 1, gam, 0, w[k]) for k in S}; r1 = {k: ask(k, 2, gam, Q - 1, w[k]) for k in (1, 2)}
        if None in r1.values(): continue
        served += 1; a = {k: (r1[k] - r0[k]) * inv(beta(S, k)) % Q for k in r1}; a0 = (2 * a[1] - a[2]) % Q; t = sum(r0.values()) % Q
        win += [g for g in range(1000) if H2('id', (t - a0 * g) % Q, g)[0] == sv[1].st[2]] == [pw]
    print('   %s: second request on the label with another share served %d/20; the view fixes the password %d/20' % (name, served, win))

print('6. Concrete bounds (lambda = 128)')
N, T, f, qU = 3, 3, 1, 2**10; c = 3 + comb(N - f, 2)
print('   one round, 3 of 3, f = 1, q_U = 2^10: hybrid bound %d Q / 2^128 = Q / 2^%.1f; direct bound (%d Q + %d * 2^19) / 2^128' % (c + T * qU, 128 - log2(c + T * qU), c + 1, T * T * qU * qU // 2**20))
qH = 2**28 * (2**10)**3; beats = lambda D: Fraction(1, 32 * D) - Fraction(2, 2**128) > Fraction(2 * qH, 2**128)
print('   lower bound, q = 2^10: q_H = 2^%d; excess 1/(32|D|) - 2/2^128 above 2 q_H/2^128 up to |D| = 2^%d; at error 1/128 on three passwords the excess keeps %s of 1/|D|'
      % (log2(qH), max(n for n in range(1, 128) if beats(2**n)), Fraction(1, 32) - 3 * Fraction(1, 128)))
