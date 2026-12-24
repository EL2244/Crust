#!/usr/bin/env python3
"""Runs the two-round protocol and computes its byte counts. Standard library only."""
import hashlib, itertools, math, os, random
from collections import Counter
from functools import reduce

X = lambda *a: bytes(reduce(lambda x, y: x ^ y, t) for t in zip(*a))
H = lambda *a, n=16: hashlib.shake_128(repr(a).encode()).digest(n)
F = lambda key, *a: H('prf', key, *a)
H1 = lambda z, u, pw: H('h1', z, tuple(u), pw)
H2 = lambda i, s, pw: (lambda x: (x[:16], x[16:]))(H('h2', i, s, pw, n=32))
rnd = random.Random(1)

class Server:
    def __init__(self, seed, c, C, L, B):
        self.seed, self.c, self.C, self.L, self.B = seed, c, C, L, B
        self.marks, self.count = {}, 0      # durable
        self.at, self.held = {}, {}         # for each session: its name and set, and the tickets whose salt it got
    def round1(self, ses, i, S):            # line 1; later requests hold no name and no set
        return self.give(ses, i, S, min((x for x in range(1, self.L + 1) if x not in self.marks.get((i, S), ())), default=None))
    def index(self, ses, j, skip_mark_test=False):      # line 2
        return self.give(ses, *self.at[ses], j, skip_mark_test) if ses in self.at else None
    def give(self, ses, i, S, j, skip_mark_test=False):
        old = frozenset(self.marks.get((i, S), ())); z = (i, S, j)
        if z not in self.c or (j in old and not skip_mark_test): return None
        self.marks[i, S] = old | {j}; self.at[ses] = (i, S); self.held.setdefault(ses, set()).add(z)
        return j, F(self.seed, 0, z), self.c[z], self.C, old
    def round2(self, ses, j, d, skip_session_test=False):      # line 4
        if ses not in self.at: return None
        z = (*self.at[ses], j)
        if self.count >= self.B or (z not in self.held[ses] and not skip_session_test): return None
        self.count += 1; return F(self.seed, 1, z, d)

def setup(i, pw, N, T, L, B):
    s, sig = os.urandom(16), [os.urandom(16) for _ in range(N)]; C, K = H2(i, s, pw); c = {}
    for S in itertools.combinations(range(N), T):
        for j in range(1, L + 1):
            z = (i, S, j); d = H1(z, [F(sig[k], 0, z) for k in S], pw)
            c[z] = X(s, *[F(sig[k], 1, z, d) for k in S])
    return [Server(sig[k], {z: v for z, v in c.items() if k in z[1]}, C, L, B) for k in range(N)], K

def recover(i, pws, srv, S, log=None):
    ses = {k: os.urandom(8) for k in S}; m = {k: srv[k].round1(ses[k], i, S) for k in S}; rounds = 2
    if None in m.values(): return None
    if len({x[0] for x in m.values()}) > 1:
        rounds = 3; j = max(x[0] for x in m.values())
        if any(j in x[4] for x in m.values()):
            shown = set().union(*[x[4] | {x[0]} for x in m.values()]); j = min((x for x in range(1, srv[S[0]].L + 1) if x not in shown), default=None)      # L is public
            if j is None: return None
        m = {k: m[k] if m[k][0] == j else srv[k].index(ses[k], j) for k in S}
    if None in m.values() or len({(x[0], x[2], x[3]) for x in m.values()}) != 1: return None
    j, _, c, C, _ = m[S[0]]; z = (i, S, j)
    for pw in dict.fromkeys(pws):      # each password once on a ticket
        d = H1(z, [m[k][1] for k in S], pw); r = [srv[k].round2(ses[k], j, d) for k in S]
        if log is not None: log.append((rounds, z, d))
        if None in r: return None
        C1, K1 = H2(i, X(c, *r), pw)
        if C1 == C: return K1

print('1. Correctness (L = B = 10, 20 runs each)')
for N, T in [(3, 3), (3, 2), (5, 3), (7, 4)]:
    ok = bad = 0; sets = list(itertools.combinations(range(N), T))
    for _ in range(20):
        srv, K = setup('id', '1234', N, T, 10, 10)
        bad += recover('id', ['0000', '0001'], srv, rnd.choice(sets)) is not None
        ok += recover('id', ['1235', '1234'], srv, rnd.choice(sets)) == K
    print('   %d of %d: right password after a wrong one %d/20, wrong passwords accepted %d/20' % (T, N, ok, bad))

print('2. Agreement on the index (3 of 3)')
S = (0, 1, 2); srv, K = setup('id', '1', 3, 3, 10, 10); srv[0].round1(b'x', 'id', S); log = []
assert all(recover('id', ['1'], srv, S, log) == K for _ in range(8))
print('   rounds of 8 recoveries after one stray request:', [x[0] for x in log])
worst = Counter()
for _ in range(300):
    srv, K = setup('id', '1', 3, 3, 40, 99)
    for k in S: srv[k].marks['id', S] = set(rnd.sample(range(1, 9), rnd.randrange(9)))
    log = []
    for _ in range(12): assert recover('id', ['1'], srv, S, log) == K
    assert log[-1][0] == 2; worst[sum(x[0] == 3 for x in log)] += 1
print('   from random marks among the first 8 indices, runs by number of three-round recoveries:', dict(sorted(worst.items())))

print('3. Passwords tested until all honest servers stop (B = 10), against floor(B(N-f)/(T-f))')
for N, T, f in [(3, 3, 2), (3, 2, 1), (3, 2, 0), (5, 3, 2), (5, 3, 1), (5, 4, 1), (7, 4, 3)]:
    left = {k: 10 for k in range(f, N)}; n = 0
    while True:
        G = sorted(left, key=lambda k: -left[k])[:T - f]
        if left[G[-1]] == 0: break
        for k in G: left[k] -= 1
        n += 1
    print('   %d of %d, f = %d: %d, bound %d' % (T, N, f, n, 10 * (N - f) // (T - f)))

print('4. The two rules of an honest server (3 of 3, servers 1 and 2 corrupt, 10^4 passwords, 20 runs)')
D = ['%04d' % x for x in range(10000)]; res = Counter()
for _ in range(20):
    pw = rnd.choice(D); srv, K = setup('id', pw, 3, 3, 10, 10); log = []
    assert recover('id', [pw], srv, S, log) == K; _, z, d = log[0]
    for ses in (b'y', b'w'): assert srv[0].round1(ses, 'id', S)      # two sessions of the adversary
    res['marked index refused'] += srv[0].index(b'y', z[2]) is None
    res['answer in another session refused'] += srv[0].round2(b'y', z[2], d) is None
    u = [srv[0].index(b'y', z[2], True)[1]] + [F(srv[k].seed, 0, z) for k in (1, 2)]
    res['without the first rule the view fixes the password'] += [g for g in D if H1(z, u, g) == d] == [pw]
    s = X(srv[1].c[z], srv[0].round2(b'w', z[2], d, True), *[F(srv[k].seed, 1, z, d) for k in (1, 2)])
    res['without the second rule the view fixes the password'] += [g for g in D if H2('id', s, g)[0] == srv[1].C] == [pw]
for k, v in res.items(): print('   %s: %d/20' % (k, v))

print('5. Bytes for one attempt and server (id 16, S 2, index 1, marks 2, other values 16)')
msg = [16 + 2, 1 + 3 * 16 + 2, 1 + 16, 16]; base = sum(msg); ek, ct, tag = 1184, 1088, 16
print('   messages', msg, 'sum', base)
print('   with 32-byte values (id 16):', 16 + 2 + 1 + 3 * 32 + 2 + 1 + 32 + 32)
print('   ML-KEM-768, one ciphertext to a pinned key, server nonce, four tags:', base + ct + 16 + 4 * tag)
print('   ML-KEM-768, forward secret (key, two ciphertexts, four tags):', base + ek + 2 * ct + 4 * tag)
print('   refill of one ticket (marked range in round 1, 2; range 2, MAC; seed; c, MAC):', 2 + 2 + 16 + 16 + 16 + 16)
print('   with the round of line 2 (index; second reply): %d + %d = %d; with the refill of one ticket: %d, with 32-byte values: %d' % (base, 1 + msg[1], base + 1 + msg[1], base + 68, 182 + 2 + 2 + 4 * 32))
print('   TOPPSS (id, S, two points of 32, C):', 16 + 2 + 32 + 32 + 16, '; linear variant with interacting servers, traffic of the client (id, S, share; share, C):', 16 + 2 + 16 + 16 + 16)
print('   values c stored by one server, L = 10:', {'%d of %d' % (T, N): 16 * math.comb(N - 1, T - 1) * 10 for N, T in [(3, 3), (3, 2), (5, 3), (7, 4), (16, 8)]})
print('   set-up for 8 of 16, L = 10: %d tickets, %d bytes of values c sent' % (math.comb(16, 8) * 10, 16 * 16 * math.comb(15, 7) * 10))
print('   linear variant, sent by a server to its peers when marks agree (index 1, value 16):', {'T = %d' % T: (1 + 16) * (T - 1) for T in (2, 3, 4)})
