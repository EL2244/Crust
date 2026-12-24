#!/usr/bin/env python3
# python3 randomness-graupel-records.py   (about six minutes)
# Two stored shares under one handle. A copy of an honest party, taken in key generation before the reply to
# round 24, is resumed with shifted dealt points. It finds its own list in the recorded reply and stores a share shifted by
# a vector of the adversary's choice, under the same handle, pair keys and coin key. With its batch string repeated
# it sends R3 on the recorded view, under the same pads and noise. Bisection on the shift finds where Noisy steps.
# Model: the moduli Q, q, P^4, the scale K1, Noisy and its table are those of the specification. The ring of the
# opening key is cut to degree 256 and s1 to one polynomial, a block is one fresh ciphertext of the nonce, pair keys are
# given, and w, v, the lock and the tags, which meet the recorded view, are left out.
# T = 3, N = 4. Parties 3 and 4 are corrupt, party 2 is good (one run of each step), party 1 is copied.
import hashlib, sys
import numpy as np
from decimal import Decimal, getcontext
getcontext().prec = 80
PR = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
Q = 1
for p in PR: Q *= p
q, P4, K1, n, T, N = 8380417, 769**4, 197256, 256, 3, 4
W = [1, 6]
while len(W) < 19: W.append(7*W[-1] - W[-2])
g_ = [(Decimal(-25*k*k)/Decimal(8712)).exp() for k in range(156)]
tot = 1 + 2*sum(g_[1:])
mass = [int(Decimal(2)**128*x/tot) for x in g_]
TAIL = [sum(mass[k+1:]) for k in range(155)]
assert TAIL[0] == 0x7C21A7F063B9B5BC14E134EC1D3F5A7E and TAIL[154] == 11774187
import bisect
RT = TAIL[::-1]
def enc(x):
    if isinstance(x, str): x = x.encode()
    if isinstance(x, int): x = str(x).encode()
    if isinstance(x, (list, tuple)): x = b''.join(enc(y) for y in x)
    return len(x).to_bytes(4, 'little') + x
def G(label, *a, out=64): return hashlib.shake_256(enc(label) + b''.join(enc(x) for x in a)).digest(out)
def PRF(k, label, *a, out=64): return G('prf', k, label, *a, out=out)
def unif(seed, M, cnt):
    b = (M.bit_length() + 71)//8; s = G('u', seed, out=b*cnt)
    return [int.from_bytes(s[b*i:b*i+b], 'little') % M for i in range(cnt)]
cache = {}
def noise(seed, last, cnt):
    if (seed, last) not in cache:
        s = G('n', seed, out=320*cnt); w = W + [last]; out = []
        for i in range(cnt):
            t = 0
            for d in range(20):
                x = int.from_bytes(s[320*i+16*d:320*i+16*d+16], 'little')
                size = 155 - bisect.bisect_right(RT, x >> 1)
                t += w[d]*(-size if x & 1 else size)
            out.append(t)
        cache[(seed, last)] = out
    return cache[(seed, last)]
CRT = [(Q//p)*pow(Q//p, -1, p) for p in PR]
def centre_exact(y, M, k): return (y*M << k)//Q
def centre_code(y, M, k):          # 128-bit fractions, as in the reference code
    x = sum((((y % p)*pow(Q//p, -1, p) % p) << 128)//p for p in PR) % (1 << 128)
    pr = (M*x) >> 64
    return ((pr >> 64) << k) + ((((pr % (1 << 64)) >> (63 - k)) + 1) >> 1)
def Noisy(seed, ys, M, last, k, centre):
    return [((centre(y, M, k) + e + (1 << (k-1))) >> k) % M for y, e in zip(ys, noise(seed, last, len(ys)))]
def root(p):
    for g in range(2, 999):
        r = pow(g, (p-1)//512, p)
        if pow(r, 256, p) == p-1: return r
def mm(A, v, p): return ((A @ (v >> 15) % p << 15) + A @ (v & 32767)) % p
F, I = [], []
for p in PR:
    r = root(p); pw = [pow(r, e, p) for e in range(512)]; ni = pow(n, -1, p)
    F.append(np.array([[pw[(2*t+1)*i % 512] for i in range(n)] for t in range(n)], dtype=np.int64))
    I.append(np.array([[pw[-(2*t+1)*i % 512]*ni % p for t in range(n)] for i in range(n)], dtype=np.int64))
def ntt(a): return [mm(F[l], np.array([x % p for x in a], dtype=np.int64), p) for l, p in enumerate(PR)]
def intt(A):
    c = [mm(I[l], A[l], p) for l, p in enumerate(PR)]
    return [sum(int(c[l][i])*CRT[l] for l in range(6)) % Q for i in range(n)]
def mul(a, b): A, B = ntt(a), ntt(b); return intt([A[l]*B[l] % p for l, p in enumerate(PR)])
def div(a, b):
    A, B = ntt(a), ntt(b)
    return intt([A[l]*np.array([pow(int(x), -1, p) for x in B[l]], dtype=np.int64) % p for l, p in enumerate(PR)])
add = lambda a, b: [(x+y) % Q for x, y in zip(a, b)]
sub = lambda a, b: [(x-y) % Q for x, y in zip(a, b)]
sc = lambda k, a: [k*x % Q for x in a]
def lag(pts, j, at):
    v = 1
    for m in pts:
        if m != j: v = v*(at - m)*pow(j - m, -1, Q) % Q
    return v
cen = lambda x, M: x - M if 2*x > M else x

def run(seed, mend, repeat, centre, steps, more=0, moved=True):
    rng = np.random.default_rng(seed); rb = lambda k: rng.bytes(k)
    ok = [int(x) for x in rng.integers(0, 2, n) - rng.integers(0, 2, n)]
    s1 = [int(x) for x in rng.integers(-4, 5, n)]
    hk = {i: rb(64) for i in range(1, N+1)}
    k = {(i, j): rb(32) for i in range(1, N+1) for j in range(i+1, N+1)}; pk = lambda i, j: k[(min(i, j), max(i, j))]
    sid, dg = rb(64), rb(64); L = n + 60
    a = {j: [int(x) for x in rng.normal(0, 2.0**36, L).round()] for j in range(1, T+1)}     # masks on ok, then 60 claim masks
    o = [ok[t] - sum(a[j][t] for j in a) for t in range(n)]
    pt, ct = {}, {}
    for j in a:                                                                            # round 24, step 2
        fol = [(j + d - 1) % N + 1 for d in range(1, T)]
        val = {0: [x % Q for x in a[j]], **{i: unif(PRF(pk(j, i), 'point', sid, j, i, dg), Q, L) for i in fol}}
        for i in range(1, N+1):
            pt[j, i] = val[i] if i in fol else [sum(lag(list(val), m, i)*val[m][t] for m in val) % Q for t in range(L)]
            if i != j and i not in fol: ct[j, i] = add(pt[j, i], unif(PRF(pk(j, i), 'encrypt', sid, j, i, dg), Q, L))
    beta = [unif(G('claim', sid, c), PR[c//10], n) for c in range(60)]
    def lists(f): return [(sum(b*x for b, x in zip(beta[c], f[:n])) + f[n+c]) % PR[c//10] for c in range(60)]
    def points(i, cts):
        f = [0]*L
        for j in a: f = add(f, sub(cts[j, i], unif(PRF(pk(j, i), 'encrypt', sid, j, i, dg), Q, L)) if (j, i) in cts else pt[j, i])
        return f
    rec_list = {i: lists(points(i, ct)) for i in range(1, N+1)}
    assert all(sum(lag((1, 2, 3), m, 4)*rec_list[m][c] for m in (1, 2, 3)) % PR[c//10] == rec_list[4][c] for c in range(60))   # K5, on the points
    handle = G('view', dg, [rec_list[i] for i in rec_list])
    def store(i, cts):                                                                     # rounds 24 to 32 on the recorded replies
        f = points(i, cts)
        if lists(f) != rec_list[i]: return None                                            # C2 on the list of round 29
        sh = add(f[:n], o); ks = {j: PRF(pk(i, j), 'stored', sid, min(i, j), max(i, j), out=32) for j in range(1, N+1) if j != i}
        extra = [G('record', sh, [ks[j] for j in ks])] if mend else []
        return dict(i=i, sh=sh, ks=ks, ck=PRF(hk[i], 'coin-key', handle, *extra, out=32))
    c1s = unif(rb(32), Q, n); D = (2*Q + q)//(2*q)
    c0s = sub([(D*s + int(e)) % Q for s, e in zip(s1, rng.normal(0, 8.8, n).round())], mul(c1s, ok))
    gen = rb(32); S = [1, 2, 3, 4]; tid = G('task', handle, S); blocks = {}
    def Eval(coin):                                                                        # stands in for the public evaluation
        if coin not in blocks:
            r = np.random.default_rng(int.from_bytes(G('b', gen, coin, out=8), 'little'))
            x = [int(v) for v in r.normal(0, 18268, n).round()]; c1 = unif(G('h', coin), Q, n)
            ph = [((2*Q*(K1*v % P4) + P4)//(2*P4) + int(e)) % Q for v, e in zip(x, r.normal(0, 2.0**40, n))]
            blocks[coin] = (sub(ph, mul(c1, ok)), c1, x)
        return blocks[coin]
    def pad(r, label, view, M):
        v = [0]*n
        for j in S:
            if j != r['i']:
                u = unif(PRF(r['ks'][j], label, min(r['i'], j), max(r['i'], j), view), M, n); s = 1 if r['i'] < j else -1
                v = [(x + s*y) % M for x, y in zip(v, u)]
        return v
    def share(r, c0, c1):
        v = sc(lag(S, r['i'], 0), mul(c1, r['sh'])); return add(v, c0) if r['i'] == S[0] else v
    class Proc:
        def __init__(s, r, fresh):
            s.r, s.f = r, fresh; s.op = s.draw('coin', tid)[:48]; s.cm = G('commit-coin', tid, r['i'], s.op)
        def draw(s, purpose, view): return PRF(s.r['ck'], 'draw', s.r['i'], s.f, purpose, view)
        def p23(s, cms, ops):
            if len(cms) != len(S) or len(ops) != len(S) or cms[s.r['i']-1] != s.cm or any(G('commit-coin', tid, j+1, ops[j]) != cms[j] for j in range(4)): return 'C2'
            s.coin = G('coin', tid, cms, ops); s.bid = G('batch', s.coin); c0, c1, _ = Eval(s.coin)
            s.y = Noisy(s.draw('y', s.bid), share(s.r, c0, c1), q, 587 << 43, 43, centre)
            s.opw = s.draw('opener', s.bid)[:48]; s.cmw = G('commit-w', s.bid, s.r['i'], s.opw)
        def r1(s, cmws):
            s.cmws = cmws; s.v1 = G('opening-view', s.bid, cmws, 'message'); i = s.r['i']
            e = lambda j, l: PRF(s.r['ks'][j], 'view-key', min(i, j), max(i, j), s.v1, l, out=32)
            vk = 0
            for j in S:
                if j != i: vk ^= int.from_bytes(e(j, i), 'little')
            m = bytes(x ^ y for x, y in zip(s.opw, G('view-mask', s.v1, i, vk, out=48)))
            return m, {j: e(j, j) for j in S if j != i}
        def r23(s, opws):
            if opws[s.r['i']-1] != s.opw: return 'C9'
            s.v3 = G('view-values', s.v1, opws); r = np.random.default_rng(int.from_bytes(G('c', s.v1, opws, out=8), 'little'))
            s.c = [0]*n
            for t in r.choice(n, 49, replace=False): s.c[t] = int(r.choice([-1, 1]))
            z = Noisy(s.draw('z', s.v3), share(s.r, mul(s.c, c0s), mul(s.c, c1s)), q << 8, 611 << 43, 55, centre)
            uk = s.draw('unlock', s.v3)[:32]; M = q << 8
            return [(256*y + u + v + w) % M for y, u, v, w in zip(s.y, z, pad(s.r, 'pad-z', s.v3, M), unif(G('mask-z', s.bid, s.r['i'], uk), M, n))]
    # the one run of the good party, with the first process of party 1 and the corrupt parties
    rec = {i: store(i, ct) for i in S}; fresh = rb(48)
    pr = {i: Proc(rec[i], fresh if i == 1 else rb(48)) for i in S}
    cms, ops = [pr[i].cm for i in S], [pr[i].op for i in S]
    for i in S: assert pr[i].p23(cms, ops) is None
    cmws = [pr[i].cmw for i in S]; m1 = {i: pr[i].r1(cmws) for i in S}; opws = []
    for i in S:                                                                            # the coordinator unmasks
        vk = 0
        for j in S:
            if j != i: vk ^= int.from_bytes(m1[j][1][i], 'little')
        opws.append(bytes(x ^ y for x, y in zip(m1[i][0], G('view-mask', pr[i].v1, i, vk, out=48))))
    base = pr[1].r23(opws); pr[3].r23(opws); c = pr[3].c; c0x, c1x, xtrue = Eval(pr[3].coin)
    # the adversary: messages, public ciphertexts, and the shares of parties 3 and 4; xtrue and s1 serve the judge alone
    lam = lag(S, 1, 0); inv = div([1] + [0]*(n-1), sc(lam, c1x)); zmap = mul(inv, sc(lam, mul(c, c1s))); M = q << 8
    def ask(Dl):
        d = mul(inv, Dl); cts = dict(ct)
        fix = [(-moved*sum(b*x for b, x in zip(beta[cc], d))) % PR[cc//10] for cc in range(60)]
        cts[2, 1] = add(ct[2, 1], d + fix)
        r = store(1, cts)
        if r is None: return 'C2, round 29'
        p = Proc(r, fresh if repeat else rb(48)); stop = p.p23(cms, ops)
        if stop:                                                                           # second try: list its new commitment
            c2, o2 = [p.cm] + cms[1:], [p.op] + ops[1:]; assert p.p23(c2, o2) is None
            p.r1([p.cmw] + cmws[1:]); return stop + ', then ' + p.r23(opws)
        p.r1(cmws); m = p.r23(opws); zs = mul(zmap, Dl)
        return [cen((u - v - (w*M)//Q) % M, M) > 128 for u, v, w in zip(m, base, zs)]
    lo, hi = [0]*n, [Q//q + 2]*n
    for step in range(steps):
        mid = [(a_ + b_)//2 for a_, b_ in zip(lo, hi)]; up = ask(mid)
        if isinstance(up, str): return 'stopped at ' + up, False, False
        lo = [l if u else m_ for l, m_, u in zip(lo, mid, up)]; hi = [m_ if u else h for h, m_, u in zip(hi, mid, up)]
    pts = [0, 3, 4]; nu = lam*lag(pts, 0, 1) % Q; assert nu == 2
    known = add(sc(lam, mul(c1x, add(sc(lag(pts, 3, 1), rec[3]['sh']), sc(lag(pts, 4, 1), rec[4]['sh'])))), sub(c0x, sc(nu, c0x)))
    kap = q << 43; off = Q//2 if centre is centre_code else 0; iv = pow(nu*K1*kap, -1, P4); x, X = [], []
    for t in range(n):
        u = (off - (known[t] + hi[t])*kap) % Q; v = cen((2*u*P4 + Q)//(2*Q)*iv % P4, P4); x.append(v)
        est = (nu*((2*Q*(K1*v % P4) + P4)//(2*P4)) + known[t]) % Q; tt = (2*(est + hi[t])*kap + Q)//(2*Q)
        X.append((-((-tt*Q)//kap) - hi[t]) % Q)
    if more:
        # The code cuts each residue's fraction to 128 bits. Near the step the answer reads the sum of six cuts, so a
        # noisy search finds the share value modulo one prime, which is enough for a ternary key.
        p0, u1 = PR[0], Q >> 128; om = (pow(Q//p0, -1, p0) << 128) % p0; oi = pow(om, -1, p0); ar = np.random.default_rng(seed + 99)
        ones = np.zeros(n)
        for s in range(64): ones += np.array(ask([h + (2*s - 63)*u1//16 for h in hi]))
        midp = [h + int((4 - o/8)*1024)*u1//1024 for h, o in zip(hi, ones)]
        for s in range(136):                                                               # centre the answers at one half
            up = ask([m + int(ar.integers(-2**35, 2**35)) for m in midp])
            midp = [m + (-1 if u else 1)*u1//(s + 8) for m, u in zip(midp, up)]
        br = [np.array([0.0, p0]) for _ in range(n)]; lw = [np.zeros(1) for _ in range(n)]
        for s in range(more - 200):
            cut, Dl = [], []
            for t in range(n):
                m = np.diff(br[t])*np.exp(lw[t] - lw[t].max())                         # median on the circle, from the far side
                o_ = np.roll(np.arange(len(m)), -int(np.searchsorted(br[t], (br[t][int(np.argmax(lw[t]))] + p0/2) % p0, 'right') - 1))
                cm_ = np.cumsum(m[o_]); at = int(np.searchsorted(cm_, cm_[-1]*(ar.random() if s < 40 else 0.5))); j = int(o_[at])
                th = np.ceil(br[t][j+1] - (ar.random() if s < 40 else (cm_[at] - cm_[-1]/2)/m[j])*(br[t][j+1] - br[t][j]) - ar.random())
                th = min(max(th, br[t][j]), br[t][j+1])
                if br[t][j] < th < br[t][j+1]: br[t] = np.insert(br[t], j+1, th); lw[t] = np.insert(lw[t], j, lw[t][j])
                b0 = midp[t] + int(ar.integers(-256, 256))*p0; cut.append(th)
                Dl.append(b0 + ((p0 - int(th))*oi - b0) % p0)
            for t, up in enumerate(ask(Dl)):
                f = (((br[t][1:] + br[t][:-1] - 1)/2 - cut[t]) % p0)/p0; pr1 = 0.72 - 0.44*f
                lw[t] += np.log(pr1 if up else 1 - pr1)
        th = [int(br[t][int(np.argmax(lw[t]))]) for t in range(n)]
        v = np.array([((th[t]*oi - known[t])*pow(nu, -1, p0) - c0x[t]) % p0 for t in range(n)], dtype=np.int64)
        den = np.array([pow(int(z), -1, p0) for z in ntt(c1x)[0]], dtype=np.int64)
        okr = [cen(int(z), p0) for z in mm(I[0], mm(F[0], v, p0)*den % p0, p0)]; steps += more
    else: okr = div(sub(sc(pow(nu, -1, Q), sub(X, known)), c0x), c1x)
    s1r = [cen((2*v*q + Q)//(2*Q) % q, q) for v in add(c0s, mul(c1s, okr))]
    return '%d resumptions' % steps, x == xtrue, s1r == s1

bad = 0
for name, mend, rep, cf, st, more, want, *how in [
        ('one coin key, centre of the specification', False, True, centre_exact, 144, 0, (True, True)),
        ('one coin key, centre of the reference code', False, True, centre_code, 92, 0, (True, False)),
        ('the same, with a search modulo one prime', False, True, centre_code, 110, 890, (True, True)),
        ('control: 60 steps of bisection', False, True, centre_exact, 60, 0, (False, False)),
        ('control: new strings', False, False, centre_exact, 144, 0, (False, False)),
        ('control: coin key hashes the record', True, True, centre_exact, 144, 0, (False, False)),
        ('control: masks of the claims not moved', False, True, centre_exact, 144, 0, (False, False), False)]:
    for seed in (1, 2, 3):
        end, nx, key = run(seed, mend, rep, cf, st, more, *how); bad += (nx, key) != want
        print('%-43s seed %d: %-24s nonce %-5s s1 %s' % (name, seed, end, nx, key), flush=True)
print('pass' if not bad else 'FAIL')
