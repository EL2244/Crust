#!/usr/bin/env python3
# python3 randomness-graupel-records-reshare.py   (about a minute)
# Two stored shares under one handle, in a resharing (section 5 of proofs/resets-graupel.md, section 8 of specs/graupel-keygen.md).
# A copy of an honest new party, taken before the reply of step 4, is resumed with a shifted dealt point. Its blinds are moved
# so that its list of step 6 stays the same. It passes R3 on the recorded lists and stores a share shifted by a vector of the
# adversary's choice, under the same handle and pair keys. With its batch string repeated it sends R3 of signing on the recorded
# view, under the same pads and noise. Bisection on the shift finds where Noisy steps.
# Model: the moduli Q, q, P^4, the scale K1, Noisy, its table, the blinds and the weights are those of the specifications. The ring
# of the opening key is cut to degree 256, a block is one fresh ciphertext of the nonce, pair keys are given, tags are left out,
# since the copy meets the recorded view, and so are w, v and the lock. Openers leave under the gate of R1.
# 3 of 4 moves to 3 of 4. Old parties 1 to 3 deal. New parties 1 and 2 are corrupt, 3 is copied, 4 is good (one run of each step).
from _graupel_ring256 import *

WB = [1, 6]
while len(WB) < 26: WB.append(7*WB[-1] - WB[-2])
def blinds(seed):
    s = G('bl', seed, out=16*27*40); w = WB + [542 << 61]; out = []
    for i in range(40):
        t = 0
        for d in range(27):
            x = int.from_bytes(s[432*i+16*d:432*i+16*d+16], 'little'); size = 155 - bisect.bisect_right(RT, x >> 1)
            t += w[d]*(-size if x & 1 else size)
        out.append(t % Q)
    return out
def run(seed, hashed, repeat, steps, nofix=False, H=3):
    rng = np.random.default_rng(seed); rb = lambda k: rng.bytes(k); Tn = 3; L = n + 40
    ok = [int(x) for x in rng.integers(0, 2, n) - rng.integers(0, 2, n)]; s1 = [int(x) for x in rng.integers(-4, 5, n)]
    co = [unif(rb(32), Q, n) for _ in range(2)]
    old = {j: [(ok[t] + co[0][t]*j + co[1][t]*j*j) % Q for t in range(n)] for j in (1, 2, 3)}
    zero = []
    for z in range(3):
        c1 = unif(rb(32), Q, n); zero.append((sub([int(e) % Q for e in rng.normal(0, 4.53, n).round()], mul(c1, ok)), c1))
    ock = {j: rb(32) for j in old}; hk = {i: rb(32) for i in range(1, 5)}; fr = {i: rb(48) for i in range(1, 5)}
    tid = rb(64); rid = G('reshare-id', tid, [PRF(ock[j], 'reshare-draw', j, 'nonce', tid) for j in old], [PRF(hk[i], 'reshare-draw', 128+i, fr[i], 'nonce', tid) for i in hk])
    kon = {(j, i): rb(32) for j in old for i in hk}; knn = {(a, b): rb(32) for a in hk for b in hk if a < b}; kn = lambda a, b: knn[(min(a, b), max(a, b))]
    stream = lambda j, i, name: unif(PRF(kon[j, i], 'reshare-point', rid, j, 128+i, name), Q, L)
    ct = {}
    for j in old:
        val = {0: sc(lag([1, 2, 3], j, 0), old[j]) + blinds(PRF(ock[j], 'reshare-draw', j, 'blinds', rid)), **{i: stream(j, i, 'point') for i in range(1, Tn)}}
        for i in range(Tn, 5): ct[j, i] = add([sum(lag(list(val), m, i)*val[m][t] for m in val) % Q for t in range(L)], stream(j, i, 'pad'))
    byts = [PRF(hk[i], 'reshare-draw', 128+i, fr[i], 'weights', rid) for i in hk]; view = G('reshare-view', rid, byts)
    wb = G('reshare-weights', rid, byts, out=40*3*n); wt = [[wb[(k*3*n)+t] - 128 for t in range(3*n)] for k in range(40)]
    def points(i, cts):
        f = [0]*L
        for j in old: f = add(f, stream(j, i, 'point') if i < Tn else sub(cts[j, i], stream(j, i, 'pad')))
        return f
    def inner(x, withc0=True):
        ph = sum(([(a + b) % Q for a, b in zip(c0, mul(c1, x))] if withc0 else mul(c1, x) for c0, c1 in zero), [])
        return [sum(w*v for w, v in zip(wt[k], ph)) % Q for k in range(40)]
    def lst(f): return add(inner(f[:n]), f[n:])
    rec_list = {i: lst(points(i, ct)) for i in hk}
    at = lambda x: [sum(lag([1, 2, 3], m, x)*rec_list[m][k] for m in (1, 2, 3)) % Q for k in range(40)]
    assert at(4) == rec_list[4] and all(abs(cen(v, Q)) < 2**85 for v in at(0))            # R4, R5
    handle = G('reshare-handle', view, [rec_list[i] for i in hk])
    def store(i, cts):
        f = points(i, cts)
        if lst(f) != rec_list[i]: return None                                               # R3
        sh = f[:n]; ks = {j: PRF(kn(i, j), 'stored', rid, min(i, j), max(i, j), out=32) for j in hk if j != i}
        extra = {False: [], True: [G('record', sh, [ks[j] for j in ks])], 'keys': [G('record', [ks[j] for j in ks])]}[hashed]
        return dict(i=i, sh=sh, ks=ks, ck=PRF(hk[i], 'coin-key', handle, *extra, out=32))
    c1s = unif(rb(32), Q, n); D = (2*Q + q)//(2*q)
    c0s = sub([(D*s + int(e)) % Q for s, e in zip(s1, rng.normal(0, 4.53, n).round())], mul(c1s, ok))
    gen = rb(32); S = [1, 2, 3, 4]; task = G('task', handle, S); blocks = {}; centre = centre_exact
    def Eval(coin):
        if coin not in blocks:
            r = np.random.default_rng(int.from_bytes(G('b', gen, coin, out=8), 'little'))
            x = [int(v) for v in r.normal(0, 18268, n).round()]; c1 = unif(G('h', coin), Q, n)
            ph = [((2*Q*(K1*v % P4) + P4)//(2*P4) + int(e)) % Q for v, e in zip(x, r.normal(0, 2.0**40, n))]
            blocks[coin] = (sub(ph, mul(c1, ok)), c1, x)
        return blocks[coin]
    def pad(r, label, vw, M):
        v = [0]*n
        for j in S:
            if j != r['i']:
                u = unif(PRF(r['ks'][j], label, min(r['i'], j), max(r['i'], j), vw), M, n); s = 1 if r['i'] < j else -1
                v = [(x + s*y) % M for x, y in zip(v, u)]
        return v
    def share(r, c0, c1):
        v = sc(lag(S, r['i'], 0), mul(c1, r['sh'])); return add(v, c0) if r['i'] == S[0] else v
    xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
    def unmask(i, view, sent):                                                             # the coordinator, from the messages of R1
        vk = 0
        for j in S:
            if j != i: vk ^= sent[j][1][i]
        return xor(sent[i][0], G('view-mask', view, i, vk, out=48))
    class Proc:
        def __init__(s, r, fresh):
            s.r, s.f = r, fresh; s.op = s.draw('coin', task)[:48]; s.cm = G('commit-coin', task, r['i'], s.op)
        def draw(s, purpose, vw): return PRF(s.r['ck'], 'draw', s.r['i'], s.f, purpose, vw)
        def p23(s, cms, ops):
            if len(cms) != 4 or len(ops) != 4 or cms[s.r['i']-1] != s.cm or any(G('commit-coin', task, j+1, ops[j]) != cms[j] for j in range(4)): return 'C2'
            s.coin = G('coin', task, cms, ops); s.bid = G('batch', s.coin); c0, c1, _ = Eval(s.coin)
            s.y = Noisy(s.draw('y', s.bid), share(s.r, c0, c1), q, 587 << 43, 43, centre)
            s.opw = s.draw('opener', s.bid)[:48]; s.cmw = G('commit-w', s.bid, s.r['i'], s.opw)
        def r1(s, cmws):
            s.v1 = G('opening-view', s.bid, cmws, 'message'); i = s.r['i']
            e = lambda j, l: int.from_bytes(PRF(s.r['ks'][j], 'view-key', min(i, j), max(i, j), s.v1, l, out=32), 'little')
            vk = 0
            for j in S:
                if j != i: vk ^= e(j, i)
            return xor(s.opw, G('view-mask', s.v1, i, vk, out=48)), {j: e(j, j) for j in S if j != i}
        def r23(s, opws):
            if opws[s.r['i']-1] != s.opw: return 'C9'
            s.v3 = G('view-values', s.v1, opws); r = np.random.default_rng(int.from_bytes(G('c', s.v1, opws, out=8), 'little'))
            s.c = [0]*n
            for t in r.choice(n, 49, replace=False): s.c[t] = int(r.choice([-1, 1]))
            z = Noisy(s.draw('z', s.v3), share(s.r, mul(s.c, c0s), mul(s.c, c1s)), q << 8, 611 << 43, 55, centre)
            uk = s.draw('unlock', s.v3)[:32]; M = q << 8
            return [(256*y + u + v + w) % M for y, u, v, w in zip(s.y, z, pad(s.r, 'pad-z', s.v3, M), unif(G('mask-z', s.bid, s.r['i'], uk), M, n))]
    rec = {i: store(i, ct) for i in S}; fresh = rb(48)
    pr = {i: Proc(rec[i], fresh if i == H else rb(48)) for i in S}
    cms, ops = [pr[i].cm for i in S], [pr[i].op for i in S]
    for i in S: assert pr[i].p23(cms, ops) is None
    cmws = [pr[i].cmw for i in S]; sent = {i: pr[i].r1(cmws) for i in S}; opws = [unmask(i, pr[H].v1, sent) for i in S]
    # the adversary: messages, public ciphertexts, and the shares of new parties 1 and 2
    base = pr[H].r23(opws); c = pr[H].c; c0x, c1x, xtrue = Eval(pr[H].coin)
    lam = lag(S, H, 0); inv = div([1] + [0]*(n-1), sc(lam, c1x)); zmap = mul(inv, sc(lam, mul(c, c1s))); M = q << 8
    def ask(Dl):
        d = mul(inv, Dl); cts = dict(ct); fix = [0]*40 if nofix else [(-v) % Q for v in inner(d, False)]
        cts[1, H] = add(ct[1, H], d + fix)                                                 # the coordinator shifts an honest dealer's bytes
        r = store(H, cts)
        if r is None: return 'R3'
        p = Proc(r, fresh if repeat else rb(48)); stop = p.p23(cms, ops)
        if stop:
            c2, o2 = list(cms), list(ops); c2[H-1], o2[H-1] = p.cm, p.op; assert p.p23(c2, o2) is None   # second try: list its new commitment
            w2 = list(cmws); w2[H-1] = p.cmw; new = {H: p.r1(w2), 4: sent[4]}                 # the good party never sends on this view
            for j in (1, 2):
                foe = Proc(rec[j], pr[j].f); foe.p23(c2, o2); new[j] = foe.r1(w2)
            o3 = list(opws); o3[H-1] = unmask(H, p.v1, new); return stop + ', then ' + p.r23(o3)
        p.r1(cmws); m = p.r23(opws); zs = mul(zmap, Dl)
        return [cen((u - v - (w*M)//Q) % M, M) > 128 for u, v, w in zip(m, base, zs)]
    lo, hi = [0]*n, [Q//q + 2]*n
    for step in range(steps):
        mid = [(a_ + b_)//2 for a_, b_ in zip(lo, hi)]; up = ask(mid)
        if isinstance(up, str): return 'stopped at ' + up, False, False
        lo = [l if u else m_ for l, m_, u in zip(lo, mid, up)]; hi = [m_ if u else h for h, m_, u in zip(hi, mid, up)]
    pts = [0, 1, 2]; nu = lam*lag(pts, 0, H) % Q; assert nu == 4
    known = sub(sc(lam, mul(c1x, add(sc(lag(pts, 1, H), rec[1]['sh']), sc(lag(pts, 2, H), rec[2]['sh'])))), sc(nu, c0x))
    kap = q << 43; iv = pow(nu*K1*kap, -1, P4); x, X = [], []
    for t in range(n):
        u = (-(known[t] + hi[t])*kap) % Q; v = cen((2*u*P4 + Q)//(2*Q)*iv % P4, P4); x.append(v)
        est = (nu*((2*Q*(K1*v % P4) + P4)//(2*P4)) + known[t]) % Q; tt = (2*(est + hi[t])*kap + Q)//(2*Q)
        X.append((-((-tt*Q)//kap) - hi[t]) % Q)
    okr = div(sub(sc(pow(nu, -1, Q), sub(X, known)), c0x), c1x)
    s1r = [cen((2*v*q + Q)//(2*Q) % q, q) for v in add(c0s, mul(c1s, okr))]
    return '%d resumptions' % steps, x == xtrue, s1r == s1

bad = 0
for name, hashed, rep, st, nofix, want in [
        ('one coin key for each handle', False, True, 144, False, (True, True)),
        ('the coin key hashes the pair keys alone', 'keys', True, 144, False, (True, True)),
        ('control: 60 steps of bisection', False, True, 60, False, (False, False)),
        ('control: new strings', False, False, 144, False, (False, False)),
        ('control: coin key hashes the record', True, True, 144, False, (False, False)),
        ('control: the blinds are not moved', False, True, 144, True, (False, False))]:
    for seed in (1, 2, 3):
        how, nx, key = run(seed, hashed, rep, st, nofix); bad += (nx, key) != want
        print('%-43s seed %d: %-24s nonce %-5s s1 %s' % (name, seed, how, nx, key), flush=True)
print('pass' if not bad else 'FAIL')
