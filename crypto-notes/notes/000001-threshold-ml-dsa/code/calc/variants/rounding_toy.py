"""The secret rounding on seeds: a model at full size of entry under free summands, the adder on shared bits, tags and release, for a stock
ML-DSA-65 verifier. It runs the capped window with its controls, and then the smoothed rounding on the same model.

Run: python3 rounding_toy.py
The check of the gates and the tag on the low part are ideal (they read true values), and the link tests its nine sums modulo q in the clear.
The tag on w1, the opening in stages, the peak test and the ledger do not run. A last part models three parties with pieces of their own.
"""
import hashlib
import itertools
import sys

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import *
from _ntt_layers import intt, ntt

G, n, PZ = 2*G2, 1536, 2**20 - 3              # responses lie modulo the prime PZ
R = lambda *x: np.random.default_rng(int.from_bytes(hashlib.shake_256(repr(x).encode()).digest(16), 'little'))
EXP = [1]*510; LOG = [0]*256
for i in range(1, 510):
    x = EXP[i-1] << 1 ^ EXP[i-1]; EXP[i] = x ^ 0x11b if x & 256 else x
for i in range(255): LOG[EXP[i]] = i
MUL = np.array([[EXP[LOG[a] + LOG[b]] if a and b else 0 for b in range(256)] for a in range(256)], np.uint8)
inv2 = lambda a: EXP[255 - LOG[a]]
times = lambda ch, x: centre(intt(ch*ntt(x) % Q)); gamma = lambda F: F - (F >> 10)
def pre(x):                                    # the larger preimage under gamma
    F = x + x//1023; F = np.minimum(F, 2**23-1); assert (gamma(F) == x).all(); return F
def by(c, x):                                  # c times x over the integers, for a challenge c
    return sum(int(c[i])*np.concatenate([-x[..., 256-i:], x[..., :256-i]], -1) for i in np.flatnonzero(c))
class Abort(Exception): pass
class Group:
    def __init__(g, N, f, T, code, seed, law=4):
        g.N, g.f, g.S, g.code, g.seed = N, f, list(range(1, T+1)), code, seed; g.P = list(range(1, N+1)); g.sets = list(itertools.combinations(g.P, f))
        def p2(U, j):
            r = 1
            for u in U: r = int(MUL[MUL[r, j ^ u], inv2(u)])
            return r
        def pq(U, j):
            r = 1
            for u in U: r = r*(u-j)*pow(u, -1, Q) % Q
            return r
        g.p2 = {U: np.array([p2(U, j) for j in g.P], np.uint8) for U in g.sets}; g.pq = {U: np.array([pq(U, j) for j in g.P]) for U in g.sets}
        r = R('key', seed); rho = r.bytes(32); g.A = expand_a(rho); g.s1 = np.rint(r.normal(0, 64, (L, 256))).astype(np.int64); g.s2 = r.integers(-law, law+1, (K, 256))
        g.t = (g.mv(g.s1) + g.s2) % Q; g.t1, _ = power2round(g.t); g.pk = pk_encode(rho, g.t1)
        co = r.integers(0, PZ, (f, L, 256)); g.sh1 = [(g.s1 + sum(co[d]*pow(j, d+1, PZ) % PZ for d in range(f))) % PZ for j in g.P]; g.sh2 = g.share(g.s2, 's2')
        g.Kv = {v: R('tagkey', seed, v).integers(0, Q, (9, K, 256)) for v in g.S}     # nine rows over F_q stand for one element of F_(q^11)
    def mv(g, x): return intt(mat(g.A, ntt(x % Q)))
    def res(g, lab, shape, known=None):          # a residue from seeds: its points and its value
        pts = np.zeros((g.N,) + shape, np.int64); val = np.zeros(shape, np.int64)
        for U in g.sets:
            if known in U: continue
            x = R(g.seed, U, lab).integers(0, Q, shape); val = (val + x) % Q; pts = (pts + g.pq[U].reshape((-1,) + (1,)*len(shape))*x) % Q
        return pts, val
    def share(g, v, lab): p, m = g.res(lab, v.shape); return (p + (v - m)) % Q
    def bit(g, lab, m, known=None):
        pts = np.zeros((g.N, m), np.uint8); val = np.zeros(m, np.uint8)
        for U in g.sets:
            if known in U: continue
            x = R(g.seed, U, lab).integers(0, 2, m, dtype=np.uint8); val ^= x; pts ^= g.p2[U][:, None]*x
        return pts, val
    def lag2(g, S):
        o = {}
        for j in S:
            r = 1
            for u in S:
                if u != j: r = int(MUL[MUL[r, u], inv2(u ^ j)])
            o[j] = r
        return o
    def lagq(g, S, p=Q): return {j: int(np.prod([u*pow(u-j, -1, p) % p for u in S if u != j], dtype=object) % p) for j in S}
    def open2(g, w, S): l = g.lag2(S); return np.bitwise_xor.reduce([MUL[l[j], w[j-1]] for j in S])
    def pads(g, S, mod, shape, *view):            # view: one for all, or a dict of views
        v = lambda j: view[-1][j] if isinstance(view[-1], dict) else view[-1]
        return {i: sum((1 if i < j else -1)*R('pad', g.seed, min(i, j), max(i, j), view[:-1], v(i)).integers(0, mod, shape) for j in S if j != i) % mod for i in S}
def prepare(g, rid, b=16, r=10, ties={}, flip=None, link='own', check=True, old=None):
    N, f, kx = g.N, g.f, max(g.code).bit_length(); m = n//kx; pl = b+4; a = {'rid': rid}; ctr = [0]; l2 = g.lag2(g.P)
    y = {j: np.rint(R('y', g.seed, j, (old or rid) if j not in g.S else rid).normal(0, 120000/N**.5, (L, 256))).astype(np.int64) for j in g.P}
    yp = {j: np.rint(R('yp', g.seed, j, rid).normal(0, 600, (K, 256))).astype(np.int64) for j in g.P}
    msg = {j: ((g.mv(y[j]) + yp[j]) % Q).reshape(kx, m) for j in g.P}; xs = np.zeros((N, kx, m), np.int64)
    dealers = g.P[N-len(g.code):]; wires = {}; sums = np.zeros(9, np.int64); RV = {J: g.res((rid, 'R', J), (m,), J) for J in dealers}; use = np.ones(m, np.int64)
    for J, d in ties.items(): use &= (RV[J][1] - d >= 0) & (RV[J][1] - d < Q)      # cheaters skip the places where a residue would wrap
    for J, col in zip(dealers, g.code):          # a dealer's summand: a residue from seeds, 23 bits entered, four free bits on top
        p, val = RV[J]; F = pre(val - use*ties.get(J, 0)); w = []
        for i in range(23-b, 23): mp, mv_ = g.bit((rid, 'F', J, i), m, J); w.append(mp ^ (mv_ ^ (F >> i & 1).astype(np.uint8)))
        al = np.zeros(m, np.int64)
        for i in range(4): mp, mv_ = g.bit((rid, 'a', J, i), m, J); w.append(mp); al += mv_.astype(np.int64) << i
        sums += [(R('coin', rid, t, J if link == 'own' else 0).integers(0, Q, m)*((gamma(F) - val) % Q) % Q).sum() % Q for t in range(9)]      # weights of its own for each dealer
        wires[J] = w
        for s in range(kx):
            if col >> s & 1: msg[J][s] = (msg[J][s] - (Q*al + val)//16) % Q; xs[:, s] = (xs[:, s] + p) % Q
    if link and (sums % Q).any(): raise Abort('link')
    U = [tuple(J for J, c in zip(dealers, g.code) if c >> s & 1) for s in range(kx)]; X0 = [R(g.seed, U[s], rid, 'X0', s).integers(0, 16*Q, m)*(len(U[s]) == f) for s in range(kx)]
    for s in range(kx): j = min(set(g.P) - set(U[s])); msg[j][s] = (msg[j][s] - X0[s]//16) % Q
    pad = g.pads(g.P, Q, (kx, m), rid, 'sum', 0); D = sum(((msg[j] + pad[j]) % Q >> (23-r) << (23-r)) + 2**(22-r) for j in g.P) % Q
    def show(prod):
        ctr[0] += 1; mp, _ = g.bit((rid, 'mask', ctr[0]), m); e = np.bitwise_xor.reduce([MUL[l2[j], prod[j-1] ^ mp[j-1]] & 1 for j in g.P])
        if flip and ctr[0] == flip[0]:
            if check: raise Abort('check')
            e[:flip[1]] ^= 1
        return mp ^ e
    def add(ops):
        out = []; car = []
        for i in range(pl):
            c = [o[i] for o in ops] + car; car = []; top = []
            while len(c) > 1:
                if i == pl-1: c = [np.bitwise_xor.reduce(c)]; break
                x, v = c.pop(), c.pop(); z = c.pop() if c else np.zeros_like(x); pr = (MUL[x ^ z, v ^ z], z); c.insert(0, x ^ v ^ z)
                if i == pl-2: top.append(pr)
                else: car.append(show(pr[0]) ^ pr[1])
            if top: car = [show(np.bitwise_xor.reduce([p for p, _ in top])) ^ np.bitwise_xor.reduce([z for _, z in top])]
            out.append(c[0])
        return out
    grp = {v: [wires[J] for J, c in zip(dealers, g.code) if c == v] for v in set(g.code)}
    grp = {v: ([add(w)] if len(w) > 1 and v & (v-1) else w) for v, w in grp.items()}; w1 = []; a['arc'] = np.zeros((kx, m), np.int64)
    for s in range(kx):
        X = (X0[s] + 16*D[s] + 8*G) % (16*Q); I = (X//Q << b) + (pre(X % Q) >> (23-b))
        if len(U[s]) == f: w0 = [g.p2[U[s]][:, None]*(I >> i & 1).astype(np.uint8) for i in range(pl)]; xs[:, s] = (xs[:, s] + g.pq[U[s]][:, None]*(X0[s] % Q) + 16*D[s] + 8*G) % Q
        else:                                    # a row with f + 1 ones: a public summand at the start of a cell, whose arc is added after w1 opens
            F = pre(X % Q) >> (27-r) << (27-r); a['arc'][s] = X//Q; xs[:, s] = (xs[:, s] + gamma(F)) % Q
            w0 = [np.tile((F >> (23-b) >> i & 1).astype(np.uint8), (N, 1)) for i in range(pl)]
        w1.append(add([w for v in grp if v >> s & 1 for w in grp[v]] + [w0])[b:])
    a['w1'] = [np.concatenate([w1[s][i] for s in range(kx)], 1) for i in range(4)]; a['x'] = xs.reshape(N, K, 256); a['y'] = y; a['shows'] = ctr[0]/kx
    lq = g.lagq(g.S); a['xv'] = sum(lq[j]*a['x'][j-1] % Q for j in g.S) % Q; a['cut'] = (f + 1, f*(-(-Q >> b)) + f + 1)
    return a
def top(g, a, views, keyed=True):
    l = g.lag2(g.S); out = 0
    for i in range(4):
        p = g.pads(g.S, 2, (n,), a['rid'], 'top', i, views if keyed else 0)
        out = out + (np.bitwise_xor.reduce([(MUL[l[j], a['w1'][i][j-1]] & 1) ^ p[j].astype(np.uint8) for j in g.S]).astype(np.int64) << i)
    return ((out + a.get('arc', np.zeros(1, np.int64)).ravel()) % 16).reshape(K, 256)
def sign(g, a, msg, m, lie=False, tags=True):
    mu = message_rep(g.pk, msg); w1 = top(g, a, msg); ct = challenge(mu, w1); c = sample_in_ball(ct); ch = ntt(c); lq = g.lagq(g.S); lz = g.lagq(g.S, PZ)
    p = g.pads(g.S, Q, (K, 256), a['rid'], 'low', msg); psi = sum(lq[j]*((a['x'][j-1] - 16*times(ch, g.sh2[j-1])) % Q) % Q + p[j] for j in g.S) % Q
    lo, hi = a['cut'][1] + 16*m, Q - a['cut'][0] - 16*m; true = psi.min() >= lo and psi.max() < hi; told = np.clip(psi, lo, hi-1) if lie else psi
    if told.min() < lo or told.max() >= hi: return None
    if tags:
        for v in g.S:
            tag = ((g.Kv[v]*ntt(a['xv']) % Q).sum((1, 2)) - 16*((g.Kv[v]*ntt(g.s2 % Q) % Q).sum(1) % Q*ch % Q).sum(1)) % Q
            if ((g.Kv[v]*ntt(told) % Q).sum((1, 2)) % Q != tag).any(): raise Abort('tag')
    H = [j for j in g.P if j not in g.S]; hand = {(j, i): R('hand', g.seed, j, i, a['rid']).integers(0, PZ, (L, 256)) for j in H for i in g.S}
    p = g.pads(g.S, PZ, (L, 256), a['rid'], 'z', (msg, ct)); delta = sum(a['y'][j] - sum(hand[j, i] for i in g.S) for j in H)
    z = centre(delta + sum((a['y'][i] + sum(hand[j, i] for j in H) + by(c, lz[i]*g.sh1[i-1] % PZ) + p[i]) % PZ for i in g.S), PZ)
    zt = sum(a['y'].values()) + by(c, g.s1); assert ((z - zt) % PZ == 0).all()      # a sum beyond the range wraps, shows less and fails at the verifier
    v = (g.mv(zt) - times(ch, g.t)) % Q    # the key-free w1: X0 is psi modulo q and lies near 16 v + 8G
    X = (16*v + 8*G + centre((psi - 16*v - 8*G) % Q)) % (16*Q); sim = X//Q
    ok = None
    if abs(z).max() < G1 - BETA:
        h = high_bits(g.mv(z) - times(ch, g.t1 << D)) != w1
        if h.sum() <= OMEGA:
            try: mldsa.MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig_encode(ct, z, h), msg); ok = True
            except Exception: ok = False
    return dict(ok=ok, true=true, b=centre(w1 - sim, 16), psi=psi, e=times(ch, g.s2), z=zt, ch=ch, hints=int((high_bits(g.mv(zt) - times(ch, g.t1 << D)) != w1).sum()))
def run(g, count, m, prep={}, on={}, tag=''):
    st = dict(attempts=0, released=0, signed=0, refused=0, false_lifts=0, failed_released=0, aborts=0); rows = []; t = 0
    while st['signed'] < count and st['attempts'] < 12*count:
        t += 1; st['attempts'] += 1
        try: a = prepare(g, (tag, t), **prep); r = sign(g, a, b'm%d' % t, m, **on)
        except Abort: st['aborts'] += 1; continue
        st['shows'] = a['shows']
        if r is None: continue
        st['released'] += 1; st['signed'] += r['ok'] is True; st['refused'] += r['ok'] is False; st['false_lifts'] += int((r['b'] != 0).sum()); st['failed_released'] += not r['true']; rows.append((a, r))
    return st, rows
def coarse(g, rid, msg, b=7, wide=9000, masked=True):
    """The smoothed rounding: free summands, one sum of indices, the adder, and a release with no test."""
    N, pl = g.N, b+4; l2 = g.lag2(g.P); ctr = [0]; mod = 1 << pl
    y = {j: np.rint(R('y', g.seed, j, rid).normal(0, 120000/N**.5, (L, 256))).astype(np.int64) for j in g.P}
    W = {j: ((g.mv(y[j]) + np.rint(R('yp', g.seed, j, rid).normal(0, wide/N**.5, (K, 256))).astype(np.int64)) % Q).ravel() for j in g.P}
    I = {j: ((W[j] << pl) + Q//2)//Q % mod for j in g.P}; term = dict(I); U = tuple(g.P[N-g.f:]); ops = []
    for J in U:
        w = [g.bit((rid, 'F', J, i), n, J) for i in range(pl)]; ops.append([p for p, _ in w]); term[J] = term[J] - sum(v.astype(np.int64) << i for i, (_, v) in enumerate(w))
    F0 = R(g.seed, U, rid, 'F0').integers(0, mod, n)*masked; term[1] = term[1] - F0
    pad = g.pads(g.P, mod, (n,), rid, 'sum', 0); Dd = sum((term[j] + pad[j]) % mod for j in g.P) % mod
    X = (F0 + Dd + (1 << b-1)) % mod; ops.append([g.p2[U][:, None]*(X >> i & 1).astype(np.uint8) for i in range(pl)])
    def show(p): ctr[0] += 1; mp, _ = g.bit((rid, 'mask', ctr[0]), n); return mp ^ np.bitwise_xor.reduce([MUL[l2[j], p[j-1] ^ mp[j-1]] & 1 for j in g.P])
    out, car = [], []
    for i in range(pl):
        c = [o[i] for o in ops] + car; car = []; tp = []
        while len(c) > 1:
            if i == pl-1: c = [np.bitwise_xor.reduce(c)]; break
            x, v = c.pop(), c.pop(); z = c.pop() if c else np.zeros_like(x); pr = (MUL[x ^ z, v ^ z], z); c.insert(0, x ^ v ^ z)
            if i == pl-2: tp.append(pr)
            else: car.append(show(pr[0]) ^ pr[1])
        if tp: car = [show(np.bitwise_xor.reduce([p for p, _ in tp])) ^ np.bitwise_xor.reduce([z for _, z in tp])]
        out.append(c[0])
    w1 = top(g, dict(rid=rid, w1=out[b:]), msg); exact = ((sum(I.values()) + (1 << b-1)) % mod >> b).reshape(K, 256)
    ct = challenge(message_rep(g.pk, msg), w1); ch = ntt(sample_in_ball(ct)); z = sum(y.values()) + times(ch, g.s1); h = high_bits(g.mv(z) - times(ch, g.t1 << D)) != w1
    seen = ((Dd - (term[U[0]] - I[U[0]]) - (term[U[1]] - I[U[1]]) - sum(I.values())) % mod == 0).mean()     # both dealers corrupt: does D show the sum of the indices?
    if abs(z).max() >= G1 - BETA or h.sum() > OMEGA: return None, (w1 == exact).all(), ctr[0], seen
    mldsa.MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig_encode(ct, z, h), msg); return True, (w1 == exact).all(), ctr[0], seen
def three(count, point, b=15, r=10, m=196):
    """Three parties with pieces of their own. The dealer follows the protocol, and reads bounds on c s2 from its points, its term and the signature."""
    rng = R('three', point); rho = rng.bytes(32); A = expand_a(rho); mv = lambda x: intt(mat(A, ntt(x % Q)))
    s1 = np.rint(rng.normal(0, 64, (L, 256))).astype(np.int64); s2 = rng.integers(-4, 5, (K, 256)); t = (mv(s1) + s2) % Q; t1, _ = power2round(t); pk = pk_encode(rho, t1)
    sh = 23 - r; cen = lambda v: (v % Q >> sh << sh) + (1 << sh-1); idx = lambda X: (X << b)//Q; lo = -(-Q >> b) + 16*m; hi = Q - lo; signed = 0; out = []; grid = 16*(np.arange(2048) << sh) + 16*(1 << sh)
    for k in range(count):
        y = np.rint(rng.normal(0, 120000/3**.5, (3, L, 256))).astype(np.int64); yp = np.rint(rng.normal(0, 600, (3, K, 256))).astype(np.int64); W = (mv(y) + yp) % Q      # D, E1, E2
        XA, XB, X0 = rng.integers(0, 16*Q, (3, K, 256)); X0 = X0*point; pA, pB, pC = rng.integers(0, Q, (3, K, 256))
        dD = W[0] - XA//16 - XB//16 + pA + pB; TD = cen(dD); XC = (X0 + 16*(TD + cen(W[1] - X0//16 - pA + pC) + cen(W[2] - pB - pC)) + 8*G) % (16*Q)
        w1 = ((idx(XA) + idx(XB) + idx(XC) + 1) >> b) % 16; msg = b'm%d' % k; ct = challenge(message_rep(pk, msg), w1); ch = ntt(sample_in_ball(ct)); e = times(ch, s2); psi = (XA + XB + XC - 16*e) % Q
        if psi.min() < lo or psi.max() >= hi: continue
        z = y.sum(0) + times(ch, s1); h = high_bits(mv(z) - times(ch, t1 << D)) != w1
        if abs(z).max() >= G1 - BETA or h.sum() > OMEGA: continue
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg); signed += 1
        known = (XA + XB + 16*TD + 8*G) % (16*Q); guess = (16*((mv(z) - times(ch, t)) % Q + yp[0] + centre(TD - dD)) + 8*G) % (16*Q); far = 16*(8192 + 3600)
        for i, j in zip(*np.nonzero(abs(centre(guess)) < far + lo + 800)):
            X = (known[i, j] + grid) % (16*Q); c = X[(abs((X - guess[i, j] + 8*Q) % (16*Q) - 8*Q) <= far) & (X//Q == w1[i, j])] % Q
            if len(c) == 0 or c.max() - c.min() > 48: continue      # one point of the grid is left
            if abs(c.max() - lo) < 720: out.append(((c.max() - lo)//16, int(e[i, j])))
            if abs(hi - c.min()) < 720: out.append(((hi - 1 - c.min())//16, int(-e[i, j])))
    return signed, len(out), sum(e > d for d, e in out)
if __name__ == '__main__':
    res = []
    def say(name, good, text): res.append(good); print('ok  ' if good else 'FAIL', name + ':', text, flush=True)
    g = Group(5, 2, 3, [1, 1], 1); st, rows = run(g, 60, 196); want = (1 - (32*196 + 2*128 + 6)/Q)**n
    say('3 of 5 signs', st['signed'] == 60 and st['refused'] == st['false_lifts'] == st['aborts'] == 0 and st['shows'] == 36, '%s; window %.2f (formula %.2f); hints %.1f' % (st, st['released']/st['attempts'], want, np.mean([r['hints'] for _, r in rows])))
    g11 = Group(11, 5, 6, [1,2,2,2,3,3,4,4,4,5,5], 2); st, _ = run(g11, 3, 196, dict(b=17))
    say('6 of 11 on a code with three outputs signs', st['signed'] == 3 and st['false_lifts'] == st['aborts'] == 0, str(st))
    g3 = Group(5, 2, 3, [1, 1, 1], 3); st, _ = run(g3, 30, 196)
    say('3 of 5 on a row with f + 1 ones and a public summand signs', st['signed'] == 30 and st['refused'] == st['false_lifts'] == st['aborts'] == 0, str(st))
    st, rows = run(g, 200, 196, dict(ties={5: 6000}, link=None), tag='t'); near = [(r['b'][k], r['e'][k]) for _, r in rows for k in zip(*np.nonzero(abs(r['psi'] - 6128) < 500))]
    up, dn = [np.mean([b != 0 for b, e in near if s*e > 8]) for s in (1, -1)]
    say('control, a false tie with no link: the cut lies in the window', st['signed'] == 200 and st['false_lifts'] > 20 and abs(up - dn) > 0.25, '%s; near the moved cut a lift is false at %.2f for c s2 > 8 and %.2f for c s2 < -8' % (st, up, dn))
    say('with the link', run(g, 3, 196, dict(ties={5: 6000}), tag='t')[0]['released'] == 0, 'no attempt is used')
    g2 = Group(5, 2, 3, [1, 1, 2, 2], 4); two = {2: 6000, 4: -6000}; st, _ = run(g2, 60, 196, dict(ties=two, link='shared'), tag='o')
    say('control, weights that name no dealer: two opposite ties cancel', st['signed'] == 60 and st['aborts'] == 0 and st['false_lifts'] > 10, str(st))
    st = run(g2, 3, 196, dict(ties=two), tag='o')[0]; say('with weights for each dealer', st['released'] == 0 and st['aborts'] == 36, 'no attempt is used')
    st, _ = run(g, 30, 196, dict(flip=(22, 200), check=False), tag='f'); say('control, a false gate with no check: the verifier accepts a w1 that no simulator makes', st['signed'] == 30 and st['false_lifts'] > 60, str(st))
    say('with the check', run(g, 3, 196, dict(flip=(22, 200)), tag='f')[0]['released'] == 0, 'no attempt is used')
    st, _ = run(g, 150, 196, on=dict(lie=True, tags=False), tag='l'); say('control, a false low part with no tag: refused attempts are released', st['failed_released'] > 80 and st['false_lifts'] > 2, str(st))
    st, _ = run(g, 10, 196, on=dict(lie=True), tag='l'); say('with tags', st['failed_released'] == 0 and st['aborts'] > 10, str(st))
    a = prepare(g, 'v'); tr = top(g, a, b'a'); split = {1: b'a', 2: b'b', 3: b'a'}
    say('two messages on one attempt', (top(g, a, split) == tr).mean() < 0.1 and (top(g, a, split, False) == tr).all(), 'w1 matches at %.3f of the places, and at %.3f if pads do not read the message (control)' % ((top(g, a, split) == tr).mean(), (top(g, a, split, False) == tr).mean()))
    out = []
    for old in (None, 'same'):
        z = []; t = 0
        while len(z) < 6:
            t += 1; a = prepare(g, ('r', old, t), old=old); r = sign(g, a, b'r%d' % t, 196)
            if r: z.append(r['z'] - a['y'][2] - a['y'][3] - times(r['ch'], g.s1))
        out.append(np.std([z[0] - z[1], z[2] - z[3], z[4] - z[5]])/2**.5/120000)
    say('control, a spent nonce of the helpers used again', abs(out[0] - 0.775) < 0.04 and abs(out[1] - 0.447) < 0.03, 'noise left %.2f of the width, against %.2f' % (out[1], out[0]))
    def rank(cols, k):
        piv = []
        for c in cols:
            for p in piv: c = min(c, c ^ p)
            if c: piv.append(c)
        return len(piv)
    code = [1,1,1,2,3,3,3,4,4,4,6,6,6]; sup = [tuple(j for j, c in enumerate(code) if c >> s & 1) for s in range(3)]
    low = lambda grp: min(rank([c for j, c in enumerate(code) if j not in C] + [1 << s for s in range(3) if grp and C == sup[s]], 3) for C in itertools.combinations(range(13), 6))
    say('the code for 7 of 13 keeps rank 3 for all 1,716 corrupt sets', low(True) == 3 and low(False) == 2, 'rank %d, and %d without the summands of the other parties (control)' % (low(True), low(False)))
    g = Group(5, 2, 3, [1, 1], 7); r = [coarse(g, t, b'c%d' % t) for t in range(100)]
    say('the smoothed rounding, 3 of 5', sum(x[0] is True for x in r) > 85 and all(x[1] for x in r) and r[0][2] == 18, '%d of 100 attempts sign, w1 is the top of the sum of indices in all, %d Shows' % (sum(x[0] is True for x in r), r[0][2]))
    a, c = r[0][3], coarse(g, 'x', b'x', masked=False)[3]
    say('two corrupt dealers', a < 0.01 and c == 1, 'they read the sum of indices at %.4f of the places, and at %.1f without the last summand (control)' % (a, c))
    a, c = three(3000, 1), three(3000, 0)
    say('three parties, control: with no point from seed C the dealer reads true bounds on c s2', c[1] >= 20 and c[2] == 0, '%d signatures verified, %d bounds, %d false' % c)
    say('with the point', a[0] > 700 and a[2] >= a[1]/4 > 0, '%d signatures verified, %d guesses, %d false' % a)
    print('%d of %d checks hold' % (sum(res), len(res))); sys.exit(0 if all(res) else 1)
