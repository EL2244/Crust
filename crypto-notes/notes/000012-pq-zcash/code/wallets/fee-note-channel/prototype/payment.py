# payment.py: the payment protocol on bytes: keys, addresses, memo, Check, Build, Issue. Not constant-time. baton = channel note, thin = short payment, fat = long payment, coin = single-use transparent input id, Kc = channel key.
import ledger as K, collections
from ledger import N, Z, ep
from functools import lru_cache
from Crypto.Cipher import AES
from Crypto.PublicKey import MLKEM
CLS = (0, 32, 128, 512); PS = MLKEM.ParamSet.ML_KEM_1024
class Fail(Exception): pass
num = lambda v, n: v.to_bytes(n, 'little'); un = lambda x: int.from_bytes(x, 'little')
def xor(a, b):
    if len(a) != len(b): raise Fail('len')
    return bytes(x ^ y for x, y in zip(a, b))
def split(x, *n):
    if sum(n) != len(x): raise Fail('len')
    return [x[sum(n[:i]):sum(n[:i + 1])] for i in range(len(n))]
def okek(ek):      # the input check on an encapsulation key (FIPS 203)
    return len(ek) == 1568 and all(un(ek[i:i+3]) & 4095 < 3329 and un(ek[i:i+3]) >> 12 < 3329 for i in range(0, len(ek) - 32, 3))
K.T.update(sk=240, se=241, sm=245, sc=246, sx=247, stx=248, sco=249, fl=251, fd=252, fr=253, fh=254, ff=255)
class Q: q = 4096; life = 103; A = 0; M = 192; g = 8; t = 8; mu = frozenset(); cls = 0; lazy = True; own = 2; lm = True; sess = True; clear = True; wid = True
has = lambda s: s in Q.mu; EL = 1734
VER = 6; PAR = N(VER, 1, 0, 49); H = K.H; W_ = lambda x: x.ljust(32, b'\0')      # VER: the format byte of this memo and address
Fd = lambda k, role, *x: H('fd', k, N(role), *x)
sk = lambda k, role, i=Z: H('sk', k, PAR, N(role), W_(i))
mask = lambda role, x, *ks, i=0: xor(x, b''.join(H('sx', *ks, N(role + 8 * (i + u))) for u in range(-(-len(x) // 32)))[:len(x)])
shut = lambda k, cm, e: mask(0, e[:10], k, cm) + mask(1, e[10:], k, cm)
rec = lambda ck, A, r: mask(7, r[:16], ck, A) + mask(7, r[16:], ck, A, i=1)
def F(k, nu): return Fd(Fd(k, 7), 0, W_(nu))[:8] if has('b3') else AES.new(Fd(k, 7), AES.MODE_ECB).encrypt(nu + bytes(8))[:8]
def cells(p):      # (gamma, ak's, rest) a cell, and whether the ring closes
    ac = p['acts']; c = -(-len(ac) // 4); s0 = un(p['co'][:8]); s = s0 - p['vbal']; owed = not (p['coin'] and p['gr'] == K.H('u', N(p['coin']))); o = []; rho = K.rho(p)
    for j in range(c):
        x = ac[4 * j:4 * j + 4]; z = 4 - len(x); last = j == c - 1; s += sum(a[3][0] if a[0] == 'sp' else -a[3] for a in x) - last * p['w']
        owed = owed and not any(a[0] == 'sp' and K.ncm(p['au'], a[3]) == p['gr'] for a in x)
        B = K.H('B', *[K.desc(p, a) for a in x], *[Z] * z, K.H('f', p['kF'], N(p['w'], p['cap'])) if last else Z)
        o.append((K.H('rng', p['ze'][j], N(0, c)), [K.ow(p['au'], b) for b in [a[1] for a in x] + p['fb'][:z]], K.H('L', B, rho, N(s % 2**64, owed, p['x1']))))
    return o, not owed and s % 2**64 == s0
cellA = lambda g, ak, rest: K.H('A', K.H('rk', g, *ak), rest)
def labels(p): o, ok = cells(p); return [cellA(*c) for c in o], ok
K.labels = labels; key = lambda k, a, j=Z: K.H('key', k, N(a), j)
@lru_cache(None)
def host(au, vr): nk, ik, ovk, ck = (sk(vr, i) for i in (9, 0, 1, 2)); return dict(au=au, vr=vr, nk=nk, nh=K.nh(nk), ik=ik, ovk=ovk, ck=ck)
def keys(sd): vr = key(sd, 4); return host(K.H('au', sd, K.H('hv', vr)), vr)
ivk = lambda k: {f: k[f] for f in ('au', 'nh', 'ik')}
cls = lambda ik, j: un(sk(ik, 5, j + num(Q.q, 4))) % Q.q
tk = lambda ik, u: sk(ik, 6, num(u, 4))      # the tag key of class u
pkOf = lambda au, bl, nh: K.H('pk', K.ow(au, bl), nh)
@lru_cache(4096)
def adr_(au, nh, ik, j, q): bl = sk(ik, 7, j); dk = MLKEM.MLKEMKey(param_set=PS, seed=sk(ik, 3, j) + sk(ik, 4, j)); return bl, dk, bytes([VER]) + pkOf(au, bl, nh) + j + tk(ik, cls(ik, j)) + dk.ek
adr = lambda k, j: adr_(k['au'], k['nh'], k['ik'], j, Q.q)
fp = lambda s: H('ff', PAR, s[1:])
def short(a):      # the compact address
    if a[:1] != bytes([VER]) or len(a) not in (65, 1649): raise Fail('address')
    return a if len(a) == 65 else a[:33] + H('fh', W_(a[33:49]), a[49:81], H('se', a[81:]))
def shown(sd, j):
    if len(j) != 16: raise Fail('index')
    return fp(short(adr(keys(sd), j)[2]))
def link(ovk, f): x = Fd(ovk, 1, f); return x, Fd(x, 2, f)
def cmOf(k, s, pad, w, t): r = H('fr', k, fp(s), W_(w), H('stx', t)); ka = K.H('k', r, s[1:33]); return r, ka, K.cm(ka, pad, un(w[:7]))
def rd(k, s, e, cm, pad):
    y = shut(k, cm, e); r, _, c = cmOf(k, s, pad, y[:10], y[10:])
    if c == cm or has('nocm'): return un(y[:7]), un(y[7:10]), y[10:], r
lb = lambda k, f: H('fl', k['ck'], f)
bw = lambda Kc, cm, x, i: Fd(Kc, 4 + i, cm, N(0 if has('xfree') else x))
def bat(k, s, cm, x, psi, v): f = fp(s); Kc = link(k['ovk'], f)[1]; return v, bw(Kc, cm, x, 0), lb(k, f), bw(Kc, cm, x, 1), psi      # a note = (v, nk, beta, rcm, psi)
def own(k, i, g, psi, v): j = W_(Fd(k['ck'], 7 + i, g)[:15] + bytes([128 + VER])); return v, key(k['vr'], 2, j), key(k['vr'], 1, j), Fd(k['ck'], 8 + i, g), psi
kap = lambda au, n: K.H('k', n[3], pkOf(au, n[2], K.nh(n[1])))
coin = lambda k, rest, i: Fd(k['ck'], 12, rest, N(i))
nn = lambda A, r: Fd(A, 6, N(r))
c8 = lambda x: bytes([x[0] & 1]) + bytes(7) if has('nu1') else x[:8]      # nu1: one-bit nonces and prints (tests)
def geo(m, ml, n):      # thin text, entry length, f (0 unless filed)
    if len(m) < 64 or m[0] != VER: return None
    a, e, f = CLS[m[1] & 3], EL + CLS[m[1] >> 2 & 3], un(m[2:4])
    return a, e, f if f <= n and 0 <= ml - 64 - a - f * e < 32 else 0
def want(k, p, to, pl, x, thin, memo=True):      # to = (address, text); pl = places of the payees, then of the change; gives the kappas, the fee note's, the memo
    rho = K.rho(p); ac = p['acts']; pad = lambda a: K.H('pad', rho, ac[a][5]); ns = []; ovk = k['ovk']
    for i, ((a, t), u) in enumerate(zip(to, pl)):
        s = short(a); f = fp(s); chi, Kc = link(ovk, f); d = pad(u); kk = Fd(Kc, 3, d); w = num(ac[u][3], 7) + num(x * (i == 0), 3); _, ka, cm = cmOf(kk, s, d, w, t); ns.append((a, s, f, chi, Kc, ka, cm, shut(kk, cm, w + t), num(u, 2)))
    if (x or thin) and not ns: raise Fail('no lead')
    g = pad(pl[-1]); ks = [n[5] for n in ns] + [kap(k['au'], own(k, 1, g, g, 0))]; kF = kap(k['au'], bat(k, ns[0][1], ns[0][6], x, Z, 0) if x else own(k, 3, g, Z, 0))
    if not memo: return ks, kF
    c = cells(p)[0][-1]; A = cellA(*c); fat = []
    for r, (a, s, f, chi, Kc, ka, cm, e, u) in enumerate(sorted(ns[thin:], key=lambda y: (not (x and y is ns[0]), un(Fd(k['ck'], 13, y[6])))), 1):
        if len(a) != 1649 or not okek(a[81:]): raise Fail('address')
        Nr = nn(A, r); shared, ct = MLKEM.MLKEMKey(param_set=PS, ek=a[81:])._encaps(H('sm', ovk, f, cm))
        fat.append(F(a[49:81], c8(Nr)) + mask(2, a[33:49], a[49:81], Nr) + mask(6, u, shared, Nr) + mask(2, u, ovk, Nr) + e[:10] + mask(4, K.ow(k['au'], lb(k, f)), Kc, cm) +
                   mask(3, chi, cm, shared, H('sc', ct)) + mask(5, s[1:], ovk, cm) + e[10:] + ct)
    if p['coin'] and not has('noown'): fat.append(F(k['ck'], c8(nn(A, len(fat) + 1))).ljust(len(fat[0]) if fat else EL, b'\0'))
    th = mask(7, ns[0][8], ns[0][4], A) + ns[0][7] if thin else mask(7, bytes(2), k['ck'], A, i=2) + mask(7, bytes(10), k['ck'], A, i=3); L = {len(e) - EL for e in fat} or {0}
    if len(L) > 1 or min(L) not in CLS or len(th) - 12 not in CLS: raise Fail('text')
    m = [bytes([VER, CLS.index(len(th) - 12) + 4 * CLS.index(min(L))]) + num(len(fat), 2), th[:12], rec(k['ck'], A, num(p['w'], 7) + num(ac[pl[-1]][3], 7) + num(pl[-1], 2) + c[2]), th[12:], b''.join(fat)]
    return ks, kF, m + [bytes(-sum(map(len, m)) % 32)]
def enc_ev(to, pl, x, e): return num(len(to), 2) + num(x, 3) + bytes([bool(e)]) + b''.join(num(u, 2) for u in pl) + b''.join(bytes([CLS.index(len(t)) + 4 * (len(a) > 65)]) + a + t for a, t in to) + (e or b'')
def dec_ev(s):
    n = un(s[:2]); o = 8 + 2 * n; to = []
    for _ in range(n): c = un(s[o:o + 1]); a, t = (65, 1649)[c >> 2 & 1], CLS[c & 3]; to.append((s[o + 1:o + 1 + a], s[o + 1 + a:o + 1 + a + t])); o += 1 + a + t
    r = to, [un(s[6 + 2 * i:8 + 2 * i]) for i in range(n + 1)], un(s[2:5]), s[o:]
    if len(s) - o not in (0, 259) or enc_ev(*r) != s: raise Fail('evidence')
    return r
def check(sd, p, ev):      # a switch c-NAME turns one test off; e = cm' 32 | x' 3 | gamma | four ak | beta | rest'
    k = keys(sd); to, pl, x, e = dec_ev(ev); m = p['memo']; ac = p['acts']
    def t(s, b):
        if not (b or has(s)): raise Fail(s)
    t('frame', p['au'] == k['au'] and all(a[0] == 'sp' and a[1] == a[3][2] and a[3][0] <= K.MAX or a[0] == 'out' and a[3] <= K.MAX for a in ac) and p['cap'] <= p['w'] <= K.MAX and
      sum(a[3][0] if a[0] == 'sp' else -a[3] for a in ac) - p['w'] <= p['vbal'] and sorted(pl) == [i for i, a in enumerate(ac) if a[0] == 'out'])
    ks, kF, w = want(k, p, to, pl, x, bool(e))
    t('c-payee', [ac[u][4] for u in pl[:-1]] == ks[:-1]); t('c-change', ac[pl[-1]][4] == ks[-1]); t('c-layout', len(m) == sum(map(len, w))); o = 0
    for s, y in zip(('c-layout', 'c-slot', 'c-record', 'c-slot', 'c-entries', 'c-layout'), w): t(s, m[o:o + len(y)] == y); o += len(y)
    t('c-feenote', p['kF'] == kF); t('c-feecap', not x or p['w'] == p['cap'])
    if e:
        cm, x0, ga, ak, be, rest = split(e, 32, 3, 32, 128, 32, 32); A = cellA(ga, [ak], rest); b = bat(k, short(to[0][0]), cm, un(x0), 0, 0)
        t('c-chanspend', any(a[0] == 'sp' and (has('c-chankeys') or a[3][1:4] == b[1:4]) and (has('c-psi') or a[3][4] == A) for a in (ac if has('c-place') else ac[:1]))); t('c-ownkey', K.ow(k['au'], be) in split(ak, 32, 32, 32, 32)); t('c-watch', p['x1'] < un(x0) + has('c-watchedge'))
    return [(fp(short(a)), ac[u][3], tx) for (a, tx), u in zip(to, pl)]
def build(k, z, to, ins, cid, vin, vout, cap, em, x, e, w=None, top=None):      # to = (address, value, text), lead first
    w = cap if w is None else w; ch = sum(n[0] for n in ins) + vin - vout - sum(t[1] for t in to) - w; tw = [(a, t) for a, v, t in to]; n = len(ins) + len(to) + 1
    if ch < 0 or not (ins or cid): raise Fail('funds')
    y = H('sco', key(k['vr'], 3), z, *[N(v) for v in (cid, vin, vout, cap, w, em, len(ins), *(t[1] for t in to))], *(K.ncm(k['au'], i) for i in ins), enc_ev(tw, [0] * (len(to) + 1), x, e)); co = lambda i, j: H('sco', y, N(i, j))
    o = sorted(range(n), key=lambda i: co(9, i) * (i >= (bool(e) if top is None else top))); pl = [o.index(i) for i in range(len(ins), n)]; vs = [t[1] for t in to] + [ch]
    ac = [['sp', ins[i][2], co(0, i), ins[i]] if i < len(ins) else ['out', co(4, i), co(0, i), vs[i - len(ins)], Z, co(2, i)] for i in o]
    p = dict(au=k['au'], acts=ac, tr=co(1, 0), gr=K.H('u', N(cid)) if cid else K.ncm(k['au'], [a for a in ac if a[0] == 'sp'][0][3]), w=w, cap=cap, vbal=vout - vin, coin=cid, x1=em, co=co(1, 1), ze=[co(5, j) for j in range(-(-n // 4))], fb=[Z] * 3)
    ks, p['kF'] = want(k, p, tw, pl, x, bool(e), False)
    for u, a in zip(pl, ks): ac[u][4] = a
    rest = cells(p)[0][-1][2]; p['ze'][-1] = coin(k, rest, 0); b = (n - 1) // 4 * 4; p['fb'] = [coin(k, rest, 1 + i) for i in range(n - b, 4)]
    for u in pl: ac[u][1] = coin(k, rest, 1 + u - b) if u >= b else ac[u][1]
    p['memo'] = b''.join(want(k, p, tw, pl, x, bool(e))[2]); return p, enc_ev(tw, pl, x, e)
def issue(k, st, z):
    off = next(l for l in (st['used'] | st['paid'], st['paid'], set()) if len(l) < Q.q)
    for i in range(64 * Q.q):
        j = H('sco', k['ik'], z, N(i))[:16]; u = cls(k['ik'], j)
        if u not in off: break
    a = adr(k, j)[2]; return a, fp(short(a)), j, dict(st, used=st['used'] | {u})
