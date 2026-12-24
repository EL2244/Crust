# wallet.py: rows proved under the header, the reader (derive), Sync and Send as generators of queries
import io, os, struct, ctypes as C, numpy as np
from blake3 import blake3
from payment import *
RW = 1638; HF = '<HqII32s32sH'; rh = lambda ht, i, c: num(ht, 4) + num(i + (c << 21), 3); nch = lambda ml: -(-ml // 256)
front = lambda m, ml: set(range(min(nch(ml), nch(64 + CLS[m[1] & 3] if m else 0))))
span = lambda g, r: set(range((64 + g[0] + (r - 1) * g[1]) // 256, nch(64 + g[0] + r * g[1]))) | {0}
def unhd(rd, r=0):      # fields, A and chunks, opened to txid
    n, vb, br, till, cid, pub, ml = struct.unpack(HF, rd(84)); ml *= 32; A = rd(32); c = -(-n // 4); take = lambda: rd(32); dA = K.mroot('ta', c, {c - 1: A}, take); ch = {0: rd(min(256, ml))} if ml else {}; g = geo(ch.get(0, b''), ml, n)
    if r and not (g and (r <= g[2] or has('nofiled'))): raise ValueError
    for i in sorted((span(g, r) if r else front(ch.get(0), ml)) - {0}): ch[i] = rd(min(256, ml - 256 * i))
    dm = K.mroot('tm', nch(ml), {i: K.H('mm', x) for i, x in ch.items()}, take) if ml else Z; a = r and 64 + g[0] + (r - 1) * g[1]
    return dict(n=n, ml=ml, A=A, m=ch[0] if r else b''.join(ch.values())), K.msg(dict(n=n, vbal=vb, br=br, till=till, coin=un(cid), pub=pub, ml=ml, memo=b'', dA=dA), dm), r and b''.join(ch[i] for i in sorted(ch) if i >= a // 256)[a % 256:][:g[1]]
def unrow(kind, rec, hd):      # S row: [(head or part, pairs)]; ent: (head, r, entry)
    try:
        rd = io.BytesIO(rec).read; ht = un(rd(4)); c, i = divmod(un(rd(3)), 2**21); take = lambda: rd(32); o = []
        if kind == 'ent': r, sp, wide, x, fee, cf, dp = struct.unpack('<HIBIQ32s32s', rd(83)); t, tx, e = unhd(rd, r or 1 / 0); o = [(dict(t, ht=ht, x=x, fee=fee, cmF=cf, id=K.H('wtx', N(x, fee), cf, Z, tx, dp), sp=sp, wide=wide), r, e)]
        elif c == 3:
            j, n, hp, x, fee, cf, tx = struct.unpack('<HHIIQ32s32s', rd(84)); y = rd(64 * min(4, n - 4 * j)); dp = K.mroot('wt', -(-n // 4), {j: K.H('wc', y)}, take)
            o = [(dict(ht=ht, n=n, j=j, hp=hp, x=x, fee=fee, cmF=cf, tx=tx, id=K.H('wtx', N(x, fee), cf, Z, tx, dp), wide=1), {4 * j + a // 64: (y[a:a + 32], y[a + 32:a + 64]) for a in range(0, len(y), 64)})]
        else:
            for _ in range(c):
                ml, e0, l = struct.unpack('<HIH', rd(8)); t = K.dec(rd(l))[0]; m = t['memo']; t['ml'] = ml = 32 * ml; k = front(m, ml)
                if len(m) != min(ml, 256 * len(k)) or ml and not m: raise ValueError
                dm = K.mroot('tm', nch(ml), {a: K.H('mm', m[256 * a:256 * a + 256]) for a in k}, take) if ml else Z
                o.append((dict(ht=ht, n=t['n'], ml=ml, A=t['A'][-1], m=m, x=t['x'], fee=t['fee'], cmF=t['cmF'], id=K.wtxid(t, dm), e0=e0, wide=0, j=0), dict(enumerate(t['pairs']))))
        return o if has('nopath') or K.mroot('wb', hd[ht][2], {i + a: z[0]['id'] for a, z in enumerate(o)}, take) == hd[ht][1] else []
    except (ValueError, IndexError, KeyError, TypeError, ZeroDivisionError, struct.error): return []
L_ = C.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'libtrial.so')); L_.trial.restype = C.c_long
@lru_cache(64)
def tkeys(ik, ck, q): x = b''.join(Fd(tk(ik, u), 7) for u in range(q)) + (ck and Fd(ck, 7)); o = C.create_string_buffer(240 * (len(x) // 32)); L_.expand_all(x, len(x) // 32, o); return o
def trial(k, nu, cols):      # (row, key) pairs that pass on the bytes of tau that were read; key q is ck
    if has('b3'): return [(i, u) for i in range(len(nu) // 8) for u, y in enumerate([tk(k['ik'], u) for u in range(Q.q)] + [k[f] for f in k if f == 'ck']) if F(y, nu[8 * i:8 * i + 8])[:len(cols)] == bytes(c[i] for c in cols)]
    n = len(nu) // 8; tg = np.zeros((n, 8), np.uint8); ks = tkeys(k['ik'], k.get('ck', b''), Q.q); o = np.empty(2 * (4 * n + 64), np.int64)
    for i, c in enumerate(cols): tg[:, i] = np.frombuffer(c, np.uint8)
    h = L_.trial(ks, len(ks) // 240, nu, tg.tobytes(), C.c_long(n), C.c_uint64(256**len(cols) - 1), C.c_void_p(o.ctypes.data), C.c_long(len(o) // 2)); return o[:2 * h].reshape(-1, 2).tolist()
pdig = lambda p: blake3(num(p[0], 4) + num(len(p[1]), 4) + p[1] + p[2]).digest()      # clear prints of a window: first row, listed bundles a row, 8 B of place 0 each
def ldig(nu, cols, d=Z, pd=Z):
    for c in cols[::-1]: d = blake3(c + d).digest()
    return d if nu is None else blake3(nu + d + pd).digest()
def chain(ds, d=Z):
    for x in ds: d = blake3(d + x).digest()
    return d
till = lambda l: min(l['x'], ep(l['h']) + 2 + Q.life)
lkey = lambda l: K.H('mk', bw(l['K'], l['cm'], l['x'], 0), l['o'], bw(l['K'], l['cm'], l['x'], 1), l['A'])
@lru_cache(4096)
def kem(au, nh, ik, j, q, ct): _, dk, a = adr_(au, nh, ik, j, q); return short(a), dk._decaps(ct)      # compact address, shared key
acc = lambda s, shared, e, cm: Fd(mask(3, e[70:102], cm, shared, H('sc', e[-1568:])), 2, fp(s))
def step(k, Fa, s, t):      # one bundle; k = {ovk}: the outgoing view
    h, A, n, mm = t['ht'], t['A'], t['n'], t['m']; m = ep(h); out = 'ik' not in k; ho = 'ck' in k; g = geo(mm, t['ml'], n)
    def at(mk): y = K.Nf(mk, m); z = Fa.get(('nf', h, y)); return 0 if y in Fa.get(('cel', h, A, 0), ()) and any(l['mk'] == mk for l in s['lk']) else z[1] if z and z[0] == A else None
    es = [(r, Fa['ent', h, A, r], nn(A, r)) for r in range(1, 1 + (un(mm[2:4]) if g else 0)) if ('ent', h, A, r) in Fa]
    ins = {u: c for c, z in s['got'].items() if ho for u in [at(z['mk'])] if u is not None}; hit = [l for l in s['lk'] if at(l['mk']) == 0 and n >= 3 and l['h'] < h and (l['j'] is None or m <= l['x'])]
    s['spent'] |= set(ins.values()); s['old'] += [dict(l, end=h) for l in hit]; s['lk'] = [l for l in s['lk'] if not any(y['mk'] == l['mk'] for y in hit)]
    if not g: return
    ps = {r: [] if out else [u for _, u in trial(k, c8(Nr), [e[i:i + 1] for i in range(8)])] for r, e, Nr in es}; mine = out or ho and (ins or any(Q.q in u for u in ps.values()))
    lk = lambda sh, j, Kc, e, cm: dict(s=sh, j=j, K=Kc, o=mask(4, e[38:70], Kc, cm))
    jobs = [(mask(7, mm[4:6], l['K'], A), mm[6:16] + mm[64:64 + g[0]], l['j'], lambda cm, l=l: l) for l in hit]
    for r, e, Nr in es:
        ee = e[28:38] + e[166:-1568]
        for u in ps[r]:
            j = mask(2, e[8:24], tk(k['ik'], u), Nr)
            if u < Q.q: y = kem(k['au'], k['nh'], k['ik'], j, Q.q, e[-1568:]); jobs.append((mask(6, e[24:26], y[1], Nr), ee, j, lambda cm, e=e, j=j, u=u, y=y: (cls(k['ik'], j) == u or has('nocls')) and lk(y[0], j, acc(*y, e, cm), e, cm)))
        if mine and Q.q not in ps[r]: jobs.append((mask(2, e[26:28], k['ovk'], Nr), ee, None, lambda cm, e=e: (lambda sh: lk(sh, None, link(k['ovk'], fp(sh))[1], e, cm))(bytes([VER]) + mask(5, e[102:166], k['ovk'], cm))))
    cel = lambda q: ('cel', h, A, un(q) * (un(q) < n)); nd = [(cel(y[0]), y[2]) for y in jobs]
    if mine and ho: rc = rec(k['ck'], A, mm[16:64]); nd += [(cel(rc[14:16]), None)] + [(('ent', h, A, r), None) for r in range(1, g[2] + 1)] + [(('cel', h, A, u), None) for u in range(0, n if Q.lazy > Q.clear else 1, 4)]
    s['jobs'][h, A] = len(jobs) + bool(mine and ho); s['need'].update({y: j or s['need'].get(y) for y, j in nd if y not in Fa})
    def add(nt, cm, f=None, tx=b'', b=False): s['got'].setdefault(cm, dict(n=nt, h=h, fp=f, tx=tx, mk=ho and K.nmk(k['au'], nt), bat=b))
    for q, e, j, f in jobs:
        if cel(q) not in Fa: continue
        cm, pad = Fa[cel(q)]; l = f(cm); kk = l and Fd(l['K'], 3, pad); y = l and rd(kk, l['s'], e, cm, pad)
        if not y: continue
        if j: add((y[0], k.get('nk'), adr(k, j)[0], y[3], pad), cm, fp(l['s']), y[2]); s['paid'].add(cls(k['ik'], j))
        else: s['sent'].append((fp(l['s']), y[0], y[2], h))
        if y[1]: l = dict(l, cm=cm, x=y[1], A=A, h=h); l['mk'] = lkey(l); s['lk'] += [l] * all((y['mk'], y['j']) != (l['mk'], j) for y in s['lk'])
    if not (mine and ho and cel(rc[14:16]) in Fa): return
    cm, pad = Fa[cel(rc[14:16])]; w = max(0, un(rc[:7]) - t['fee']); rest = rc[16:]
    for a in (own(k, 1, pad, pad, un(rc[7:14])), own(k, 3, pad, A, w)):
        if K.ncm(k['au'], a) in (cm, t['cmF']): add(a, K.ncm(k['au'], a))
    for l in s['lk']:
        if l['j'] is None and l['A'] == A and K.ncm(k['au'], a := bat(k, l['s'], l['cm'], l['x'], A, w)) == t['cmF']:
            add(a, t['cmF'], b=till(l) + 1); b = (n - 1) // 4 * 4; bs = [s['got'][ins[b + i]]['n'][2] if b + i in ins else coin(k, rest, 1 + i) for i in range(4)]; os_ = [K.ow(k['au'], x) for x in bs]; ga = K.H('rng', coin(k, rest, 0), N(0, b // 4 + 1))
            if cellA(ga, os_, rest) == A: s['bats'].insert(0, (l, t['cmF'], l['cm'] + num(l['x'], 3) + ga + b''.join(os_) + bs[0] + rest))
def derive(k, Fa):
    s = dict(got={}, spent=set(), sent=[], lk=[], old=[], bats=[], paid=set(), need={}, jobs={})
    for y in sorted((y for y in Fa if y[0] == 'hd'), key=lambda y: y[1]): step(k, Fa, s, Fa[y])
    return s
def facts(line):      # the block reader's facts
    Fa = {}
    for b in line:
        for t in b.txs:
            A, m = t['A'][-1], t['memo']; g = geo(m, len(m), t['n']); Fa['hd', b.ht, A] = dict(t, ht=b.ht, A=A, ml=len(m), m=m[:768])
            for i, q in enumerate(t['pairs']): Fa['cel', b.ht, A, i] = q; Fa['nf', b.ht, q[ep(b.ht) - t['x']]] = (A, i)
            for r in range(g[2] if g else 0): Fa['ent', b.ht, A, r + 1] = m[64 + g[0] + r * g[1]:][:g[1]]
    return Fa
nil = lambda: dict(who=None, hdr=(), digs=[], F={}, aud=0, marked=set(), used=set(), paid=set(), locks=[], pend=[])
def stand(k, hh, st, birth):
    who = (k['ik'], k.get('ck'), birth); f = 0 if st['who'] != who else len(st['hdr']) if has('nohash') else next((i for i, (a, b) in enumerate(zip(st['hdr'], hh)) if a != b), min(len(hh), len(st['hdr'])))
    return dict(st, who=who, hdr=hh[:f], digs=st['digs'][:f // Q.g], F={y: z for y, z in st['F'].items() if y[1] < f}, aud=max(ep(birth), min(st['aud'], K.ix(f - 1))))
notes = lambda k, e, d: [(z['mk'], z['h'], min(e, z['bat'] - 1) if z['bat'] and Q.lazy else e, 1 + bool(z['bat'])) for c, z in d['got'].items() if 'ck' in k and c not in d['spent']] + [(l['mk'], l['h'], min(l['x'], e), 0) for l in d['lk'] if l['j'] and not Q.clear]
def heads(x):
    if not x or any(K.hdr(*b[:4]) != b[4] or b[0] != a for a, b in zip([Z] + [y[4] for y in x], x)): raise Fail('headers')
    return x[:len(x) // Q.g * Q.g]
Q.lim = 9680; lock = lambda p: [(K.ncm(p['au'], a[3]), p['x1'], p['tr']) for a in p['acts'] if a[0] == 'sp']
def prove(st, p):      # the wallet's part of proving: locks
    if any(l[0] == p['aux'] and l[2] != p['tr'] for l in st['locks']) and not has('noprove'): raise Fail('baton locked')
    return dict(st, locks=lock(p) + st['locks'])
def send(k, st, to, ins, cid, vin, vout, cap, z, birth=0, x0=False):
    hd = heads((yield [('hdr',)])[0]); tip = len(hd) - 1; d = derive(k, stand(k, tuple(x[4] for x in hd), st, birth)['F']); em = ep(tip) + 2
    cm = lambda n: K.ncm(k['au'], n); bs = [n for n in ins if K.nmk(k['au'], n) in {l['mk'] for l in d['lk']} and not has('sweep')]; ok = lambda c: has('nolock') or all(l[0] != c for l in st['locks'])
    fr = [b for b in d['bats'] if all(cm(n) == b[1] for n in bs) and b[0]['h'] + Q.A <= tip and b[1] not in d['spent'] and em < till(b[0]) and ok(b[1])]
    to = sorted(to, key=lambda t: H('sco', z, t[0], N(t[1]))); b = next(((t, y) for t in to for y in fr if y[0]['s'] == short(t[0])), None)
    if Q.sess:      # the send session: inputs and one baton in the open epochs and the newest file
        x = K.ix(tip - Q.A); ws = [[(m, K.Nf(K.nmk(k['au'], n), m)) for m in range(max(x - 1, 0), ep(tip) + 1)] for n in ins + ([d['got'][b[1][1]]['n']] if b and not bs else [])]; u = p2(len(ins) + len(to) + 2, 8)
        a = {y: z is not False for y, z in (yield from ask('file', grp(y for w in ws for y in w if y[0] < x), dict.fromkeys(range(x)[-1:], u))).items()}; a.update({y: z != -1 for y, z in (yield from ask('look', grp(y for w in ws for y in w if y[0] >= x), dict.fromkeys(range(x, ep(tip) + 1), u))).items()})
        if any(a[y] for w in ws[:len(ins)] for y in w): raise Fail('unmet')
        if b and any(a[y] for y in ws[-1]): b = None
    if b: to.remove(b[0]); to.insert(0, (b[1][0]['s'], *b[0][1:])); bs = [d['got'][b[1][1]]['n']]
    w = max([len(t[2]) for t in to[bool(b):]], default=0); to = to[:bool(b)] + [(a, v, t.ljust(w, b'\0')) for a, v, t in to[bool(b):]]
    if not ((len(bs) < 2 or has('many')) and (all(ok(cm(n)) for n in bs) or has('locked')) and (set(ins) - set(bs) or cid or has('alone'))): raise Fail('baton')      # one, unlocked, at place 0, beside a note or id
    p, ev = build(k, z, to, list(dict.fromkeys(bs + ins)), cid, vin, vout, cap, em, (2**24 - 1 if Q.clear else em + Q.life) if to and Q.life and not x0 else 0, b and b[1][2], None, len(bs)); t = K.publish(p, 0, 0); _, pl, x, _ = dec_ev(ev); g = t['pairs'][pl[-1]][1]; A = t['A'][-1]
    return dict(p, aux=bs and cm(bs[0])), ev, dict(st, locks=lock(p) + st['locks'], pend=st['pend'] + [(K.nmk(k['au'], n), em) for n in [own(k, 1, g, g, 0)] + [bat(k, short(to[0][0]), t['pairs'][pl[0]][0], x, A, 0) if x else own(k, 3, g, A, 0)]])

def tail(mu, k=0):      # least k with Pr[Poisson > k] < 2^-30
    from math import exp, lgamma, log
    while mu > 0 and sum(exp(-mu + j * log(mu) - lgamma(j + 1)) for j in range(k + 1, k + 99)) > 2**-30: k += 1
    return k
up = lambda n: -(-max(n, 1) // Q.cls) * Q.cls if Q.cls else max(8, 1 << (n - 1).bit_length())
p2 = lambda n, lo: max(lo, 1 << (n - 1).bit_length())
def ask(kind, by, pad={}, *x):      # by = {epoch: needs}; one trip; None = a dummy
    ms = sorted(m for m in {*by, *pad} if by.get(m) or pad.get(m)); a = (yield [(kind, m, by.get(m, []), max(pad.get(m, 0), len(by.get(m, []))), *x) for m in ms]) if ms else []
    if [len(y) for y in a] != [len(by.get(m, [])) for m in ms]: raise Fail('shape')
    return {(m, i): z for m, y in zip(ms, a) for i, z in zip(by.get(m, []), y)}
def grp(l): o = {}; [o.setdefault(m, []).append(x) for m, x in l]; return o
def sync(k, st, birth=0):
    hd = heads((yield [('hdr',)])[0]); hh = tuple(x[4] for x in hd); tip = len(hd) - 1; e = ep(tip); g = Q.g; s = stand(k, hh, st, birth); nw, b0 = len(hd) // g, birth // g; ds = s['digs']; n = max(len(ds), b0)
    shut = e if has('noaudit') else K.ix(tip - Q.A - Q.M)
    if 0 < n <= nw and not has('nodig') and (yield [('D', n)])[0] != chain(ds): ds = (yield [('digs', n)])[0]
    hs = [w for w in range(b0, nw) if w >= n or s['digs'][w:w + 1] != ds[w:w + 1]]; hs = list(range(hs[0], nw)) if hs and Q.clear and not has('norewind') else hs; ls, pr = (yield [('lst', hs, Q.t), ('prt', hs * Q.clear)]) if hs else ([], [])
    if len(ls) != len(hs) or any(len(nu) % 8 or [8 * len(c) for c in cs] != [len(nu)] * Q.t or len(nu) > Q.lim * g for _, nu, cs, _, _ in ls) or [pdig(p) for p in pr] != [x[4] for x in ls * Q.clear] or any(8 * sum(p[1]) != len(p[2]) for p in pr): raise Fail('list')
    cat = lambda f, t: np.concatenate([f(w, p) for w, p in zip(hs, pr)] + [np.zeros(0, t)]); pv = np.frombuffer(b''.join(p[2] for p in pr), np.uint64); pq = cat(lambda w, p: np.repeat(np.arange(p[0], p[0] + len(p[1])), np.frombuffer(p[1], np.uint8)), int); pw = cat(lambda w, p: np.full(len(p[2]) // 8, w), int)
    def tried(d):      # list mode: (epoch, word, window, row, list place)
        x = grp(((m, un(c8(y))), (y, l['h'], l.get('end', tip))) for l in d['lk'] + d['old'] * (not has('live')) if l['j'] for m in {ep(w * g) for w in hs} if Q.clear and ep(l['h']) <= m <= l['x'] for y in [K.Nf(l['mk'], m)])
        return [(ep(w * g), y, w, int(pq[i]), i) for i in np.flatnonzero(np.isin(pv, np.array([y[1] for y in x], np.uint64))).tolist() for w in [int(pw[i])] for y, h, z in x.get((ep(w * g), int(pv[i])), ()) if h < w * g + g - 1 and w * g <= z]
    off = np.cumsum([0] + [len(x[1]) // 8 for x in ls]); Fa = dict(s['F']); L = []
    for i in sorted({i for i, _ in trial(k, b''.join(x[1] for x in ls), [b''.join(x[2][c] for x in ls) for c in range(Q.t)])}):
        w = int(np.searchsorted(off, i, 'right')) - 1; i -= int(off[w]); y = (hs[w], ls[w][1][8 * i:8 * i + 8]); L.append((ep(y[0] * g), ls[w][0] + i, *y, bytes(c[i] for c in ls[w][2])))
    loc, prs, wc, owed, seen, met = {}, {}, {}, False, set(), {}
    full = lambda t: nch(len(t['m'])) >= len(front(t['m'], t['ml']))
    def head(t, x):      # a wide bundle's head, opened to the txid of its cell row
        try: r_ = io.BytesIO(x or b'').read; e0 = un(r_(4)); u, tx, _ = unhd(r_); return tx == t['tx'] and u['n'] == t['n'] and dict(t, e0=e0, **u)
        except (ValueError, IndexError, struct.error): return None
    def keep(t, sp, e0, pr={}):
        y = t['ht'], t['A']; loc[y] = sp, t['wide'], e0; prs.update({y + (u,): q for u, q in pr.items()}); wc.update({(ep(y[0]), q[ep(y[0]) - t['x']]): y + (u,) for u, q in pr.items() if 0 <= ep(y[0]) - t['x'] < 2 and full(t)})
        if len(t['m']) >= len(Fa.get(('hd', *y), t)['m']): Fa['hd', *y] = {f: t[f] for f in ('ht', 'A', 'n', 'ml', 'm', 'x', 'fee', 'cmF', 'id')}
        if 0 in pr and full(t): Fa['cel', *y, 0] = pr[0]
    P = tail(off[-1] * (Q.q + 1) / 256.**Q.t); a = yield from ask('ent', grp(y[:2] for y in L), {m: P + 1 for m in {ep(w * g) for w in hs}} if P else {}, hs and hs[0] * g)
    for m, p, w, nu, tb in L:
        z = [x for x in unrow('ent', a[m, p] or b'', hd) if x[0]['ht'] // g == w and c8(nn(x[0]['A'], x[1])) == nu and x[2][:Q.t] == tb and ((x[0]['ht'], x[0]['A'], x[1]) not in met or has('nodist'))]; owed |= not z
        for t, r, y in z:
            met[t['ht'], t['A'], r] = 1
            if trial(k, nu, [y[i:i + 1] for i in range(8)]): keep(t, t['sp'], p - r + 1); Fa['ent', t['ht'], t['A'], r] = y
    first = True; pad, did, again = {}, {}, ()      # Q.lm: the pads per turn (each turn: heads 2, runs 4; new notes 4; a cel read a job; no pad on ent)
    for _ in range(9 * tip + 99):
        d = derive(k, Fa); nd = {y: j for y, j in d['need'].items() if y not in seen}; go = {y: j for y, j in nd.items() if y[1:3] in loc}; seen |= set(go); jb = collections.Counter(ep(y[0]) for y in loc for _ in range(d['jobs'].get(y, 0) - did.get(y, 0)) if Q.lm); did = {y: max(did.get(y, 0), d['jobs'].get(y, 0)) for y in loc}
        if go or pad or jb:
            en = [(y, ep(y[1]), loc[y[1:3]][2] + y[3] - 1) for y in go if y[0] == 'ent']; a = yield from ask('ent', grp(y[1:] for y in en), pad, 0); pad = {}
            for y, m, p in en:
                z = [x[2] for x in unrow('ent', a[m, p] or b'', hd) if x[0]['id'] == Fa['hd', *y[1:3]]['id'] and (x[0]['ht'], x[1]) == y[1::2]]; owed |= not z
                if z: Fa[y] = z[0]
            ce = [(y, ep(y[1]), loc[y[1:3]][0] + loc[y[1:3]][1] * (y[3] // 4)) for y in go if y[0] == 'cel']; ph = {(m, p) for y, m, p in ce if y[1:] not in prs}
            a = yield from ask('row', grp(sorted(ph)), jb if Q.lm else collections.Counter(m for y, m, p in ce if Q.wid and go[y] or 0))
            for y, m, p in ce:
                for t, pr in unrow('S', a.get((m, p)) or b'', hd):
                    if t['id'] != Fa['hd', *y[1:3]]['id'] or t['ht'] != y[1] and not has('anyht'): continue
                    if t['wide'] and 0 in pr and not full(Fa['hd', *y[1:3]]): t = head(t, (yield from ask('hd', {m: [t['hp']]}))[m, t['hp']])
                    if t: keep({**Fa['hd', *y[1:3]], **t}, *loc[y[1:3]][::2], pr)
                if y[1:] in prs: Fa[y] = prs[y[1:]]
                else: owed = True
            continue
        nf = {(m, K.Nf(mk, m)): c for mk, h, x, c in notes(k, e, d) + [(mk, max(shut, e - 1) * K.P.E, e, 1) for mk, _ in s['pend'] * first] for m in range(max(s['aud'] if (mk, h) in s['marked'] else 0, ep(h)), x + 1)}
        nf.update({(ep(y[1]), y[2]): 3 for y, z in Fa.items() if y[0] == 'nf' and any(u[1:3] == (y[1], z[0]) for u in nd)}); nf.update({(ep(u[1]), Fa['cel', *u[1:3], 0][ep(u[1]) - Fa['hd', *u[1:3]]['x'] & 1]): 3 for u in nd if ('cel', *u[1:3], 0) in Fa and not has('noplace')}); nf = {y: c for y, c in nf.items() if y not in seen}
        ca = [y for y in nf if y in wc and not has('nocache')]; nf = {y: c for y, c in nf.items() if y not in ca and not (Q.lazy and c == 2 and y[0] >= shut)}; seen |= {*ca, *nf}
        for y in ca: Fa['nf', wc[y][0], y[1]] = wc[y][1:]
        pp = [y for y in tried(d) if y not in seen]; seen |= set(pp)
        if not (nf or first or pp or again):
            if ca: continue
            break
        cl = [] if has('noaudit') else [y for y in nf if y[0] < shut]; c = grp(cl); au = {*c, *range(s['aud'], shut)} if first and not has('noaudit') else (); op = range(max(shut, ep(birth)), e + 1) if first else ()
        fl = yield from ask('file', c, {m: up(len(c.get(m, []))) for m in au}); owed |= None in fl.values(); c = grp(y for y in nf if fl.get(y, True))
        lo = yield from ask('look', c, {**{m: p2(len(c.get(m, [])), 4) for m in [*c, *again] if Q.lm}, **dict.fromkeys(au, up(len(c.get(e, []))) if Q.lm else Q.own), **{m: up(len(c.get(m, []))) for m in op}}); again = op if Q.lm else (); owed |= any(p is None or p < 0 and (y in fl or nf[y] == 3) for y, p in lo.items())
        ht = {y: p for y, p in lo.items() if p is not None and p >= 0}; hp = dict.fromkeys([*au, *op], Q.own); hp.update({m: p2(u, 2) for m, u in collections.Counter(y[0] for y in [*ht, *pp] if Q.lm).items()})
        a = yield from ask('row', grp(sorted({(y[0], p) for y, p in ht.items()} | {y[:4:3] for y in pp})), hp); it = {}; yield from ask('run', {}, {m: 2 * u for m, u in hp.items() if Q.lm})      # leaf runs: padded reads only
        for y, p in ht.items():
            z = [(t, pr) for t, pr in unrow('S', a[y[0], p] or b'', hd) if ep(t['ht']) == y[0] and 0 <= y[0] - t['x'] < 2 and any(q[y[0] - t['x']] == y[1] for q in pr.values())]; owed |= not z
            if z: it[y] = z[0]
        for m, y, w, p, i in pp:
            z = [(t, r) for t, r in unrow('S', a[m, p] or b'', hd) if t['n'] >= 3 and 0 in r and 0 <= m - t['x'] < 2][int(i and pq[i - 1] == p and pw[i - 1] == w):][:1]      # a row lists one or two bundles
            z = [(t, r) for t, r in z if t['ht'] // g == w and c8(r[0][m - t['x']]) == c8(y) and (met.setdefault((t['ht'], t['id']), i) == i or has('nodist'))]; owed |= not z
            if z and z[0][1][0][m - z[0][0]['x']] == y: it[m, y, i] = z[0]; ht[m, y, i] = p; nf[m, y, i] = 0
        a = yield from ask('hd', grp(sorted({(y[0], t['hp']) for y, (t, _) in it.items() if t['wide']})), hp if Q.lm else collections.Counter(y[0] for y in it if Q.wid and not nf[y]))
        for y, (t, pr) in it.items():
            if t['wide'] and not (t := head(t, a[y[0], t['hp']])): owed = True; continue
            keep(t, ht[y] - t['j'], t['e0'], pr); Fa['nf', t['ht'], y[1]] = wc[y[:2]][1:]
        if first: pad = dict.fromkeys([*au, *op], Q.own // 2 * ('ck' in k and not Q.lm)); first = False
    else: raise Fail('fuel')
    s = dict(s, F=Fa, hdr=hh, paid=d['paid'], whole=not (owed or nd))
    if not (s['whole'] or has('noowe')): return d, s
    nw_ = {w: ldig(*x[1:]) for w, x in zip(hs, ls)}; mk = {z['mk'] for z in d['got'].values()}
    return d, dict(s, digs=[nw_.get(w) or (ds[w] if w < len(ds) else Z) for w in range(nw)], aud=shut, marked={y[:2] for y in notes(k, e, d)}, locks=[y for y in s['locks'] if shut <= y[1] + 1], pend=[y for y in s['pend'] if shut <= y[1] + 1 and y[0] not in mk])
