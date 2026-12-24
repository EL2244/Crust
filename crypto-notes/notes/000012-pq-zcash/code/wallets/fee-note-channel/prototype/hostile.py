# hostile.py: directed traces with junk payments, foreign memos, colliding prints and lying servers
from simulate import *
def start(*mu, **kw): small(mu=mu, clear=True, **{'life': 9, **kw}); s = World(1); s.mine([s.pay(w, 0, [], [], v) for w in range(3) for v in (500, 400, 300)]); return s, s.issue(2)
bal = lambda d: sum(z['n'][0] for c, z in d['got'].items() if c not in d['spent'])
cr = lambda d: sum(bool(z['fp']) for z in d['got'].values())
vals = lambda d: sorted(z['n'][0] for z in d['got'].values() if z['fp'])
# junk credits of value 0
s, a = start(); st = s.sync(2); n0 = len(notes(ky(2), ep(s.tip.ht), st['last']))
for i in range(12): v = s.pay(0, 0, [(a, 0, b'')], [0]); assert s.mine([v]) == [True]
[s.mine() for _ in range(40)]; st = s.sync(2); n1 = notes(ky(2), ep(s.tip.ht), st['last'])
print('junk keys asked before', n0, 'after 12 junk payments of 0 and 10 idle epochs', len(n1), 'all to the tip epoch', all(x[2] == ep(s.tip.ht) for x in n1))
# an approval under another memo (fee note and change on derived keys), then a Check-approved spend of its change
s, a = start(); k = ky(1); d = s.sync(1)['last']; b0 = bal(d); n = live(d)[0]
p, ev = build(k, s.z(), [], [n], 0, 0, 0, 2, 5, 0, None); p['memo'] = b'\x07' + s.R.randbytes(63); u = s.prove(s.press(0, p, ev, False)); print('other memo mined', s.mine([u]))
t = s.ver[u][4]; pl = dec_ev(ev)[1]; g = t['pairs'][pl[-1]][1]; ch = own(k, 1, g, g, n[0] - 2); assert K.ncm(k['au'], ch) == t['pairs'][pl[-1]][0]
p, ev = build(k, s.z(), [(s.adr[a][1], 3, b'')], [ch], 0, 0, 0, 2, 5, 0, None); u = s.prove(s.press(1, p, ev, False)); print('other memo check passed, mined', s.mine([u])); [s.mine() for _ in range(20)]
print('other memo balance', b0, '->', bal(s.sync(1, None)['last']), 'paid 3, fees 2, feemax 2')
# two junk channels whose next words share 8 bytes (stands for a 2^32 birthday search); true server
for same in (1, 0):
  for g_ in (1, 2):
    s, a = start(g=g_); [s.mine() for _ in range(g_ - 1)]; b = s.issue(2); c = s.issue(2)
    s.mine([s.pay(0, 0, [(a, 1, b'')], [0]), s.pay(0, 0, [(b, 1, b'')], [1])]); [s.mine() for _ in range(g_ - 1 + (len(s.tip.line) % g_))]
    d = s.sync(2)['last']; mks = {l['mk'] for l in d['lk'] if l['j']}; N0 = K.Nf
    K.Nf = lambda mk, x, N0=N0: (bytes(7) + bytes([x % 256]) + N0(mk, x)[8:]) if mk in mks else N0(mk, x)
    while len(s.tip.line) % g_: s.mine()
    u = [s.pay(0, 0, [(a, 1, b'')], [0]), s.pay(0, 0, [(b, 1, b'')], [1])]
    r = s.mine(u) if same else s.mine(u[:1]) + s.mine(u[1:])
    [s.mine() for _ in range(3)]; v = s.pay(1, 0, [(c, 7, b'')], [0]); s.mine([v]); [s.mine() for _ in range(3)]
    out = []
    for i in range(3): st = s.sync(2); out.append((st['whole'], len(st['digs']), sum(bool(z['fp']) for z in st['last']['got'].values()))); [s.mine() for _ in range(6)]
    st = s.sync(2, None); blk = sum(bool(z['fp']) for z in derive(ky(2), facts(s.tip.line))['got'].values())
    print('shared print same block', same, 'window', g_, 'mined', r, 'thin', [bool(dec_ev(s.ap[s.ver[x][5]][2])[3]) for x in u], '(whole, digests, credits)', out, 'restore', st['whole'], 'block reader', blk)
    K.Nf = N0
# valid chain: a liar serves a true row of a bundle with another ver and the same 8 bytes at the list place of an approved short payment
for g_ in (2,):
    s, a = start(g=g_); s.mine(); s.mine([s.pay(1, 0, [(a, 3, b'')], [0])]); s.mine(); s.mine()
    d = s.sync(2)['last']; mks = {l['mk'] for l in d['lk'] if l['j']}; k0 = ky(0); n = live(s.sync(0)['last'])[:2]
    for _ in range(99):
        p, ev = build(k0, s.z(), [], n, 0, 0, 0, 2, 5, 0, None)
        if p['acts'][0][0] == 'sp': break
    mks.add(K.nmk(k0['au'], p['acts'][0][3])); N0 = K.Nf
    K.Nf = lambda mk, x, N0=N0: (bytes(7) + bytes([x % 256]) + N0(mk, x)[8:]) if mk in mks else N0(mk, x)
    y = s.pay(1, 0, [(a, 50, b'')], [0]); p['memo'] = b'\x07' + bytes(63); z = s.prove(s.press(0, p, ev, False)); print('swapped row: mined', s.mine([y]), s.mine([z]), 'short', bool(dec_ev(s.ap[s.ver[y][5]][2])[3]), 'n of Z', s.ver[z][4]['n'], 'heights', s.tip.ht - 1, s.tip.ht)
    AY, AZ = s.ver[y][4]['A'][-1], s.ver[z][4]['A'][-1]
    class Sw(Srv):
        def one(q_, q):
            r = Srv.one(q_, q)
            if q[0] == 'row':
                S = q_.tab(q[1])[0]; zz = next((x for x in S if AZ in x), None)
                r = [zz if x and AY in x and zz else x for x in r]
            return r
    d, st = run(sync(ky(2), s.adv(2, 0)), Sw(s.tip)); print('liar: whole', st['whole'], 'credits', cr(d)); s.snap[2].append(dict(st, last=d))
    for i in range(3): [s.mine() for _ in range(8)]; st = s.sync(2); print('true, sync %d: whole' % (i + 1), st['whole'], 'credits', cr(st['last']))
    print('block reader', cr(derive(ky(2), facts(s.tip.line))), 'restore', cr(s.sync(2, None)['last'])); K.Nf = N0
def rep(nm, s, w=2):
    o = []
    for k in (0, 0, None):
        try: st = s.sync(w, k); o.append((st['whole'], cr(st['last']), bal(st['last'])))
        except Exception as e: o.append(repr(e))
        [s.mine() for _ in range(6)]
    d = derive(ky(w), facts(s.tip.line)); print(nm, o, 'block', cr(d), bal(d))
for mu in ((), ('wide',)):
  for nm, f in (('one word', lambda m: m[:32]), ('no memo', lambda m: b''), ('class 3, cut', lambda m: m[:1] + b'\x03' + m[2:64]), ('f = 9', lambda m: m[:2] + num(9, 2) + m[4:]), ('other ver', lambda m: b'\x07' + m[1:]), ('high class bits', lambda m: m[:1] + b'\xf0' + m[2:]), ('long', lambda m: m + bytes(32 * 300))):
    s, a = start(*mu); s.mine([s.pay(0, 0, [(a, 1, b'')], [0])]); s.sync(2); nt = live(s.sync(0)['last']); p, q = s.send(0, 0, [(a, 1, b'')], nt[:2]); p['memo'] = f(p['memo']); r = s.mine([s.prove(s.press(0, p, q, False))]); rep(('odd memo', mu, nm, r), s)
# two entries on one output with two readings
s, a = start(); nt = live(s.sync(0)['last']); b = s.issue(2); p, q = s.send(0, 0, [(a, 5, b''), (b, 5, b'')], nt[:1]); m = p['memo']; A = labels(p)[0][-1]
to, pl, x, _ = dec_ev(q); ad = to[0][0]; e1 = m[64:64 + 1734]; N2 = nn(A, 2); shared = adr(ky(2), ad[33:49])[1]._decaps(e1[-1568:])      # the key that the payer encapsulated
e2 = F(ad[49:81], N2[:8]) + mask(2, ad[33:49], ad[49:81], N2) + mask(6, num(pl[0], 2), shared, N2) + e1[26:38] + s.z() + e1[70:]; p['memo'] = m[:64 + 1734] + e2 + m[64 + 2 * 1734:]; r = s.mine([s.prove(s.press(0, p, q, False))]); rep(('two readings', r), s); print('watches', len([l for l in s.sync(2)['last']['lk'] if l['j']]))
# place = n
s, a = start(); nt = live(s.sync(0)['last']); p, q = s.send(0, 0, [(a, 5, b'')], nt[:1]); m = p['memo']; p['memo'] = m[:88] + num(un(m[88:90]) ^ dec_ev(q)[1][0] ^ 3, 2) + m[90:]; r = s.mine([s.prove(s.press(0, p, q, False))]); rep(('p = n', r), s)
# an ex-host marks a foreign bundle with a false record
s, a = start(); k = ky(2); p, q = build(ky(0), s.z(), [], [], s.cid(), 9, 0, 2, 5, 0, None); m = p['memo']; A = labels(p)[0][-1]; p['memo'] = m[:16] + rec(k['ck'], A, num(2, 7) + num(10**6, 7) + num(0, 2) + Z) + F(k['ck'], nn(A, 1)[:8]) + m[72:]; r = s.mine([s.prove(s.press(0, p, q, False))]); rep(('false mark', r), s)
# abandoned notes: one payee, a payment, then a burst of three
s, a = start(); s.mine([s.pay(1, 0, [(a, 1, b'')], [0])]); s.mine([s.pay(1, 0, [(a, 1, b'')], [i]) for i in range(3)]); d = s.sync(1)['last']; print('idle notes: unspent channel notes on one payee', len([b for b in d['bats'] if b[1] not in d['spent']]))
# a lie on the first digest: windows read by the liar's session and by the next true one
s, a = start(); [s.mine() for _ in range(30)]; s.sync(2)
class L1(Srv):
    def win(z, w): x = z.tab(ep(w * Q.g))[4][w]; return [x[0], x[1] + bytes(8), x[2] + bytes(8), *x[3:]] if w == 0 else x
tr = []; d, st = run(sync(ky(2), s.adv(2, 0)), L1(s.tip), tr); n1 = [len(q[1]) for r in tr for q in r if q[0] == 'lst']; s.snap[2].append(dict(st, last=d)); s.sync(2); n2 = [len(q[1]) for r in s.tr for q in r if q[0] == 'lst']; print('first digest: windows', len(s.tip.line), 'liar', st['whole'], n1, 'true', n2)
# true server: a later junk watch, never spent, has the print of the payer's channel note (2^32 search by the payer's host)
s, a = start(); s.mine([s.pay(1, 0, [(a, 3, b'')], [0])]); s.mine([s.pay(0, 0, [(a, 1, b'')], [0])])
d = s.sync(2)['last']; mks = {l['mk'] for l in d['lk'] if l['j']}; N0 = K.Nf; E0 = ep(s.tip.ht + 1)
K.Nf = lambda mk, x, N0=N0: (bytes(7) + bytes([x % 256]) + N0(mk, x)[8:]) if mk in mks and x == E0 else N0(mk, x)
y = s.pay(1, 0, [(a, 50, b'')], [0]); print('junk watch mined', s.mine([y]), 'short', bool(dec_ev(s.ap[s.ver[y][5]][2])[3]))
y = s.pay(1, 0, [(a, 60, b'')], [0]); print('junk watch mined', s.mine([y]), 'short', bool(dec_ev(s.ap[s.ver[y][5]][2])[3]))
for k in (0, 0, None): [s.mine() for _ in range(9)]; st = s.sync(2, k); print('true server, advice', k, 'whole', st['whole'], vals(st['last']))
print('block reader', vals(derive(ky(2), facts(s.tip.line))))
# close: an own channel note (young or old) at place 0 of a long bundle to another payee, beside a held note
for idle in (0, 40):
    s, a = start(life=3); b = s.issue(0); k = ky(1); s.mine([s.pay(1, 0, [(a, 3, b'')], [0], cap=9)]); [s.mine() for _ in range(idle)]; d = s.sync(1)['last']; bt = d['bats'][0]; n = d['got'][bt[1]]['n']; b0 = bal(d)
    for _ in range(99):
        p, q = build(k, s.z(), [(s.adr[b][1], 5, b'')], [n, live(d)[0]], 0, 0, 0, 2, ep(s.tip.ht) + 2, 2**24 - 1, None)
        if p['acts'][0][0] == 'sp' and p['acts'][0][3] == n: break
    r = s.mine([s.prove(s.press(1, p, q, False))]); o = [(st['whole'], bal(st['last']), len(st['last']['bats'])) for st in (s.sync(1), s.sync(1, None))]
    v = s.pay(1, None, [(b, 1, b'')], [0]); print('close idle', idle, r, b0, o, 'next short', bool(dec_ev(s.ap[s.ver[v][5]][2])[3]), s.mine([v]), 'payee', s.sync(2)['whole'], vals(s.sync(2)['last']))
# a liar hides two own sends from a stale copy; then one true Sync
for mu in ([], ['nocache'], ['wide']):
    small(E=16, life=9, mu=mu); s = World(1); s.mine([s.pay(1, 0, [], [], v) for v in (500, 400, 300)]); a = s.issue(2); old = s.sync(1)
    u = []
    for i in range(2): u.append(s.pay(1, None, [(a, 3, b'')], [0, 1])); s.mine(u[-1:])
    s.snap[1].append(old); x = s.sync(1, 0, dict(drop=[s.ver[v][4]['A'][-1] for v in u], only='look')); y = s.sync(1)
    try: r = s.mine([s.pay(1, 0, [(a, 1, b'')], [0])])
    except Fail as e: r = e
    print('hidden sends', mu, 'lie unnoticed', x['whole'], 'sent rows after a true sync', len(y['last']['sent']), 'next payment', r)
# fake headers: the server flips bit i of the masked w in one of the wallet's own bundles and raises the shown fee by 2^i; the fee note is held exactly if that bit of w is 0
for nm, cap in (('plain fee note', 37), ('channel note', 22)):
    s, a = start(); v = s.pay(1, 0, [(a, 1, b'')] * (nm[0] == 'c'), [0], cap=cap); s.mine([v]); t = s.ver[v][4]; y = 'hd', s.tip.ht, t['A'][-1]; got = 0
    for i in range(8):
        Fa = facts(s.tip.line); m = Fa[y]['m']; Fa[y] = dict(Fa[y], m=m[:16] + bytes([m[16] ^ 1 << i]) + m[17:], fee=t['fee'] + 2**i); got += (t['cmF'] not in derive(ky(1), Fa)['got']) << i
    print('altered record,', nm, 'w', cap, 'read from which notes are held', got)
