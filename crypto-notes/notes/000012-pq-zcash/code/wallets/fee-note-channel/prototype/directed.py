# directed.py N: directed traces (most with a mutant), sizes, bit flips, N fuzzed Syncs
from simulate import *
def start(*mu, **kw): small(mu=mu, clear='list' in mu, **{'life': 9, **kw}); s = World(1); s.mine([s.pay(w, 0, [], [], v) for w in range(3) for v in (500, 400, 300)]); return s, s.issue(2)
P = lambda s, a, i=0, **k: s.pay(1, 0, [(a, 3, b'')], [i], **k); thin = lambda s, v: bool(dec_ev(s.ap[s.ver[v][5]][2])[3]); got = lambda s, w=2, k=0, **l: sum(bool(z['fp']) for z in s.sync(w, k, l)['last']['got'].values())
def no(f):
    try: f(); return False
    except Fail: return True
def giftlink(*mu):      # a link opened from a gift; then own funds are put in its baton
    s, a = start(*mu); k = ky(1); n = (9, s.z(), s.z(), s.z()); u, psi, _ = s.gift(kap(k['au'], n), 9); s.mine([u]); p, q = build(k, s.z(), [(s.adr[a][1], 3, b'')], [n + (psi,)], 0, 0, 0, 2, 5, 9, None); u = s.prove(s.press(1, p, q, False)); s.mine([u]); c = cells(p)[0][-1]
    cm = s.ver[u][4]['pairs'][dec_ev(q)[1][0]][0]; sh = short(s.adr[a][1]); p, q = build(k, s.z(), [(sh, 1, b'')], [bat(k, sh, cm, 9, cellA(*c), 1), live(s.sync(1)['last'])[0]], 0, 0, 0, 2, 5, 9, cm + num(9, 3) + c[0] + b''.join(c[1]) + p['acts'][0][1] + c[2], 400)
    return no(lambda: s.mine([s.prove(s.press(1, p, q, False))])) or not s.flags(False)
def twocls(*mu):      # tag and j under one address's key, box for another: never credited
    s, a = start(*mu); b = s.issue(2); A, B = s.adr[a][1], s.adr[b][1]; p, q = s.send(0, 0, [(b, 3, b'')], [], 9); Nr = nn(labels(p)[0][-1], 1); m = p['memo']; p['memo'] = m[:64] + F(A[49:81], c8(Nr)) + mask(2, B[33:49], A[49:81], Nr) + m[88:]; s.mine([s.prove(s.press(0, p, q, False))]); return got(s) == 0
def unfiled(*mu):      # a liar lists an entry of an unfiled memo
    import server as sv; s, a = start(*mu); p, q = s.send(0, 0, [(a, 3, b'')], [], 9); p['memo'] = p['memo'][:2] + num(7, 2) + p['memo'][4:]; s.mine([s.prove(s.press(0, p, q, False))]); g = sv.geo; sv.geo = lambda *x: g(*x) and g(*x)[:2] + (1,); n = got(s, solo=2); sv.geo = g; return n == 0
def audit(*mu):      # a liar hides a thin payment until its epoch is over
    s, a = start(*mu); s.mine([P(s, a)]); got(s); v = P(s, a); s.mine([v]); [s.mine() for _ in range(4)]; got(s, drop=[s.ver[v][4]['A'][-1]]); return thin(s, v) and got(s) == 2
def burst(*mu): s, a = start(*mu); s.mine([P(s, a)]); u = [P(s, a, i) for i in range(3)]; return [thin(s, v) for v in u] == [True, False, False] and all(s.mine(u)) and got(s) == 4 and [thin(s, P(s, a, i)) for i in range(3)] == [True] * 3
def cold(*mu): s, a = start(*mu); s.mine([P(s, a)]); n = live(s.sync(1)['last']); x = s.press(1, *s.send(1, 0, [(a, 1, b'')], n[:1])); s.prove(s.press(1, *s.send(1, 1, [(a, 2, b'')], n[1:2])), k=0); return no(lambda: s.prove(x, k=0))
def sweep(*mu): s, a = start(*mu); s.mine([P(s, a)]); u = P(s, a); d = s.adv(1, 0)['last']; return no(lambda: s.send(1, 0, [], [live(d)[1], d['got'][d['bats'][0][1]]['n']]))
def close(*mu):      # an old baton is spent on the user's word; every copy sees it, the payee's Sync ends, two at once are refused
    s, a = start('list', *mu, life=1); s.mine([P(s, a, i, cap=9) for i in (0, 1)]); [s.mine() for _ in range(30)]; d = s.sync(1)['last']; n = [d['got'][b[1]]['n'] for b in d['bats']]; two = no(lambda: s.send(1, 0, [], live(d)[:1] + n)); s.snap[1].append(s.sync(1, None))
    return two and all(all(s.mine([s.prove(s.press(1, *s.send(1, 0, [], live(s.sync(1)['last'])[:1] + [y], 9)))])) and K.ncm(ky(1)['au'], y) in s.sync(1, None)['last']['spent'] for y in n) and got(s) == 2 and s.adv(2, 0)['whole']
def badek(*mu): s, a = start(*mu); x = s.adr[a][1]; s.adr.append((0, x[:81] + b'\xff\xff' + x[83:], 0, 0)); return no(lambda: P(s, 1))
def walk(*mu): s, a = start(*mu); u = [s.mine([P(s, a)]) and [s.mine() for _ in range(i)] for i in range(9)]; return got(s, k=None) == 9 and sum(thin(s, v) for v in range(len(s.ver))) == 8
def expire(*mu): s, a = start(*mu, life=1); s.mine([P(s, a)]); [s.mine() for _ in range(4)]; v = P(s, a); s.mine([v]); return not thin(s, v) and got(s) == 2
def blind(*mu): s, a = start(*mu); s.mine([P(s, a)]); return s.mine([s.pay(1, None, [(a, 1, b'')], [i]) for i in (0, 1)]) == [True, False]      # two blind copies spend one baton: the second payment is void
def orphan(*mu): s, a = start(*mu); s.mine([P(s, a)]); got(s); v = P(s, a, 1); s.mine([], 1); s.mine(); return s.mine([v]) == [False] and no(lambda: s.prove(s.ver[v][5])) and got(s) == 0 and not thin(s, P(s, a, 2))
def shortonly(*mu): s, a = start(*mu); s.adr.append((2, short(s.adr[a][1]), 0, 0)); r = no(lambda: P(s, 1)); s.mine([P(s, a)]); return r and all(s.mine([P(s, 1)])) and got(s) == 2
def echo(*mu): s, a = start(*mu); v = P(s, a); s.mine([v]); t = s.ver[v][4]; return not s.sync(2, 0, dict(fake=[(c8(nn(t['A'][-1], 1)), t['memo'][64:72])]))['whole'] and got(s) == 1
def batch(*mu): s, a = start(*mu, q=64); ad = [s.issue(2) for _ in range(40)]; s.mine([s.pay(1, 0, [(x, 1, bytes(512)) for x in ad], [0])]); v = s.pay(1, None, [(x, 1, bytes(512)) for x in ad], [0]); s.mine([v]); return thin(s, v) and got(s) == 80 and len(s.sync(1, None)['last']['sent']) == 80
def place(*mu):      # a hostile host puts the baton off place 0
    s, a = start(*mu); s.mine([P(s, a)]); d = s.sync(1)['last']; b = d['bats'][0]; p, q = build(ky(1), s.z(), [(b[0]['s'], 1, b'')], [live(d)[0], d['got'][b[1]]['n']], 0, 0, 0, 2, 3, 9, b[2]); return no(lambda: s.mine([s.prove(s.press(1, p, q, False))])) or got(s) == 2
def rewind(*mu): s, a = start('list', *mu); v = P(s, a); s.mine([v]); s.mine([P(s, a)]); got(s, drop=[s.ver[v][4]['A'][-1]], only='lst'); return got(s) == 2
def alone(*mu): s, a = start(*mu); s.mine([P(s, a, cap=9)]); d = s.sync(1)['last']; return no(lambda: s.send(1, 0, [], [d['got'][d['bats'][0][1]]['n']]))
def past(how):      # a hostile host: a short watch, then a thin payment past it (1: true x', 2: false x'), or a junk thin slot (0)
    def f(*mu):
        s, a = start(*mu); k = ky(1); s.mine([s.prove(s.press(1, *build(k, s.z(), [(s.adr[a][1], 3, b'')], live(s.sync(1)['last'])[:1], 0, 0, 0, 2, 1, 1 if how else 9, None), False))]); d = s.sync(1)['last']; b = d['bats'][0]; [s.mine() for _ in range(8)]
        p, q = build(k, s.z(), [(b[0]['s'], 1, b'')], [d['got'][b[1]]['n'], live(d)[0]], 0, 0, 0, 2, 5, 0, b[2][:32] + num(9, 3) + b[2][35:] if how > 1 else b[2]); p['memo'] = p['memo'] if how else p['memo'][:6] + bytes(10) + p['memo'][16:]
        return no(lambda: s.mine([s.prove(s.press(1, p, q, False))])) or got(s) == 2
    f.__name__ = 'past%d' % how; return f
def copy(*mu): s, a = start('list', *mu, E=16); s.mine([P(s, a)]); got(s); v = P(s, a); s.mine([v]); f = s.fake([v]); got(s, tip=f, drop=[s.ver[v][4]['A'][-1]], below=True); got(s, tip=f); s.mine([P(s, a)]); return got(s) == 3
def edge(*mu): s, a = start(*mu); k = ky(1); s.mine([s.prove(s.press(1, *build(k, s.z(), [(s.adr[a][1], 3, b'')], live(s.sync(1)['last'])[:1], 0, 0, 0, 2, 1, 1, None), False))]); d = s.sync(1)['last']; b = d['bats'][0]; [s.mine() for _ in range(5)]; return no(lambda: s.mine([s.prove(s.press(1, *build(k, s.z(), [(b[0]['s'], 1, b'')], [d['got'][b[1]]['n'], live(d)[0]], 0, 0, 0, 2, 1, 0, b[2]), False))])) or got(s) == 2
def only(*mu): s, a = start(*mu); s.mine([P(s, a, cap=9)]); s.sync(1); return no(lambda: s.send(1, 0, [(a, 1, b'')], []))
def twin(*mu):      # one-bit nonces and prints: three links move in one block; a liar serves one row for two equal list rows
    s, a = start('list', 'nu1', *mu); [s.mine([P(s, a, i) for i in range(3)]) for _ in range(3)]; ok = got(s, k=None) == 9
    class One(Srv): one = lambda z, q: (lambda r: [r[-1 - z.i % 3] if len(r) - 1 - u == z.i // 3 else y for u, y in enumerate(r)] if q[0] == z.on and len(r) > 2 else r)(Srv.one(z, q))
    for One.on in ('ent', 'row'):
        for One.i in range(9): st = run(sync(ky(2), nil()), One(s.tip, solo=1))[1]; ok &= sum(bool(z['fp']) for z in run(sync(ky(2), st), Srv(s.tip, solo=1))[0]['got'].values()) == 9
    return ok
def other(*mu):      # other software spends a baton off place 0: the send session sees it
    s, a = start('list', *mu, lm='nosess' not in mu); s.mine([P(s, a)]); d = s.sync(1)['last']; p, q = build(ky(1), s.z(), [], [d['got'][d['bats'][0][1]]['n']], 0, 0, 1, 0, 9, 0, None); s.mine([s.prove(s.press(0, dict(p, memo=b''), q, False), 0)]); return all(s.mine([P(s, a)])) and got(s) == 2
def learnt(*mu):      # a coin-funded thin payment is read before its baton is known
    s, a = start('list', *mu, E=16); old = s.sync(1); u = s.pay(1, None, [(a, 3, b'')], [0]); s.mine([u]); s.mine([s.pay(1, None, [(a, 3, b'')], [], 9)]); s.snap[1].append(old); s.sync(1, 0, dict(drop=[s.ver[u][4]['A'][-1]], only='look')); y = s.sync(1); return y['whole'] and len(y['last']['sent']) == 2
def unmined(*mu): s, a = start(*mu); v = P(s, a); s.mine(); return got(s, add=[s.ver[v][4]]) == 0      # a liar shows an unmined payment in the tip block
def moved(*mu):      # a liar serves the pairs of a payment from its copy in a fake block
    s, a = start(*mu, E=16); v = P(s, a); s.mine([v]); s.mine([P(s, a)]); f = s.fake([v]); A = s.ver[v][4]['A'][-1]
    class Mv(Srv): one = lambda z, q: [[y for y in z.tab(q[1])[0] if A in y][-1] if x and A in x else x for x in Srv.one(z, q)] if q[0] == 'row' else Srv.one(z, q)
    st = run(sync(ky(2), nil()), Mv(f, solo=1))[1]; s.snap[2].append(st); got(s, tip=f); s.mine([P(s, a)]); return not st['whole'] and got(s) == 3
for f, m in ((unmined, 'nopath'), (moved, 'anyht'), (learnt, 'noplace'), (other, 'nosess'), (copy, 'live'), (edge, 'c-watchedge'), (only, 'alone'), (twin, 'nodist'), (past(0), 'c-slot'), (past(1), 'c-watch'), (past(2), 'xfree'), (place, 'c-place'), (rewind, 'norewind'), (rewind, 'nodig'), (alone, 'alone'), (giftlink, 'c-feecap'), (twocls, 'nocls'), (unfiled, 'nofiled'), (audit, 'noaudit'), (burst, 'nolock'), (cold, 'noprove'), (sweep, 'locked'), (close, 'many'), (close, 'sweep'), (badek, 0), (walk, 0), (expire, 0), (blind, 0), (orphan, 0), (shortonly, 0), (echo, 0), (batch, 0)): print(f.__name__, f(), f('b3', 'list'), *(['mutant', m, 'bites', no(lambda: f(m)) or not f(m)] if m else []))
s, a = start(); b = s.issue(2); V = {}
for nm, to, i, vin in (('fat 1', [a], [0], 0), ('thin 1', [a], [0], 0), ('thin 2', [a], [0, 1], 0), ('fat 2', [b], [0, 1], 0), ('thin + fat', [a, s.issue(2)], [0], 0), ('coin thin', [a], [], 9), ('coin self', [], [], 9), ('self', [], [0], 0)):
    v = V[nm] = s.pay(1, 0, [(x, 3, b'') for x in to], i, vin); s.mine([v]); w, p, q = s.ap[-1][:3]; bad = tot = 0; d0 = check(seed(1), p, q); t = s.ver[v][4]; fl = lambda x, i: x[:i] + bytes([x[i] ^ 1 << s.R.randrange(8)]) + x[i + 1:]
    m = p['memo']; ok = [i for i in range(len(m)) if (i < 300 or i % 7 == 0) and not no(lambda: check(seed(1), dict(p, memo=fl(m, i)), q))]; oe = [i for i in range(len(q)) if (i % 5 == 0 or i < 100 or len(q) - i < 260) and not no(lambda: check(seed(1), p, fl(q, i)))]
    print(nm, 'n', t['n'], 'body', len(K.enc(t)), 'memo', len(m), 'request', len(q), 'flips passed: memo', ok, 'request', oe, 'cut, long', no(lambda: check(seed(1), p, q[:-1])), no(lambda: check(seed(1), p, q + b'\0')))
class Fz(Srv):      # one byte, cut or swap in one answer
    def one(z, q):
        a = Srv.one(z, q); R = s.R
        if q[0] in ('row', 'ent', 'hd') and a and R.random() < .12: i = R.randrange(len(a)); x = a[i]; j = R.choice([R.randrange(len(x)), R.randrange(99)]); a[i] = R.choice([fl(x, j), fl(x, j), x[:j], R.choice(a), R.randbytes(len(x))])
        if q[0] == 'lst' and R.random() < .1: i = R.randrange(len(a)); x = a[i]; a[i] = R.choice([(x[0] + 1, *x[1:]), (x[0], x[1][8:], [c[1:] for c in x[2]], *x[3:]), (x[0], x[1] * 2, [c * 2 for c in x[2]], *x[3:]), (x[0], x[1][1:], *x[2:])])
        if q[0] == 'prt' and a and R.random() < .1: i = R.randrange(len(a)); a[i] = (a[i][0] + 1, *a[i][1:])
        return a
G = collections.Counter(); ke = lambda d: (set(d['got']), d['spent'], sorted(d['sent']), sorted(b[1:] for b in d['bats']))
for i in range(int(sys.argv[1])):
    Q.mu = frozenset(['wide'] * (i & 1) + ['nocache'] * (i % 3 > 0)); w = 1 + i // 2 % 2; Q.clear = Q.lazy = i // 4 % 2; tr = ke(derive(ky(w), facts(s.tip.line)))
    try: d, st = run(sync(ky(w), nil()), Fz(s.tip)); G['whole' if st['whole'] else 'owed'] += 1; G['FALSE'] += not (ke(d)[0] <= tr[0] and ke(d)[1] <= tr[1]); d, st = run(sync(ky(w), st), Srv(s.tip)); G['NOT HEALED'] += ke(d) != tr or not st['whole']
    except Fail as e: G['refused'] += 1
print('fuzz', dict(G))
