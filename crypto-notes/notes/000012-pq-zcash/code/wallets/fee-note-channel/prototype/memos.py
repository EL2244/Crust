# memos.py N: fake tips, repeated pads, foreign spends, then N worlds of malformed memos; Sync is compared with the block reader
from simulate import *
import traceback
def start(*mu, **kw): small(mu=mu, **{'life': 40, 'E': 8, **kw}); s = World(kw.get('rs',1)); s.mine([s.pay(w, 0, [], [], v) for w in range(3) for v in (500, 400, 300)]); return s, s.issue(2)
P = lambda s, a, i=0, **k: s.pay(1, 0, [(a, 3, b'')], [i], **k)
ng = lambda d: sum(bool(z['fp']) for z in d['got'].values())
class Hide(Srv):
    def tab(z, m):
        new = m not in z.M; r = Srv.tab(z, m)
        if new and z.h // Q.g in r[4]: w = r[4][z.h // Q.g]; w[4] = [b''] * len(w[4])
        return r
for mu in ([], ['nocache'], ['b3']):
    s, a = start(*mu); s.mine([P(s, a)]); st = s.sync(2); v = P(s, a); s.mine([v]); h = s.tip.ht; f = s.fake([v])
    z = Hide(f); z.h = h; d, st = run(sync(ky(2), st), z); o = [(ng(d), st['whole'])]
    d, st = run(sync(ky(2), st), Srv(f)); o.append((ng(d), st['whole']))
    for i in range(3):
        s.mine([P(s, a)]); [s.mine() for _ in range(9)]; d, st = run(sync(ky(2), st), Srv(s.tip)); o.append((ng(d), st['whole']))
    print('live', mu, 'credited, whole', o, 'blank copy', ng(s.sync(2, None)['last']))
# same pad twice
s, a = start(); k = ky(1); n = live(s.sync(1)['last']); A = s.adr[a][1]
p, q = build(k, s.z(), [(A, 3, b''), (A, 3, b'')], n[:1], 0, 0, 0, 2, 5, 0, None); to, pl, x, e = dec_ev(q); p['acts'][pl[1]][5] = p['acts'][pl[0]][5]
ks, p['kF'] = want(k, p, to, pl, x, False, False)
for u, y in zip(pl, ks): p['acts'][u][4] = y
p['memo'] = b''.join(want(k, p, to, pl, x, False)[2])
try: print('same pad: mined', s.mine([s.prove(s.press(1, p, q, False))]), ng(s.sync(2)['last']))
except Fail as e: print('same pad refused', e)
# x = 0: is the lead entry 1?
c = collections.Counter()
for i in range(20):
    b = s.issue(0); p, q = build(k, s.z(), [(A, 3, b''), (s.adr[b][1], 3, b'')], n[1:2], 0, 0, 0, 2, 5, 0, None); check(seed(1), p, q); c[p['memo'][64:72] == F(A[49:81], nn(labels(p)[0][-1], 1)[:8])] += 1
print('x=0 lead is entry 1', dict(c))
# other software spends a baton
s, a = start(); s.mine([P(s, a)]); d = s.sync(1)['last']; n0 = [d['got'][d['bats'][0][1]]['n']]; p, ev = build(ky(1), s.z(), [], n0, 0, 0, n0[0][0], 0, 99, 0, None); p.update(memo=b'', kF=s.z()); s.mine([s.prove(s.press(0, p, ev, False), 0)])
try: print('baton spent by other software; next payment mined', s.mine([P(s, a)]), 'flags', dict(s.flags(slow=False)))
except Fail as e: print('refused', e)
# structural memo fuzz by a payer that runs no Check
G = collections.Counter(); ke = lambda d: (set(d['got']), d['spent'], sorted(d['sent']))
for rs in range(int(sys.argv[1])):
    R = random.Random(rs); small(mu=R.choice([[], ['wide'], ['nocache']]), life=40, E=8, g=R.choice([1, 2]), q=5); s = World(rs); s.mine(); s.mine([s.pay(w, 0, [], [], v) for w in range(3) for v in (500, 400, 300, 200, 100)]); s.mine(); a = s.issue(2); b = s.issue(2); c1 = s.issue(1)
    for it in range(6):
        T = lambda: R.choice([b'', R.randbytes(32), R.randbytes(128), R.randbytes(512)])
        try:
            nt = live(s.sync(0)['last']); p, q = s.send(0, 0, [(x, 1, T()) for x in R.choices([a, b, c1], k=R.choice([1, 1, 2, 4, 7]))], nt[:R.choice([1, 2])], R.choice([0, 0, 9]))
        except Fail as e: G['nosend'] += 1; continue
        m = bytearray(p['memo']); g = geo(m, len(m), len(p['acts'])); how = R.choice('none none cls clshi f fbig ver cut cut32 grow swap dup place pad empty shift zero'.split()); o = 64 + g[0]
        if how == 'cls': m[1] = R.randrange(16)
        if how == 'clshi': m[1] |= 16 * R.randrange(1, 16)
        if how == 'f': m[2] = (m[2] + R.choice([1, 255])) % 256
        if how == 'fbig': m[2:4] = b'\xff\xff'
        if how == 'ver': m[0] = R.choice([0, 2, 3])
        if how == 'cut': m = m[:32 * R.randrange(1, len(m) // 32 + 1)]
        if how == 'cut32': m = m[:32]
        if how == 'grow': m += R.randbytes(32 * R.choice([1, 8, 55, 300]))
        if how == 'swap' and g[2] > 1: m[o:o + 2 * g[1]] = m[o + g[1]:o + 2 * g[1]] + m[o:o + g[1]]
        if how == 'dup' and g[2] > 1: m[o + g[1] + 28:o + 2 * g[1]] = m[o + 28:o + g[1]]
        if how == 'place': i = R.choice([4, 5, o + 24, o + 25]) % len(m); m[i] ^= R.choice([1, 2, 4, 128])
        if how == 'pad': m[-1] ^= 1
        if how == 'empty': m = b''
        if how == 'shift': m = m[:64] + bytes(32) + m[64:]; m[1] ^= 1
        if how == 'zero': m[o + 8:o + g[1]] = bytes(len(m[o + 8:o + g[1]]))
        p['memo'] = bytes(m)
        try: u = s.prove(s.press(0, p, q, False))
        except Fail: G['unprov'] += 1; continue
        ok = s.mine([u]); s.mine(); G['_' + how] += ok[0]
        for w in (1, 2):
            line = s.tip.line[:len(s.tip.line) // Q.g * Q.g]
            try:
                tr = ke(derive(ky(w), facts(line)))
                for kk in (0, None):
                    st = s.sync(w, kk, keep=kk == 0)
                    if not st['whole']: G['OWED ' + how] += 1
                    if ke(st['last']) != tr: G['DIFF %s %s' % (how, kk)] += 1; G['DIFF %s %s' % (how, kk)] < 2 and print(rs, it, how, w, kk, Q.mu, Q.g, [len(x) for x in tr], [len(x) for x in ke(st['last'])])
            except Exception as e: G['EXC %s %r' % (how, e)] += 1; G['EXC %s %r' % (how, e)] < 2 and traceback.print_exc(limit=-2)
print(dict(sorted(G.items())))
