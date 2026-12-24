"""versus.py OUT OTHER READY COUNT: phases through world.py on two coordinators (thaw.so of OUT and of OTHER, such as the printed code and a binary), with the same faults: outcome, findings
before and after disputes, rounds, and processor time of the coordinator. The sheet of the first coordinator is compared with the public parts of the stores."""
from stage import *
out, other, file, count = sys.argv[1:5]; W = World(CBack(out, inplace=True), None); B = load(W, file); S, w, f = B.H, B.w, B.f; Rs = [Coord(x + '/thaw.so') for x in (out, other)]; hs = []
tk = task(57, 32, 1, w, 1, 1, S, B.fp[:64], B.fp[64:2016], B.fp[2016:6624])
for r in Rs: hs.append(r.l.coord_new(4, f, f, 32, 1, w, 0, bytes(S), tk, len(tk), B.fp[64:2016], bytes(128))); r.l.coord_quorum(hs[-1], B.T, B.b, B.N); r.l.coord_thaw(C.c_void_p(hs[-1]), B.cold)
o, y = C.create_string_buffer(20652), C.create_string_buffer(11520)
for a in range(30): n = Rs[0].l.coord_sheet(C.c_void_p(hs[0]), 3, bytes(32) + hand.code(a, a + 33, a + 66, 1024), o, y); assert y.raw == R.encQ(B.yp[a:a + 3].reshape(-1)) and all(o.raw[:n] == sheet(q.store[0], bytes(q.store[0][6896:6908]), [a, a + 1, a + 2]) + bytes(q.store[0][6576:][:q.store[0][6567]]) for q in B.P.values())
K = [DisputeCoord(r.l, B.fp, lambda m, x: W.hear((1, m), x)) for r in Rs]; fail = 0
if B.N < 30: assert K[0].rows().show() == K[1].rows().show() and K[0].put == K[1].put and K[0].keeps(0)
one = [(e, k) for e, v in KINDS.items() for k in v.split()]; pick = os.environ.get('ONLY')
for e, k in [('', 'none'), ('', 'silent')] + [x for x in one if not pick or '%s:%s' % x in pick.split()] + [('', 'mixed')] * (not pick):
    n, ms = collections.Counter(), [[], []]
    for t in range(int(count) * (20 if k == 'mixed' else 1)):
        res = []
        for u, r in enumerate(Rs):
            rnd = random.Random('%s %s %d' % (e, k, t)); bad = rnd.sample(range(w), -(-min(f, w - B.t) // (1 + t % 2))) if e != '' or k == 'mixed' else []; mute = rnd.sample([i for j, i in enumerate(S) if j not in bad], (w - B.t - len(bad)) * (k == 'silent' or bool(bad) and t % 2))
            plan = {j: {x: rnd.choice(v.split()) for x, v in KINDS.items() if rnd.random() < .3} if e == '' else {**{0: {'begin': 'seal'}, 3: {2: 'own'}}.get(e, {}), e: k, 'all': 1} for j in bad}
            ps = [lite(B.P[i]) for i in S]; I = sorted(rnd.sample(range(32), 3)); p = rnd.randrange(20); M = b'\0\0' + rnd.randbytes(8); lie = Liar(B, ps, mask(S) * 2 + hand.code(*I, 1024 + p), M, bad, rnd, plan); W.r = r; r.time = 0
            def tamper(v, c, a):
                for j in bad if a else []:
                    if c[j] and not (c[j][0] == 'free' and c[j][1][2] == 0): lie.rnd = random.Random('%d %d %s' % (t, j, c[j][1][:2])); a[j] = lie(j, bytes([NAMES.index(c[j][0])]) + c[j][1])
            s = W.sign(dict(h=hs[u], procs=ps, W=S, t=B.t, left=I, ph=[p], has={}), M, silent=mute + [S[j] for j in bad], tamper=tamper); ms[u].append(1e3 * r.time); F = W.found.show()
            G = K[u].judge(W.found).show() if B.N < 30 else F; ok = s is not None and all(verify(B.fp[64:2016], M, x) for x in s) and set(G['cheat']) <= {S[j] for j in bad} and set(G['silent']) <= {S[j] for j in bad} | set(mute)
            fail += not ok; n['FAILED'] += not ok; res.append(dict(chal=W.chal, sig=s, names=F['cheat'], late=F['silent'], claims=sorted(F['claims']), heard=(G['cheat'], G['silent']), rounds=W.rounds, waves=W.waves, keyed=W.keyed, bytes=(W.pup, W.pdown)))
        n.update(x for x in res[0] if res[0][x] != res[1][x]); n['named'] += len(res[0]['heard'][0]); fail += any(res[0][x] != res[1][x] for x in ('sig', 'chal', 'names'))
        if os.environ.get('V') and res[0] != res[1]: print(plan, *[{x: y for x, y in z.items() if res[0][x] != res[1][x]} for z in res])
    print(e, k, 'ms %.1f and %.1f' % tuple(np.median(x) for x in ms), dict(+n), flush=True)
sys.exit(fail > 0)
