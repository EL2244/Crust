"""plays.py OUT [a] [b]: the online phase against a cheating coordinator with silent, false and cloned holders, at the premise and, as controls, beyond it."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; from hand import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'plays'); res = []; scratch = set(); sub = itertools.combinations
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True); ok or not os.environ.get('FIRST') or sys.exit(1)
def still(p, e, x, m=b'', want=b''):
    """the reply is as wanted and the state of both parts stands; changes of the secret scratch are noted apart"""
    u = seen(p); o = W.call(p, e, x, m); v = seen(p); scratch.add((e, x[1:2].hex() if e == 'phase' else '', u[3] != v[3])); k = 3 if want == b'' else 2
    return (want is None or o == want) and u[:k] == v[:k]
flip = lambda x, o, b=1: x[:o % len(x)] + bytes([x[o] ^ b]) + x[o % len(x) + 1:]
def play(d, T, f, N, b, S, kap, w):
    B = ready(W, d, (T, f, N, b), S, kap, w); Hs, t, gap = B.H, B.t, B.gap; n = 'T %d f %d b %d w %d t %d: ' % (T, f, b, w, t); C = Hs[1:f + 1]
    runs = [Phase(B, B.fresh(), b'\0\0m', p=p).whole(False) for p in range(10)]; full = [x for x in runs if x.m3]; early = next(x for x in full if x.chal < 2); later = next((x for x in full if x.chal > 1), early)
    say(n + 'honest phases: points fit, true keys, one challenge', all(k == B.K(l, x.p, u[1] - 1, 0) if u[0] == 'part' else k == B.K(l, x.p, u[1] // 2, 1 - u[1] % 2 * 2) for x in full for (l, u), k in x.keys.items()), 'challenges %s' % [x.chal for x in runs])
    def upto(r, p=early.p, **k):
        x = Phase(B, B.fresh(), b'\0\0m', p=p, **k); x.begin(); x.unseal()
        if r > 1: x.one()
        if r > 2: x.two(); x.rows()
        return x
    # silent holders
    for sil in list(sub(Hs, w - t))[:4]:
        on = [i for i in Hs if i not in sil]
        for what, U in (('U = all', Hs), ('U = those on line', on)):
            x = Phase(B, B.fresh(on), b'\0\0m', p=later.p, U=U).whole(); say(n + '%s silent, %s: same challenge and shares' % (list(sil), what), x.chal == later.chal and all(x.z[i] == later.z[i] for i in x.z) and sorted(x.m3) == on)
    x = Phase(B, B.fresh(), b'\0\0m', p=later.p); x.begin(); x.unseal(); l = Hs[-2 * f - 1:]; x.one(l); x.two(); x.rows(); say(n + 'after the launch 2f + 1 holders finish', x.chal == later.chal and sorted(x.m3) == l)
    got = [Phase(B, B.fresh(on), b'\0\0m', U=U) for on in sub(Hs, t - 1) for U in [Hs] + [list(on) + [j] for j in Hs if j not in on][:1]]
    for x in got: x.begin()
    say(n + 't - 1 holders: no seal opens', all(len(x.m1) == t - 1 and not x.unseal() for x in got), '%d sets' % len(got))
    x = got[0]; i = min(x.m1); j = next(j for j in Hs if j not in x.m1); y = Phase(B, B.fresh([j]), b'\0\0o'); y.begin(); s0 = x.slots(i); u = 2 + 64 * x.G(i).index(j); put = lambda v: s0[:u] + v + s0[u + 64:]; m0 = W.call(x.P[i], 'phase', s0)
    say(n + 'unseal counts no tag of another request, direction or sender', len(m0) == 16 and all(still(x.P[i], 'phase', put(v), want=m0) for v in (y.vt[j, i], x.vt[i, j], x.vt[max(x.m1), i], cs(81, B.key(i, j) + x.th1 + bytes([j, i, 0]), 64), cs(81, B.key(i, j) + x.th2 + bytes([j, i, 2]), 64))))
    v = cs(81, B.key(i, j) + x.th1 + bytes([j, i, 2]), 64)
    say(n + 'unseal reads all 64 bytes, and takes no hash, th or key for a tag', all(still(x.P[i], 'phase', put(y), want=m0) for y in [flip(v, e) for e in (0, 31, 32, 47, 48, 55, 56, 63)] + [v[:48] + bytes(16), cs(83, v + x.th1 + bytes([j, i]), 64), x.th1, x.th2, B.rid, B.key(i, j)]))
    say(n + 'unseal with slots of 48 bytes changes nothing', still(x.P[i], 'phase', s0[:2 + 48 * (w - 1)]))
    u0 = seen(x.P[i]); o = W.call(x.P[i], 'phase', put(cs(81, B.key(i, j) + x.th1 + bytes([j, i, 2]), 64))); say(n + 'control: the true tag makes the set wide; before, the sum is not in pub', len(o) == 80 and o[16:] not in u0[0] + u0[2])
    # masks and approvals
    p0 = B.fresh(); i = Hs[0]; o = next(j for j in range(128) if j not in Hs); rq = lambda U, A, I=(0, 1024): mask(U) + mask(A) + code(*I); both = lambda x, m=b'\0\0m': all(still(p0[j], e, x, m) for j in Hs for e in ('begin', 'assist'))
    say(n + 'assist in A and begin outside A are refused', all(still(p0[j], 'assist', rq(Hs, Hs), b'\0\0m') and (w == T or still(p0[j], 'begin', rq(Hs, [k for k in Hs if k != j]), b'\0\0m')) for j in Hs))
    for what, x in (('T - 1 in A', rq(Hs, Hs[:T - 1])), ('empty A', rq(Hs, [])), ('empty U', rq([], Hs)), ('U of t - 2', rq(Hs[:t - 2], Hs)), ('a stranger in U', rq(Hs + [o], Hs)), ('a stranger in A', rq(Hs, Hs + [o])), ('party 127 in U', rq(Hs + [127], Hs)),
                    ('party 127 in A', rq(Hs, Hs[:T - 1] + [127])), ('no masks', code(0, 1024)), ('no codes', rq(Hs, Hs, ())), ('no nonce', rq(Hs, Hs, (1024,))), ('no phase number', rq(Hs, Hs, (0, 1))), ('four nonces', rq(Hs, Hs, (0, 1, 2, 3, 1024))),
                    ('an item twice', rq(Hs, Hs, (0, 0, 1024))), ('falling items', rq(Hs, Hs, (1, 0, 1024))), ('p = 24', rq(Hs, Hs, (0, 1048))), ('an item not returned', rq(Hs, Hs, (32, 1024))), ('two phase numbers', rq(Hs, Hs, (1024, 1025))), ('an odd length', rq(Hs, Hs) + b'\0')):
        say(n + 'request refused: ' + what, both(x))
    say(n + 'request refused: first byte 255', both(rq(Hs, Hs), b'\xffm') and both(rq(Hs, Hs[-T:]), b'\xffm'))
    say(n + 'request refused: empty message', both(rq(Hs, Hs), b'') and both(rq(Hs, Hs[-T:]), b'') and W.call(lite(p0[i]), 'begin', rq(Hs, Hs), b'\0'))
    say(n + 'U of t - 1 is wide outside U only', all(bool(W.call(lite(p0[j]), 'begin', rq(Hs[:t - 1], Hs), b'\0\0m')) == (j not in Hs[:t - 1]) for j in Hs))
    def wide(w2, f2, T2, b2, U, A):      # other sizes are written into the head of a copy
        p = lite(p0[i]); p.store[0][[8739, 8743, 8744, 9080, 9083]] = f2, w2, w - w2, T2, b2; return bool(W.call(p, 'begin', rq(U, A), b'\0\0m'))
    got = [wide(w2, f2, T2, b2, Hs[1:c], Hs[:a]) == (c >= max(T2, 2 * f2 + 1, (w2 + b2 + 1) // 2) and a >= T2) for w2 in range(w - 2, w + 1) for f2 in range(1, (w2 + 1) // 2) for T2 in range(f2 + 1, w2 + 1)
           for b2 in range(f2 + 1, max(T2, 2 * f2 + 1) + 1) for c in range(2, w2 + 1) for a in (T2 - 1, T2)]
    say(n + 'wide at all sizes up to w, and no helper in a mask', all(got) and not wide(w - 1, 1, 2, 2, Hs, Hs[:2]) and not wide(w - 1, 1, 2, 2, Hs[:-1], [i, Hs[-1]]), '%d cases' % len(got))
    got = []
    for A in list(sub(Hs, T))[:6]:
        for miss in A[:2]:
            on = [j for j in Hs if j != miss]
            for U in (Hs, on): x = Phase(B, B.fresh(on), b'\0\0m', U=U, A=A); x.begin(); got.append(x.unseal())
    say(n + 'T - 1 approvals beside all assistants: no seal opens', not any(got), '%d cases' % len(got))
    x = Phase(B, B.fresh(), b'\0\0m', p=early.p, A=Hs[-T:]).whole(); say(n + 'control: T approvals sign', x.chal == early.chal and x.z == early.z)
    # clones: X is corrupt or cloned, each other holder takes one of two requests with a common item
    def twice(X, I2, p2, M2, A2=None):
        R = [j for j in Hs if j not in X]; most = 0
        for r in range(len(R) // 2 + 1):
            for part in sub(R, r):
                one = B.fresh(R); op = []
                for mine, (M, I, p, A) in ((part, (b'\0\0m', (0, 1, 2), 0, None)), ([j for j in R if j not in part], (M2, I2, p2, A2))): x = Phase(B, dict(B.fresh(X), **{}) | {j: one[j] for j in mine}, M, I, p, A=A); x.begin(); op.append(x)
                for x in op: x.P.update(one); x.begin([j for j in R if j not in x.m1])      # and is then asked for the other one
                most = max(most, sum(bool(x.unseal()) for x in op))
        return most
    for what, a in (('same items', ((0, 1, 2), 0, b'\0\0o')), ('one nonce in common', ((2, 5), 1, b'\0\0o')), ('same phase number', ((4, 5), 0, b'\0\0o')), ('same message, other A', ((0, 1, 2), 0, b'\0\0m', Hs[1:]))):
        say(n + '2t - w - 1 cloned, %s: one launch at most' % what, all(twice(list(X), *a) <= 1 for X in (Hs[:gap - 1], Hs[1 - gap:])))
        say(n + 'control, 2t - w cloned, %s: two launches' % what, twice(Hs[-gap:], *a) == 2)
    X, R = Hs[:gap], Hs[gap:]; z = []
    for p in range(10):
        two = [Phase(B, B.fresh(X + h), M, p=p, U=X + h).whole(False) for M, h in ((b'\0\0m', R[:w - t]), (b'\0\0o', R[w - t:]))]
        if all(x.chal < 2 for x in two): z = [at({l + 1: x.z[l] for l in list(x.z)[:f + 1]}, 0, Q) for x in two]; break
    say(n + 'control, 2t - w cloned: two responses on one nonce', z and max(min((u - v) % Q, (v - u) % Q) for u, v in zip(*z)) <= 240)
    # the counted opening; each failure changes nothing, and the true reply still passes
    for r in (1, 2):
        x = upto(r); i = Hs[0]; p = x.P[i]; G = x.G(i); L = x.list(r); good = x.reply(r, i); hon = [j for j in G if j not in C]; th = x.th2 if r == 1 else x.th3; m = len(L[i]); want = W.call(lite(p), 'phase', good)
        nm = b'\15' if r == 1 else None
        if r == 2:      # the name gv is read from the store: the challenges of this phase
            pub = bytes(p.store[0][17408:108800]); tg = lambda c: cs(74, B.key(G[0], i) + th + bytes([G[0], i, 16, m]) + c + struct.pack('<II', m, 0) + enc(L[G[0]]), 32)
            a = np.frombuffer(pub, np.uint8); ok = np.isin(a, (0, 1, 255)); nm = next((bytes([16, m]) + pub[o:o + 256 * m] for o in range(0, len(pub) - 256 * m, 8) if a[o:o + 256].any() and ok[o:o + 256 * m].all() and tg(pub[o:o + 256 * m]) == x.tag[2][G[0], i]), None)
        tag = lambda c, v, to=i: cs(74, B.key(c, to) + th + bytes([c, to]) + nm + struct.pack('<II', m, 0) + enc(v), 32)
        bad = [('2f - 1 tags', x.reply(r, i, l=G[:2 * f - 1])), ('2f - 1 tags, the last ones', x.reply(r, i, l=G[len(G) - 2 * f + 1:])), ('no tags', x.reply(r, i, l=[])), ('tags for another holder', x.reply(r, i, tags={j: x.tag[r].get((j, G[0]), bytes(32)) for j in G})),
               ('own tags sent back', x.reply(r, i, tags={j: x.tag[r][i, j] for j in G})), ('one tag in all slots', x.reply(r, i, tags={j: x.tag[r][G[0], i] for j in G})), ('the own entry changed', x.reply(r, i, x.list(r, {i: [1]}))),
               *[('an entry off the list, without tag, value %d' % e, x.reply(r, i, x.list(r, {G[-1]: [0] * e + [1]}), l=G[:-1])) for e in (0, m - 1)], ('all entries moved', x.reply(r, i, x.list(r, {j: [1] for j in Hs})))]
        if nm:
            keep = [i] + hon[:f - 1]; mv = lambda K: {j: at({**{k + 1: [0] for k in K}, 0: [1]}, j + 1) for j in Hs}; L2 = x.list(r, mv(keep)); L3 = x.list(r, {c: [1] for c in C})
            bad += [('another list through own, f - 1 honest and f corrupt entries', x.reply(r, i, L2, tags={c: tag(c, L2[c]) for c in C})), ('false entries under tags of the corrupt', x.reply(r, i, L3, tags={c: tag(c, L3[c]) for c in C}))]
            o = W.call(lite(p), 'phase', x.reply(r, i, L2, tags={c: tag(c, L2[c]) for c in C + hon[-1:]})); say(n + 'control, reply %d: f + 1 corrupt tags pass a false list' % r, W.b.L.reveals[:1] == [struct.pack('<Q', 1)])
        else: say(n + 'challenges found in the store', False)
        if r == 1: bad += [('a false sum', flip(good, -1)), ('a false sum, first byte', flip(good, -64)), ('the sum of another holder', x.reply(1, i, k=x.sum[G[0]])), ('a sum of zeros', good[:-64] + bytes(64)), ('a sum of 48 bytes', good[:-16]),
                           *[('a false sum, byte %d' % e, flip(good, e - 64)) for e in (32, 48, 56)], *[(a + ' for the sum', good[:-64] + v) for a, v in (('th', x.th1), ('a tag', x.vt[G[0], i]), ('its hash', cs(83, x.sum[i] + x.th1 + bytes([G[0], i]), 64)))]]
        else: bad += [('lk = 4^n', x.reply(2, i, lk=64)), ('lk = 255', x.reply(2, i, lk=255)), ('reply 1 again', x.reply(1, i)), ('reply 1 again, on another late coin', x.reply(1, i, x.list(1, {j: [1] for j in Hs}))), ('unseal after reply 1', x.slots(i)), ('tags of round 1', x.reply(2, i, tags={j: x.tag[1][j, i] for j in G}))]
        bad += [('short', good[:-1]), ('long', good + b'\0'), ('the other step', good[:1] + bytes([3 - r]) + good[2:]), ('step 4', good[:1] + b'\4' + good[2:]), ('a phase not begun', bytes([x.p + 1]) + good[1:]), ('p + 24', bytes([x.p + 24]) + good[1:]), ('p + 128', bytes([x.p + 128]) + good[1:]),
                ('a value above P', good[:r + 20] + b'\xff' * 5 + good[r + 25:]), ('one byte', good[:1]), ('empty', b''), ('check', bytes([x.p, 3, 0]) + enc([0] * 11 * (w - 1)))]
        for what, y in bad: say(n + 'reply %d, %s: nothing changes' % (r, what), still(p, 'phase', y))
        say(n + 'free with a true key before message 3 changes nothing', all(still(p, 'free', bytes([x.p, g, bit]) + enc(B.K(i, x.p, g // 2, 1 - g % 2 * 2))) for g in (0, 1) for bit in (0, 1)))
        say(n + 'reply %d: any 2f tags pass, with equal bytes, also after all failures' % r, want and all(W.call(lite(p), 'phase', x.reply(r, i, l=l)) == want for l in list(sub(G, 2 * f))[::3]) and W.call(p, 'phase', good) == want and still(p, 'phase', good))
    x = upto(2); a, c = (W.call(lite(x.P[i]), 'phase', x.reply(2, i, lk=k)) for k in (0, 63)); h = 3 * lenP(x.L) + 128
    say(n + 'lk only cuts encrypted responses', a[:h] == c[:h] and a[h:] == b''.join(c[h + 5440 * g:][:64] for g in range(6)))
    # closed strings: the corrupt peers know f points of A and Z
    def tries(x, l, C):
        keys = [k for (o, u), k in x.keys.items()] + [[0] * 10]; old = [0] * 10
        for j, bj in enumerate(x.b):
            A = {c + 1: [(u + v) % P for u, v in zip(B.late(l, c, x.p, 7740 + 20 * j, 10), x.rest(j, l, c, 0))] for c in C}; F = dict(list(x.row(j, l).items())[:2 * f + 1]); u = [(y + z) % P for y, z in zip(at(F, 0), old)]
            top = lambda v: sum(v(k) * pow(np.prod([(k - e) for e in F if e != k], dtype=object) % P, -1, P) for k in F) % P; xs = lambda k: x.part[j][k - 1][0]; A0 = {**A, 0: [0] * 10}; el = {**{c: [0] for c in A}, 0: [1]}
            den = top(lambda k: at(el, k)[0] * xs(k)); ka = [at(A, 0), [0] * 10, u] + [[top(lambda k: F[k][e] - at(A0, k)[e] * xs(k)) * pow(den or 1, -1, P) % P for e in range(10)]] * bool(den)
            keys += [[(y + (o - bj) * z) % P for y, z in zip(u, k)] for k in ka for o in (0, 1, -1)]; old = u
        return {u for u, (c, y) in x.shut(l).items() if (l, u) not in x.keys and any(H(c2, k, 32) == y[:32] for k in keys for c2 in {c, 254})}
    say(n + 'no closed encrypted response or part opens with the keys of f peers', not any(tries(x, l, Cx) for x in full[:5] for Cx in (Hs[:f], Hs[-f:]) for l in Hs if l not in Cx))
    say(n + 'control: with f + 1 peers they open', all(len(tries(x, Hs[0], Hs[-f - 1:])) >= 2 for x in full[:3]))
    say(n + 'heads of all strings differ', all(len(v) == len(set(v)) for v in [[y[o:o + 32] for o in (0, 32) for x in full for l in Hs for c, y in x.shut(l).values()]]))
    # check
    x = upto(3, later.p); l = Hs[-1]; p = x.P[l]; G = x.G(l)
    for j in range(3):
        xs = {k: x.part[j][k][0] if k in x.part[j] else 7 + k for k in G}; tm = {k: [(a * xs[k] + z) % P for a, z in zip(B.late(l, k, x.p, 7740 + 20 * j, 10), B.late(l, k, x.p, 7750 + 20 * j, 10))] for k in G}
        ask = lambda k0, e: [[(v + (k == k0 and u == e)) % P for u, v in enumerate([xs[k]] + tm[k])] for k in G]; tk = lambda k, v: cs(74, B.key(l, k) + B.rid + bytes([l, l, 14]) + struct.pack('<II', 14, 0) + enc([k, x.p, j] + v), 32)
        say(n + 'check at row %d: zeros for true terms, a ticket for each false value' % j, all(tm[k] == x.term(j, k, l) for k in x.part[j] if k != l) and
            all(still(p, 'phase', bytes([x.p, 3, j]) + enc(sum(ask(k0, e), [])), want=b''.join(tk(k, v) if k == k0 else bytes(32) for k, v in zip(G, ask(k0, e)))) for k0 in [None, G[0], G[-1]] for e in range(11)))
    y = bytes([x.p, 3, 0]) + enc([0] * 11 * (w - 1)); say(n + 'check of another form changes nothing', all(still(p, 'phase', v) for v in (y[:-1], y + b'\0', y[:2] + b'\3' + y[3:], y[:2] + b'\xff' + y[3:], y[:3] + b'\xff' * 5 + y[8:], y[:2])))
    s1 = Phase(B, B.fresh(), b'\0\0m', (5,), early.p).whole(False); say(n + 'a list of one: check at row 1 is refused, challenge 2 ends the phase', not s1.m3 or still(s1.P[l], 'phase', bytes([s1.p, 3, 1]) + y[3:]) and W.call(s1.P[l], 'free', bytes([s1.p, 2, 1]) + bytes(45)) == b'' and state(s1.P[l]) == 4)
    s1 = Phase(B, B.fresh(), b'\0\0m', (5,), early.p); s1.begin(); s1.unseal(); say(n + 'a list of one: lk = 4 is refused', not s1.one() or still(s1.P[l], 'phase', s1.reply(2, l, lk=4)) and W.call(s1.P[l], 'phase', s1.reply(2, l, lk=3)))
    # free
    x = upto(3); p = x.P[l]; g = x.chal; good = x.freeing(l); dead = lambda v: (lambda c: W.call(c, 'free', v) == b'' and state(c) == 6 and not c.store[1].any())(lite(p))
    say(n + 'free of another form changes nothing', all(still(p, 'free', v) for v in (good[:-1], good + b'\0', good[:2] + b'\2' + good[3:], good[:2] + b'\xff' + good[3:], bytes([x.p + 1]) + good[1:], bytes([x.p + 24]) + good[1:], good[:3] + b'\xff' * 45, b'')))
    say(n + 'a notice on a phase never begun changes nothing', all(still(p, 'free', bytes([q, k, 0]) + bytes(45)) for q in range(256) if q != x.p for k in (0, 6)[q > 25:]))
    say(n + 'false keys end the process', all(dead(v) for v in [flip(good, 3 + 9 * e) for e in range(5)] + [flip(good, 10), flip(good, -2), x.freeing(Hs[0]), flip(good, 1), flip(good, 1, 2), flip(flip(good, 2), 5)] + [good[:1] + bytes([u, 0]) + enc(B.K(l, x.p, u // 2, 0)) for u in range(6)]))
    say(n + 'replies after message 3, true or moved, change nothing', all(still(p, 'phase', x.reply(r, l, x.list(r, {j: [u] for j in Hs}))) for r in (1, 2) for u in (0, 1)))
    c = lite(p); say(n + 'bit 1 gives the encrypted response of message 3', W.call(c, 'free', x.freeing(l, 1)) == x.shut(l)['encresp', g][1] and W.call(p, 'free', good) == b'' and seen(c, 2) == seen(p, 2))
    say(n + 'after the end all calls change nothing', all(still(p, e, v) for e, v in (('free', good), ('free', x.freeing(l, 1)), ('phase', x.reply(2, l)), ('phase', x.reply(1, l)), ('phase', x.slots(l)), ('phase', bytes([x.p]) + y[1:]))))
    q = x.p + 1; ok = lambda p, *I: bool(W.call(lite(p), 'begin', rq(Hs, Hs, I), b'\0\0r'))
    say(n + 'later nonces return once, the others never', ok(p, 33, 34, 1024 + q) and not any(ok(p, c, 1024 + q) for c in (0, 1, 2, 32, 65, 66)) and not ok(p, 5, 1024 + x.p) and not ok(x.P[Hs[0]], 33, 1024 + q))
    x = next((u for u in full if 1 < u.chal < 6), early); p = lite(x.P[l]); W.call(p, 'free', x.freeing(l)); say(n + 'after challenge %d exactly the later nonces return' % x.chal, [c for c in (32, 33, 34) if ok(p, c, 1034)] == x.back())
    for r in (1, 2, 3):
        x = upto(r); p = x.P[l]; W.call(p, 'free', x.notice()); say(n + 'a notice after message %d spends the nonces' % r, state(p) == 4 and not any(ok(p, c, 1024 + q) for c in (0, 2, 32, 33, 34)) and ok(p, 3, 1024 + q) and still(p, 'phase', x.reply(min(r, 2), l)))
    # phases side by side, in any order of numbers, at holders that have skipped some
    for r in (1, 2, 3):
        for q in (early.p + 1, 23, (early.p - 1) % 24):
            if q >= len(B.valid) // 3: continue
            x = upto(r); ref = Phase(B, B.fresh(), b'\0\0in', (4, 5), q, A=Hs[:T]).whole(); y = Phase(B, {j: x.P[j] for j in Hs[:t]}, b'\0\0in', (4, 5), q, A=Hs[:T]).whole(False)
            assert all(y.call(j, 'free', y.freeing(j, 1)) == (y.shut(j)['encresp', y.chal][1] if y.chal < 6 else b'') for j in y.m1)
            if r < 2: x.sum.clear(); x.vt = {k: v for k, v in x.vt.items() if k[0] != Hs[0] or w == t}; x.unseal(); x.one()
            if r < 3: x.two(); x.rows()
            say(n + 'phase %d inside, after message %d' % (q, r), x.m3 == early.m3 and all(y.m3[j] == ref.m3[j] for j in y.m3) and y.chal == ref.chal and W.call(x.P[Hs[0]], 'free', x.freeing(Hs[0], 1)) == x.shut(Hs[0])['encresp', x.chal][1])
    x = upto(2, 0); y = Phase(B, x.P, b'\0\0in', (4,), 1); y.begin(); [y.call(j, 'free', y.notice()) for j in Hs]; x.two(); say(n + 'a list of one and its notice leave phase 0 whole', x.m3 and x.m3 == runs[0].m3, 'first valid kit %d' % B.valid[0])
    procs = B.fresh(); left = list(range(32)); k = op = 0
    for q in range(min(24, len(B.valid) // 3) - 1, -1, -1):
        if not left: break
        left.sort(); I, left = left[:3], left[3:]; x = Phase(B, procs, b'\0\0w%d' % q, I, q).whole(); left += x.back(); k += 1; op += x.chal < 6
    say(n + 'a whole batch with reuse, numbers falling', op > k / 2 and all(state(p) == 4 for p in procs.values()), '%d of %d open' % (op, k))
if 'b' not in sys.argv[2:]: play(1, 3, 1, 5, 3, list(range(5)), 2, 5)
if 'a' not in sys.argv[2:]: play(2, 3, 2, 9, 3, [0, 1, 3, 4, 6, 7, 8], 2, 7)
print('calls without effect that write to the secret scratch:', sorted(x[:2] for x in scratch if x[2]))
print('%d of %d plays as expected' % (sum(res), len(res))); sys.exit(not all(res))
