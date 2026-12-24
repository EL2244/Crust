"""starts.py OUT [quick] [1 2 3]: 1 refused starts (on chosen stored shares); 2 repeated coins, other holders, a damaged stored share; 3 errors of a party in key runs and batches."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'starts'); res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True); ok or not os.environ.get('FIRST') or sys.exit(1)
quick = 'quick' in sys.argv; part = lambda k: not set('123') & set(sys.argv[2:]) or k in sys.argv[2:]; A = list(range(7))
def flip(n, who, off):
    def t(r, m, rep):
        if r == n and rep is None: b = bytearray(m[who]); b[off] ^= 1; m[who] = bytes(b)
    return t
files = lambda d: sum(len(v) for p, v in W.files.items() if p[0] == d)
if part('1'):
    # stores are large enough for each task, so only the tests refuse; the key is t = 0
    for c in ((6, 3, 2, 7, 4), (7, 5, 1, 6, 5), (8, 2, 1, 3, 2), (9, 7, 2, 7, 7)): W.committee(*c)
    size = W.b.sizes; W.b.sizes = lambda *a: (1 << 25, 200 << 20); fp = W.rnd(96) + bytes(8704); sec = bytes(23232) + W.rnd(8192)
    def go(d, i, e, inp, head=None, cut=(0, 0, 0), new=8, committee=None, me=None):
        a = bytearray(fp + W.description(d)[:12] + bytes([i]) if e in ('batch', 'leave') else bytes([i]) + W.description(d)); r = bytearray(W.description(new) if e in ('leave', 'join') else b''); f = e in ('batch', 'leave')
        if head: o = 8808 if f else 9; a[o:o + len(head)] = bytes(head)
        if committee: r[8:8 + len(committee)] = bytes(committee)
        x = [W.ek[d, i] + a + r, W.sk[d, i] + sec * f, W.rnd(72)]; x = [y + bytes(c) if c >= 0 else y[:c] for y, c in zip(x, cut)]
        P = W.b.proc(); o = P.start(e, inp, *map(bytes, x))[0]; assert o or not (P.store[0][:1 << 20].any() or P.store[1][:1 << 20].any()); return bool(o)
    bt = lambda S, kap=1, w=None, K=32, m=None: fp[:64] + bytes([K, kap, len(S) if w is None else w, len(S) if m is None else m] + S); rs = lambda S, x=(0, 0, 0): fp[:64] + bytes(list(x) + [len(S)] + S) + fp[64:]
    say('true starts pass', all(go(6, i, 'batch', x) for x in (bt(A[:5]), bt(A), bt(A, 2, 5), bt(A, 2), bt([0, 2, 4, 5, 6]), bt(A, 1, 5)) for i in (0, 4)) and go(6, 6, 'batch', bt(A, 2, 5)) and go(9, 3, 'batch', bt(A, 2)) and go(8, 2, 'batch', bt(A[:3])))
    for what, x in (('2f parties', bt(A[:4])), ('w = 2f', bt(A, 2, 4)), ('w above m', bt(A, 2, 8)), ('w = 0', bt(A, 1, 0)), ('kappa 0', bt(A, 0, 5)), ('kappa 0 and w 0', bt(A, 0, 0)), ('kappa too large', bt(A, 3)), ('kappa 2 at six', bt(A[:6], 2)),
                    ('kappa 129', bt(A, 129)), ('K = 28', bt(A, K=28)), ('K = 0', bt(A, K=0)), ('K = 64', bt(A, K=64)), ('S falling', bt([1, 0, 2, 3, 4])), ('a party twice', bt([0, 1, 2, 3, 3])), ('a party N', bt([0, 1, 2, 3, 7])),
                    ('a party 128 + i', bt([0, 1, 2, 3, 132])), ('a short list', bt(A[:5], m=6)), ('a long list', bt(A[:6], w=5, m=5)), ('a list of signers', bt(A[:5]) + bytes([3, 0, 1, 2])), ('an empty list after S', bt(A[:5]) + b'\0')):
        say('batch refused at all places: ' + what, not any(go(6, i, 'batch', x) for i in set(x[68:75]) if i < 7))
    say('batch and leave refused outside S', not go(6, 6, 'batch', bt(A[:5])) and not go(6, 6, 'leave', rs(A[:5])))
    say('at T > 2f + 1 a batch needs T parties and T holders', go(7, 0, 'batch', bt(A[:5])) and go(7, 0, 'batch', bt(A[:6], 2, 5)) and not any(go(7, 0, 'batch', x) for x in (bt(A[:4]), bt(A[:6], 1, 4), bt(A[:6], 2, 3))) and not go(9, 0, 'batch', bt(A, 1, 6)))
    say('resharing needs max(T, 2f + 1) old parties', all(go(d, 0, 'leave', rs(A[:5])) and go(8, 0, 'join', rs(A[:5]), new=d) and not go(d, 0, 'leave', rs(A[:4])) and not go(8, 0, 'join', rs(A[:4]), new=d) for d in (6, 7)))
    for what, x in (('S falling', rs([1, 0, 2, 3, 4])), ('a party twice', rs([0, 1, 2, 3, 3])), ('a party N', rs([0, 1, 2, 3, 7])), ('K', rs(A, (32, 0, 0))), ('kappa', rs(A, (0, 1, 0))), ('w', rs(A, (0, 0, 5))), ('t off pk', rs(A)[:-2] + b'\x40\0')):
        say('leave and join refuse: ' + what, not go(6, 0, 'leave', x) and not go(8, 0, 'join', x, new=6))
    say('numbers must rise', not go(9, 0, 'leave', rs(A)) and not go(6, 0, 'leave', rs(A), new=6) and not go(8, 0, 'join', rs(A), new=9))
    def six(h7, h3): return dict(batch=go(6, 0, 'batch', bt(A), h7), keygen=go(6, 0, 'keygen', b'', h7), leave=go(6, 0, 'leave', rs(A), h7), leave_new=go(6, 0, 'leave', rs(A), committee=h3),
                                 join=go(8, 0, 'join', rs(A), h3, new=6), join_old=go(8, 0, 'join', rs(A), new=6, committee=h7))
    for what, h7, h3 in (('T = N', [7], [3]), ('b = f + 1', [3, 194, 7, 3], [2, 193, 3, 2]), ('b = 2f + 1', [3, 194, 7, 5], [2, 193, 3, 3]), ('b = T', [7, 194, 7, 7], [3, 193, 3, 3]), ('N = 2f + 1', [4, 195, 7, 7], [2])):
        got = six(h7, h3); say('a head with %s passes all starts' % what, all(got.values()), str([k for k in got if not got[k]]))
    for what, h7, h3 in (('f without 192', [5, 2], [3, 1]), ('128 + f', [3, 130], [2, 129]), ('64 + f', [3, 66], [2, 65]), ('128 + T in place of 192 + f', [131, 2], [130, 1]), ('128 + T too', [131], [130]), ('T = f', [2], [1]), ('T = 0', [0], [0]), ('T above N', [8], [4]), ('f = 0', [3, 192, 7, 1], [2, 192, 3, 1]),
                         ('2f above N', [5, 196, 7, 5], [3, 194, 3, 3]), ('f = 63', [7, 255], [3, 255]), ('b = f', [3, 194, 7, 2], [2, 193, 3, 1]), ('b = 0', [3, 194, 7, 0], [2, 193, 3, 0]),
                         ('b above 2f + 1', [3, 194, 7, 6], [2, 193, 3, 4]), ('b above T', [6, 194, 7, 7], [3, 193, 3, 4]), ('b = 128 + 3', [3, 194, 7, 131], [2, 193, 3, 131])):
        got = six(h7, h3); say('a head with %s is refused by all starts' % what, not any(got.values()), str([k for k in got if got[k]]))
    say('of all bytes for f only 192 + f passes', [x for x in range(256) if go(6, 0, 'keygen', b'', [7, x, 7, 7])] == [193, 194, 195] == [x for x in range(256) if go(6, 0, 'leave', rs(A), [7, x, 7, 7])])
    say('stored shares with N = 2f or above 128 are refused', not any(go(6, 0, e, x, [3, 194, n]) for n in (4, 129, 255) for e, x in (('batch', bt(A[:5])), ('leave', rs(A[:5])))))
    for e, d, x, nw in (('batch', 6, bt(A), 8), ('keygen', 6, b'', 8), ('leave', 6, rs(A), 8), ('join', 8, rs(A), 6)):
        got = [(k, c) for k in range(3) for c in (-1, 1) if go(d, 0, e, x, cut=[c * (j == k) for j in range(3)], new=nw)] + [c for c in (x + b'\0', x[:-1] or b'\0\0') if go(d, 0, e, c, new=nw)]
        say(e + ': exact lengths of inp, msg, priv and coins', go(d, 0, e, x, new=nw) and not got, str(got)[:60])
        a, b = size(e, x, W.ek[d, 0] + (fp + W.description(d)[:12] + b'\0' if e in ('batch', 'leave') else b'\0' + W.description(d)) + (W.description(nw) if e in ('leave', 'join') else b'')); got = []
        for z in ((a, b), (a - 1, b), (a, b - 1), (0, 0)): W.b.sizes = lambda *y: z; got.append(go(d, 0, e, x, new=nw))
        W.b.sizes = lambda *y: (1 << 25, 200 << 20); say(e + ': the sizes of the caller are the least that pass', got == [True, False, False, False], str(got))
    W.b.sizes = size; sys.path.insert(0, sys.path[0] + '/../ref'); import moulin, mldsa; g = np.random.default_rng(3); got = {b'': 0, b'\0': 0}
    for n in range(8):      # Assemble on a key of one party, on inputs that sign
        rho = W.rnd(32); s = g.integers(-2, 3, 3840); pk = rho + mldsa.pack(10, (moulin.abar(rho, s) % moulin.Q + 4095) >> 13); y = np.append(g.integers(-2**18, 2**18, 1792), [0] * 2048); wb = mldsa.rd14(moulin.abar(rho, y) % moulin.Q).astype('<u2').tobytes()
        for m in got:
            c = moulin._pick(rho, moulin.H(moulin.H(pk) + m), wb)
            if c: got[m] += bool(W.b.L.entry('j_asm', [np.zeros(0, np.uint8)] * 2, pk + c[0][0].to_bytes(2, 'little') + wb + moulin.encQ((y[:1792] + mldsa.mul_c(c[0][3], s[:1792])) % moulin.Q), m)[0])
    say('Assemble signs a message of one byte and refuses the empty one', got[b'\0'] > 3 and not got[b''], str(got))
if part('2') or part('3'): W.committee(1, 3, 1, 4, 3); fp = W.keygen(1); S = A[:4]; W.committee(4, 2, 1, 3, 3)
if part('2'):
    def twice(rep, w2=4):
        co = [W.rnd(64) + bytes(8) for _ in S]; outs = []
        for w in (4, w2):
            st = W.start; W.start = lambda p, e, o, inp, c=None: st(p, e, o, inp, co[p[1]] if p[1] in rep else None)
            def stop(r, m, x):
                if r == 2 and x is None: outs.append(list(m)); m[0] = b''
            W.batch(1, fp, S, 1, w, tamper=stop); W.start = st
        assert len(outs) == 2 and all(outs); return outs
    o = twice({0, 1, 2}); say('repeated coins at three of four: no message of round 2 repeats', all(a and a[:64] != b[:64] for a, b in zip(*o)))
    o = twice(set(S), 3); say('repeated coins at all, other holders: no message of round 2 repeats', all(a and a[:64] != b[:64] for a, b in zip(*o)))
    o = twice(set(S)); say('repeated coins at all: round 2 repeats byte for byte', o[0] == o[1])
    st = W.start; W.start = lambda p, e, o, inp, c=None: st(p, e, o, inp[:66] + b'\3' + inp[67:] if p[1] == 1 else inp, c); g = W.batch(1, fp, S, 1, 4); W.start = st
    say('one party on another w: the batch stops by round 3', isinstance(g, tuple) and g[0] <= 3, str(g))
    x = W.files[1, 1]; good = x[0]; x[0] = (good[0], bytes(4096) + good[1][4096:]); g = W.batch(1, fp, S[:3], 1, 3); x[0] = good
    say('a zero page in a share stops the batch (the caller must catch it before: rule D3)', isinstance(g, tuple), str(g if isinstance(g, tuple) else ''))
if part('3'):
    # a party adds an error to a value under the seal (64 (m - 1) bytes of tags, 64 zero bytes): no run passes
    f0 = files(1); got = [W.keygen(1, flip(n, 0, 64 * 4)) for n in range(4, 23, 1 + 5 * quick)]
    say('error in rounds of key generation', all(isinstance(g, tuple) for g in got) and files(1) == f0, str([g[0] for g in got if isinstance(g, tuple)]))
    got = [W.keygen(1, flip(n, 1, 64 * 4 + o)) for n, o in ((24, 3), (24, 17700), (25, 3), (26, 3), (27, 3), (27, 390), (27, 400), (27, 3723))]; say('error after the commit point of key generation', all(isinstance(g, tuple) for g in got), str([g[0] for g in got]))
    f0 = files(4); got = [W.reshare(1, 4, fp, S, flip(n, 0, 64 * 7 * (n > 2) + (64 if n == 6 else 0) * 6)) for n in (2, 4, 5, 6)]
    say('error in a resharing', all(isinstance(g, tuple) for g in got) and files(4) == f0, str(got))
    got = [W.batch(1, fp, S[:3], 1, 3, tamper=flip(n, n % 3, 64 * 3 + (512 if n == 4 else 460800 if n == 3 else 0))) for n in (range(3, 21), (4, 11, 19))[quick]]
    say('error in rounds of a batch at kappa 1, three parties', all(isinstance(g, tuple) for g in got), str([g[0] if isinstance(g, tuple) else 0 for g in got]))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
