"""accuse.py OUT: a false prosecution. In each round of a batch (N = 8, f = 2, seven holders) all senders are put to all tests of the coordinator, on the true messages and with
changed messages of parties 1 and 4; only these are named. Then processor time of the coordinator for a batch and a replay. PLANT=17 or 18 (through named) PLANTED=coord.so of plants.sh adds a false blame."""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/thaw.so'), seed=b'accuse'); W.committee(1, 5, 2, 8, 3); fp = W.keygen(1); W.judge = True; rnd = random.Random(1); n = collections.Counter(); S = list(range(8))
def xor(m, *off): b = bytearray(m); [b.__setitem__(o % len(b), b[o % len(b)] ^ 1 + rnd.randrange(255)) for o in off]; return bytes(b)
def trial(r, m, rep):
    if rep is not None or r == 50: return
    h = 64 * (7 if r > 18 else 8)
    for t in range(12):
        x = list(m); u = rnd.choice((0, 1919, 1920, 23765, rnd.randrange(23766))); o = C.create_string_buffer(128)
        for j in (1, 4)[:t % 3]: x[j] = xor(m[j], h + 9 * u - 6 * (u // 23765) + rnd.choice((0, 6))) if t > 6 else rnd.choice((xor(m[j], rnd.randrange(h)), xor(m[j], h + 8), xor(m[j], -1), m[j] + b'\0', m[j ^ 1], xor(m[j], rnd.randrange(1 << 24))))
        a, k = bufs(x); W.r.l.coord_accuse(C.c_void_p(W.h), a, u, o)
        for j in S: n['tests'] += m[j] is not None; n['FRAMED'] += o.raw[j] > 0 and x[j] == m[j]; n.update(y for b, y in ((3, 'forms'), (4, 'message 20'), (8, 'lists')) if o.raw[j] & b)
    if r == 20:
        x = list(m); x[4] = m[4][:h] + bytes([m[4][h] ^ 1]) + m[4][h + 1:]; F = Findings(); W.r.round(W.h, x); W.r._go(lambda p, q: W.r.l.coord_failed(W.h, p, q, C.byref(F)), x); n['FRAMED'] += F.show()['cheat'] != [4]
assert isinstance(W.batch(1, fp, S, 2, 7, trial), dict); print(dict(n), flush=True)
def spoil(r, m, rep, o=512):
    if (r, rep) == (12, None): m[1] = m[1][:o] + bytes([m[1][o] ^ 1]) + m[1][o + 1:]
if os.environ.get('PLANTED'):      # the C of PLANTED blames party 0 for a false form in round 5, after a false value of party 1 in round 3
    W.r.l.coord_free(W.h); W.r = Coord(os.environ['PLANTED']); e = W.batch(1, fp, S, 2, 7, lambda r, m, rep: spoil(r + 9, m, rep)); print('planted', e, W.found.show()); n['FRAMED'] += (e, W.found.show()['cheat']) != ((5, -1, 0), [1])
for x in sys.argv[1:2]:
    W.r.l.coord_free(W.h); W.r = Coord(x + '/thaw.so'); W.batch(1, fp, S, 2, 7); t = W.r.time; W.r.l.coord_free(W.h); e = W.batch(1, fp, S, 2, 7, spoil); print(x, 'batch %.2f s, replay after round %d %.1f s' % (t, e[0], W.judged), W.found.show()['cheat'])
sys.exit(n['FRAMED'] > 0 or len(+n) < 4)
