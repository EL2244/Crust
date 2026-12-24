"""judge.py OUT: a cheating party in a batch, and what the coordinator finds by handed tags and replay; then the choice of a new set."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'judge'); res = []; W.judge = True
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
def flip(*l):
    def t(r, m, rep):
        for n, who, off in l:
            if r == n and rep is None: b = bytearray(m[who]); b[off] ^= 1; m[who] = bytes(b)
    return t
def drop(n, who, x=b''):
    def t(r, m, rep):
        if r == n and rep is None: m[who] = x
    return t
for kind, N, kap, w in (('packed', 7, int(os.environ.get('KAP', 2)), 5),):
    if len(sys.argv) > 2 and kind not in sys.argv: continue
    d = 1 + kap; W.committee(d, 3, 1, N); W.judge = False; fp = W.keygen(d); W.judge = True; S = list(range(N)); k = 9 + (kap > 0); h = 48 * N
    def go(t): e = W.batch(d, fp, 32, S, kap, w, t); return (e[0], W.found.show()) if isinstance(e, tuple) else (0, None)
    named = lambda f, c: f and f['cheat'] == [c] and not f['pairs'] and not f['silent']
    paired = lambda f, c: f and not f['cheat'] and not f['silent'] and f['pairs'] and all(c in p for p in f['pairs'])
    say(kind + ': an honest batch passes the tests of the coordinator', go(None)[0] == 0)
    for n in range(int(os.environ.get('FROM', 2)), k + 8, int(os.environ.get('STEP', 1))):
        for who in ((1,) if not kap else (1, 6) if n <= 11 or n in (13, 15, 17) else (1,)):
            off = 0 if n == 2 else h + (512 if n == 4 and who == 1 else 337920 if n == 3 and who == 1 and kap else 0)
            r, f = go(flip((n, who, off))); say('%s: a false value of %d in round %d' % (kind, who, n), named(f, who), 'round %d %s' % (r, f))
    r, f = go(flip((2, 1, -12000))); say(kind + ': a false piece in the deal', named(f, 1), 'round %d %s' % (r, f))
    r, f = go(flip((k + 7, 1, h + 60))); say(kind + ': a false share in the last list of the check', named(f, 1), 'round %d %s' % (r, f))
    for n, o in ((k + 9, 5), (k + 10, 5), (k + 9, 15500), (k + 10, 7800)): r, f = go(flip((n, 1, 48 * (w or N) + o))); say('%s: a false value in round %d, after the commit point' % (kind, n), named(f, 1), 'round %d %s' % (r, f))
    r, f = go(flip((5, 1, h), (7, 2, h))); say(kind + ': the earlier of two false values', named(f, 1), 'round %d %s' % (r, f))
    r, f = go(flip((3, 1, -1))); say(kind + ': a false echo tag', paired(f, 1), 'round %d %s' % (r, f))
    r, f = go(flip((6, 1, 0))); say(kind + ': a false view tag', paired(f, 1), 'round %d %s' % (r, f))
    r, f = go(flip((6, 1, h - 48))); say(kind + ': a seal that does not open', f['silent'] == [1] and not f['cheat'] and not f['pairs'], 'round %d %s' % (r, f))
    r, f = go(drop(6, 1)); say(kind + ': silence', f['silent'] == [1] and not f['cheat'], str(f))
    r, f = go(drop(6, 1, b'\2')); say(kind + ': a false complaint', f['pairs'] == [(1, 2)] and not f['cheat'], str(f))
    r, f = go(drop(6, 1, b'x' * 20)); say(kind + ': a false form', named(f, 1), str(f))
    def both(r, m, rep):      # a false view tag closes the seal of party 0, and the own message is one byte longer
        if r == 3 and rep is None: b = bytearray(m[1]); b[0] ^= 1; m[1] = bytes(b) + b'x'
    got = [go(both)[1] for _ in range(int(os.environ.get('RACE', 3)))]; say(kind + ': a false form beside a closed seal', all(named(f, 1) or paired(f, 1) for f in got), str(got[0]))
    r, f = go(flip((4, 1, h))); say(kind + ': a false seed in the audit', named(f, 1), str(f))
    r, f = go(flip((6, 1, h), (99, 1, -1))); say(kind + ': a false key in the disclosure', named(f, 1), str(f))
    r, f = go(flip((6, 1, h), (99, 1, 0))); say(kind + ': a false tag on the disclosure', paired(f, 1), str(f))
    r, f = go(flip((6, 1, h), (99, 1, 112 * (N - 1)))); say(kind + ': a disclosure that does not open', named(f, 1), str(f))
    def both(r, m, rep):      # false view tags toward two parties and a cut message, judged many times on all threads
        if r == 3 and rep is None:
            x = bytearray(m[2]); x[0] ^= 1; x[48] ^= 1; m[2] = bytes(x[:-40]); F = Findings()
            for _ in range(60): W.r.round(W.h, m); W.r._go(lambda p, q: W.r.l.coord_failed(W.h, p, q, C.byref(F)), m); seen.add(tuple(F.show()['cheat']))
    seen = set(); go(both); say(kind + ': a cut message with false tags names its sender on each try', seen == {(2,)}, str(seen))
    W.judge = False; B = W.batch(d, fp, 32, S, kap, w); seen = []
    def spoil(r, m, rep):      # each encrypted share of the response of signer 1 gets a false first byte
        if r == 3 and rep is None: x = bytearray(m[1]); x[270 * w::3872] = bytes(v ^ 1 for v in x[270 * w::3872]); m[1] = bytes(x)
    for _ in range(8): s = W.sign(B, b'\0\0m', tamper=spoil); seen.append((W.chal, len(s)))
    say(kind + ': a spoiled encrypted response gives a notice, and the coordinator has no call that names its place', (6, 0) in seen and not hasattr(W.r.l, 'phase_shut'), str(seen)); W.judge = True
    def wide(r, m, rep):      # the first value in each encrypted share of the response leaves its range
        if r == 3 and rep is None:
            for i in range(len(m)): x = bytearray(m[i]); x[270 * w + 34::3872] = bytes(v ^ 128 for v in x[270 * w + 34::3872]); m[i] = bytes(x)
    W.judge = False; seen = [(len(W.sign(B, b'\0\0m', tamper=wide)), W.freed[0][1] < 6) for _ in range(4)]; W.judge = True
    say(kind + ': a value out of range in an opened share gives no signature, and free holds the keys', (0, True) in seen and not any(x[0] for x in seen), str(seen))
    c = Chooser(N, 3, 1); b = C.create_string_buffer(128); tries = 0
    while True:      # party 1 cheats whenever it is chosen, first by a false tag
        n = W.r.l.choose(C.byref(c), 5, b); T = list(b.raw[:n]); tries += 1; p = T.index(1) if 1 in T else None
        e = W.batch(d, fp, 32, T, 2, 3, tamper=None if p is None else flip((3, p, -1)))
        if isinstance(e, dict) or tries > 5: break
        W.r.l.note(C.byref(c), C.byref(W.found))
    say(kind + ': a new set passes', isinstance(e, dict), 'after %d batches, set %s' % (tries, T))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
