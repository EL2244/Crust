"""large.py OUT COORD.so N f kappa: a large committee with the coordinator and its glue from COORD.so (built with sanitizers): false messages of the last party in rounds 3 to 20, phases with each kind of fault, disputes, a replay after close.
PLANTS=1 (coordinator with planted lines): short buffers must end a copy of this process."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; import faults
N, f, kap = map(int, sys.argv[3:6]); W = World(CBack(sys.argv[1], inplace=True), Coord(sys.argv[2]), seed=b'large'); W.committee(1, 2 * f + 1, f, N, f + 1); fp = W.keygen(1); W.judge = True; S = list(range(N)); h = 64 * N; z = N - 1; res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, '%d s' % time.process_time(), flush=True)
K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x)); say('table', not K.rows().open and K.keeps(z))
xor = lambda m, o: m[:o % len(m)] + bytes([m[o] ^ 1]) + m[o % len(m) + 1:]
def ends(k, go):
    if os.environ.get('PLANTS'):
        if os.fork() == 0:
            try: os.close(2); C.c_int.in_dll(W.r.l, 'plant_on').value = k; go()
            finally: os._exit(0)      # an error in Python is no finding of the sanitizer
        say('planted %d is seen' % k, os.wait()[1])
def trial(r, m, rep):
    for o, how in {3: [(h - 65, 'claims'), (h - 1, 'claims')], 4: [(h, 'cheat' if z <= 2 * f else 0)], 18: [(h - 1, 'claims')], 19: [(h, 'cheat'), (h + 213885, 'cheat')], 20: [(h, 'cheat'), (-32 * z - 3, 'cheat')]}.get(r, []) if rep is None else []:
        if not how: continue
        x = list(m); x[z] = xor(m[z], o); F = Findings(); W.r.round(W.h, x); go = lambda: W.r._go(lambda p, q: W.r.l.coord_failed(W.h, p, q, C.byref(F)), x)
        if r in (18, 19): ends(80 - r, go)
        go(); g = F.show(); G = K.judge(F).show()
        say('round %d, byte %d' % (r, o), g[how] and G['cheat'] + G['silent'] == [z], '%d claims' % len(g['claims']))
B = W.batch(1, fp, S, kap, N, trial); say('batch', isinstance(B, dict)); ends(63, lambda: W.sign(B, b'\0\0m'))
for k in ('none',) + faults.KINDS + ('responses',):
    bad = S[::-3][:min(f, N - B['t'])] if k != 'none' else []
    def tamper(v, c, a):
        for j in bad if a else []: a[j] = a[j] and faults.lie(k, c[j], a[j], N, f, 3, j)
    B['left'] = [c for c in B['left'] if c < 32]; s = W.sign(B, b'\0\0m', tamper=tamper); F = W.found; g = F.show(); F.nk = min(F.nk, 3); G = K.judge(F).show()
    say('phase: ' + k, s is not None and all(verify(B['pk'], b'\0\0m', y) for y in s) and set(G['cheat'] + G['silent']) <= set(bad), 'challenge %d, %d named, %d claims, %d with bit 1' % (W.chal, len(g['cheat']), len(g['claims']), sum(x and x[2] or 0 for x in W.freed)))
W.r.l.coord_free(W.h); B = W.procs = None
def spoil(r, m, rep):
    if (r, rep) == (4, None): m[z] = xor(m[z], h + 512 * (z <= 2 * f))
if not os.environ.get('NOREPLAY'): e = W.batch(1, fp, S, kap, N, spoil); say('replay after close', W.found.show()['cheat'] == [z], '%s, %.0f s' % (e, W.judged))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
