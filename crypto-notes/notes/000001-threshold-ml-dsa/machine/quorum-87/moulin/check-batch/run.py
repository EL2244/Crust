"""run.py OUT: the coordinator names a false party in batches, and its record serves a phase; the build is that of ../check/run.py."""
import os, ctypes, glob, shutil
exec(open(os.path.dirname(os.path.abspath(__file__)) + '/../check/run.py').read().split('\ndef signs')[0])
W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'play'); W.committee(1, 3, 1, 4, 2); fp = W.keygen(1); W.judge = True; S = [0, 1, 2, 3]; n = 0
for at, how in ((3, lambda m: m[:-1]), (4, lambda m: flip(m, 864)), (19, lambda m: flip(m, 261)), (19, lambda m: flip(m, 214141)), (20, lambda m: flip(m, 256)), (0, None)):
    def tamper(r, m, rep):
        if (r, rep) == (at, None): m[2] = how(m[2])
    B = W.batch(1, fp, S, 1, 4, tamper)
    if W.found.show()['cheat'] != [2] * (at > 0) or isinstance(B, dict) != (at == 0): sys.exit('wrong finding in round %d: %r' % (at, W.found.show()))
    if at: W.r.l.coord_free(W.h)
n = sum(verify(B['pk'], b'\0\0%d' % k, y) for k in range(4) for y in W.sign(B, b'\0\0%d' % k))
if not n: sys.exit('no signature')
if not all((ctypes.c_long * 9).in_dll(W.r.l, 'batchcoord_calls')): sys.exit('an entry was not called')
# A planted line blames party 0 in round 3; the coordinator refuses, and the replay names party 2.
shutil.copytree(H + '/caller', out + '/plant'); x = open(H + '/caller/coord_rounds.h').read(); open(out + '/plant/coord_rounds.h', 'w').write(x.replace('if (!ok) code[i] = -1; }', 'if (!ok || (r->batch && n == 3 && !i)) code[i] = -1; }'))
subprocess.run(['gcc', '-O1', '-w', '-fPIC', '-shared', '-I' + H + '/gen/c', out + '/plant/coord.c', *[x for n in ('core', 'batchcoord', 'phase', 'batch') for x in glob.glob(out + '/%s.o' % n)], '-o', out + '/plant.so'], check=True)
W.r = Coord(out + '/plant.so'); at, how = 2, lambda m: flip(m, 0)
if (x := (W.batch(1, fp, S, 1, 4, tamper), W.found.show()['cheat'])) != ((3, -1, 0), [2]): sys.exit('a false blame stands: %r' % (x,))
print('six false parties named, a false blame refused,', n, 'messages after the batches: signed')
