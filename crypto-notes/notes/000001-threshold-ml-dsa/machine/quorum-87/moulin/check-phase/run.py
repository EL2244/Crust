"""run.py OUT: the printed coordinator signs with a false holder, names it, and hears a claim; the build is that of ../check/run.py."""
import os, ctypes
exec(open(os.path.dirname(os.path.abspath(__file__)) + '/../check/run.py').read().split('\ndef signs')[0])
W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'play'); W.committee(1, 3, 1, 4, 2); fp = W.keygen(1); W.judge = True; S = [0, 1, 2, 3]; n = 0
B = W.batch(1, fp, S, 1); K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x))
if K.rows().open: sys.exit('no table')
for wave, at, names, late in ((0, 0, [], []), (1, 256, [2], []), (2, 0, [2], []), (3, 0, [2], []), (1, 0, [], [2])) * 2:
    def tamper(v, calls, ans):
        if ans and v == wave: ans[2] = flip(ans[2], at)
    B['left'] = [c for c in B['left'] if c < 32]; M = b'\0\0%d' % n; s = W.sign(B, M, tamper=tamper); G = K.judge(W.found).show(); n += len(s or [])
    if s is None or not all(verify(B['pk'], M, y) for y in s) or (G['cheat'], G['silent'], G['open']) != (names, late, 0): sys.exit('wrong phase: %d, %r' % (wave, G))
if n < 5: sys.exit('too few signatures')
if not all((ctypes.c_long * 9).in_dll(W.r.l, 'core_calls')): sys.exit('an entry was not called')
print(n, 'messages with a false holder, which is named or left out: signed')
