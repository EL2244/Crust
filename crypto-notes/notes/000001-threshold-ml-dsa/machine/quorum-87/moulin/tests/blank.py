"""blank.py OUT: starts of key runs on a description with a blank line, a key whose vector t is 0. Control: a line that is 0 but for one coefficient passes."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'blank'); res = []
def say(name, ok): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, flush=True)
W.committee(1, 3, 1, 5); W.committee(2, 3, 1, 4); fp = W.keygen(1); S = [0, 1, 2, 4]; n = len(W.ek[1, 0]); start = W.start; inps = {}
W.start = lambda p, e, o, inp, c=None: start(p, e, o, inps.setdefault(e, inp), c); say('a resharing on true keys ends', not isinstance(W.reshare(1, 2, fp, S), tuple)); W.start = start
def go(p, e, other, line, key):
    """1 if party p starts with key in the place of line; a refused start leaves both stores zero"""
    true = W.ek[line]; W.ek[line] = key; P, o = start(p, e, other, inps.get(e, b'')); W.ek[line] = true
    assert o or not (P.store[0].any() or P.store[1].any()); return bool(o)
for p, e, other, read, unread in (((1, 0), 'keygen', 1, [(1, 1), (1, 4)], []), ((1, 3), 'keygen', 1, [(1, 0), (1, 2)], []), ((1, 1), 'leave', 2, [(2, 0), (2, 1), (2, 3)], []),
                                  ((2, 1), 'join', 1, [(2, 0), (2, 3), (1, 0), (1, 1), (1, 4)], [(1, 3)])):
    for what, key in (('a line of zeros', bytes(n)), ('t = 0 and a seed', bytes(n - 32) + W.rnd(32)), ('t = 0 written as 3329', b'\x01\x1d\xd0' * ((n - 32) // 3) + W.rnd(32))):
        say('%s at %d refuses %s' % (e, p[1], what), not any(go(p, e, other, x, key) for x in read))
        if unread: say('%s at %d does not read %s outside S' % (e, p[1], what), all(go(p, e, other, x, key) for x in unread))
    for what, key in (('the first', b'\1' + bytes(n - 1)), ('the last', bytes(n - 33) + b'\1' + bytes(32))):
        say('%s at %d takes t = 0 but for %s byte' % (e, p[1], what), all(go(p, e, other, x, key) for x in read))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
