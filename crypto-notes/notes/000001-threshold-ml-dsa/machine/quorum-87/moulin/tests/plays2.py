"""plays2.py OUT: false conversions in key generation."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; R = Coord(os.environ.get('COORD', out) + '/coord.so'); W = World(CBack(out, inplace=True), R, seed=b'plays2'); res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
W.committee(1, 3, 1, 5, 3); files = lambda: sum(len(v) for v in W.files.values()); LP = 17667
def party(offs):
    def t(r, m, rep):
        if r == 24 and rep is None:
            b = bytearray(m[1])
            for o in offs: b[64 * 5 + o] ^= 1
            m[1] = bytes(b)
    return t
for who, mk in (('party', party),):   # a change of the Sum by the coordinator is the same play: it stops only because this coordinator keeps its own transcript hash
    for name, offs in (('s_1 modulo P', [9 * 100]), ('s_2 modulo P', [9 * 1000]), ('s_1 modulo q', [LP + 3 * 200]), ('s_2 modulo q', [LP + 3 * 2000]), ('a blind modulo P', [9 * 1922]),
                       ('a blind modulo q', [LP + 3 * 3844]), *[('the blind of row %d modulo %s' % (l, 'Pq'[z]), [LP + 3 * (3840 + l) if z else 9 * (1920 + l // 2) + 5 * (l % 2)]) for l in (48, 49, 64, 85) for z in (0, 1)], ('two places of s_2', [LP + 3 * 2000, LP + 3 * 2001]), ('bit 20 of s_2', [LP + 3 * 2000 + 2])):
        f0 = files(); g = W.keygen(1, mk(offs)); say('false conversion by a %s: %s' % (who, name), isinstance(g, tuple) and files() == f0, str(g if isinstance(g, tuple) else 'key written'))
# control: the same place in both moduli; if the two changes cancel, the key is the true one and signs
ok = stop = 0
for t in range(8):
    W.files.clear(); g = W.keygen(1, party([9 * 1000, LP + 3 * 2000]))
    if isinstance(g, tuple): stop += 1; continue
    ok += 1; last = g; keep = {p: list(v) for p, v in W.files.items()}
say('control: changes that cancel pass, others stop', ok and stop, '%d pass, %d stop' % (ok, stop))
if ok:
    W.files = keep; B = W.batch(1, last, list(range(5)), 2, 5); n = sum(verify(B['pk'], b'\0\0c%d' % i, x) for i in range(6) for x in W.sign(B, b'\0\0c%d' % i) or [])
    say('control: such a key signs', n >= 2, '%d of 6' % n)
print('%d of %d plays as expected' % (sum(res), len(res))); sys.exit(not all(res))
