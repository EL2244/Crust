"""plays2.py OUT WOUT: false conversions, and this program against chained-44 (build WOUT, its tests in WTESTS) on equal coins."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; R = Coord(os.environ.get('COORD', out) + '/coord.so'); W = World(CBack(out, inplace=True), R, seed=b'plays2'); res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
W.committee(1, 3, 1, 5); files = lambda: sum(len(v) for v in W.files.values()); LP = 12893
def party(offs):
    def t(r, m, rep):
        if r == 24 and rep is None:
            b = bytearray(m[1])
            for o in offs: b[48 * 5 + o] ^= 1
            m[1] = bytes(b)
    return t
def coord(offs):
    def t(r, m, rep):
        if r == 24 and rep:
            for j in range(len(rep)):
                b = bytearray(rep[j])
                for o in offs: b[8 + o] ^= 1
                rep[j] = bytes(b)
    return t
for who, mk in (('party', party),):   # a change of the Sum by the coordinator is the same play: it stops only because this coordinator keeps its own transcript hash
    for name, offs in (('s_1 modulo P', [9 * 100]), ('s_2 modulo P', [9 * 1000]), ('s_1 modulo q', [LP + 3 * 200]), ('s_2 modulo q', [LP + 3 * 2000]), ('a blind modulo P', [9 * 1410]),
                       ('a blind modulo q', [LP + 3 * 2820]), ('two places of s_2', [LP + 3 * 2000, LP + 3 * 2001]), ('bit 20 of s_2', [LP + 3 * 2000 + 2])):
        f0 = files(); g = W.keygen(1, mk(offs)); say('false conversion by a %s: %s' % (who, name), isinstance(g, tuple) and files() == f0, str(g if isinstance(g, tuple) else 'key written'))
# control: the same place in both moduli; if the two changes cancel, the key is the true one and signs
ok = stop = 0
for t in range(8):
    W.files.clear(); g = W.keygen(1, party([9 * 1000, LP + 3 * 2000]))
    if isinstance(g, tuple): stop += 1; continue
    ok += 1; last = g; keep = {p: list(v) for p, v in W.files.items()}
say('control: changes that cancel pass, others stop', ok and stop, '%d pass, %d stop' % (ok, stop))
if ok:
    W.files = keep; B = W.batch(1, last, 32, list(range(5)), 2, 5); n = sum(verify(B['pk'], b'\0\0c%d' % i, x) for i in range(4) for x in W.sign(B, b'\0\0c%d' % i) or [])
    say('control: such a key signs', n >= 2, '%d of 4' % n)
if len(sys.argv) > 2:
    import importlib.util
    sp = importlib.util.spec_from_file_location('world44', os.environ['WTESTS'] + '/world.py'); w4 = importlib.util.module_from_spec(sp); sp.loader.exec_module(w4)
    V = w4.World(w4.CBack(sys.argv[2], inplace=True), w4.Coord(sys.argv[2] + '/coord.so'), seed=b'x'); X = World(W.b, R, seed=b'x')
    for Y in (V, X): Y.committee(1, 3, 1, 5); Y.committee(2, 3, 1, 5)
    say('make on equal coins: equal keys and secrets (the same KEM)', all(V.sk[1, i] == X.sk[1, i] and V.ek[1, i] == X.ek[1, i] for i in range(5)))
    co = [W.rnd(64) + struct.pack('<Q', 1) for _ in range(5)]; st = lambda Y, i: Y.start((1, i), 'keygen', 1, b'', co[i])[1]
    a, a2, b = [st(X, i) for i in range(5)], [st(X, i) for i in range(5)], [st(V, i) for i in range(5)]
    say('control: equal coins repeat round 1 in one program', a == a2 and all(a))
    say('chained-44 and this program on equal coins: nonces and ciphertexts differ', all(b) and all(x[:64] != y[:64] and all(x[64 + 1088 * k:][:64] != y[64 + 1088 * k:][:64] for k in range(4)) for x, y in zip(a, b)))
    f3, f4 = X.keygen(1), V.keygen(1); c = W.rnd(64) + struct.pack('<Q', 1)
    x = X.start((2, 0), 'join', 1, f3[:64] + bytes([0, 0, 0, 3, 0, 1, 2]) + f3[64:6624], c)[1]; y = V.start((2, 0), 'join', 1, f4[:64] + bytes([0, 0, 0, 3, 0, 1, 2]) + f4[64:4448], c)[1]
    say('the same for a new party of a resharing', x and y and x[:64] != y[:64])
    x = X.start((1, 0), 'batch', 1, f3[:64] + bytes([32, 2, 5, 5, 0, 1, 2, 3, 4]), c)[1]; y = V.start((1, 0), 'batch', 1, f4[:64] + bytes([32, 2, 5, 5, 0, 1, 2, 3, 4]), c)[1]
    say('the same for a batch, each on its own stored share', x and y and x[:64] != y[:64])
    class Big(CBack):
        def sizes(s, e, inp, msg): return (0, 0) if e == 'make' else (60000000, 120000000)
    class Big4(w4.CBack):
        def sizes(s, e, inp, msg): return (0, 0) if e == 'make' else (60000000, 120000000)
    F3, F4 = dict(X.files), dict(V.files); X.b, V.b = Big(out, inplace=True), Big4(sys.argv[2], inplace=True); X.files, V.files = F4, F3
    x = X.start((1, 0), 'batch', 1, f4[:64] + bytes([32, 2, 5, 5, 0, 1, 2, 3, 4]), c)[1]; y = V.start((1, 0), 'batch', 1, f3[:64] + bytes([32, 2, 5, 5, 0, 1, 2, 3, 4]), c)[1]
    say('each program refuses a stored share of the other', x == b'' and y == b'')
print('%d of %d plays as expected' % (sum(res), len(res))); sys.exit(not all(res))
