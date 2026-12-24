"""play.py TREE OUT [alone]: each call runs on the binary, with keccak_f replaced, and on the Python reference over the same permutation
(alone: on the binary only, at 128 parties). PERM, LEVEL and ARCH come from the environment."""
import ctypes as C, hashlib, os, sys
tree, out, alone, mode = sys.argv[1], sys.argv[2], len(sys.argv) > 3, int(os.environ['PERM'])
Pi = C.CDLL(out + '/libperm.so', C.RTLD_GLOBAL); U = C.c_uint64
Pi.sponge.argtypes = [C.c_char_p, U, C.c_char_p, U, U, C.c_int]; Pi.patch.argtypes = [C.c_void_p, U]; Pi.pinned.restype = C.c_void_p
class Sponge:
    def __init__(s, rate, pad, n, x=b''): s.a, s.x = (rate, pad, n), bytes(x)
    def update(s, x): s.x += bytes(x)
    def copy(s): return Sponge(*s.a, s.x)
    def digest(s, n=None): n = n or s.a[2]; o = C.create_string_buffer(n); Pi.sponge(o, n, s.x, len(s.x), *s.a[:2]); return o.raw
new, five = hashlib.new, {'shake_128': (168, 31, 0), 'shake_256': (136, 31, 0), 'sha3_256': (136, 6, 32), 'sha3_512': (72, 6, 64)}
x = bytes(range(250)); same = [Sponge(*a, x).digest(a[2] or 300) == getattr(hashlib, k)(x).digest(*[300] * (not a[2])) for k, a in five.items()]
same.append(Sponge(136, 4, 0, x).digest(300) == new('KECCAK-KMAC-256', x).digest(300))
if same != [mode == 0] * 5: sys.exit('the sponge against hashlib')
for k, a in five.items(): setattr(hashlib, k, lambda x=b'', a=a: Sponge(*a, x))
hashlib.new = lambda k, *a, **b: Sponge(136, 4, 0) if k == 'KECCAK-KMAC-256' else new(k, *a, **b)
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), tree + '/tests', tree + '/ref']
from parts import parts
from world import *
import moulin
B = CBack(out, inplace=True); img, at = parts(tree + '/binary/gen/' + os.environ['ARCH']); base = C.addressof(C.c_char.in_dll(B.L.l, 'moulin_image'))
if C.string_at(base, len(img)) != img or img[at['m_cshake_start'][0]:][:200] != C.string_at(Pi.pinned(), 200): sys.exit('other bytes')
if Pi.patch(base + at['m_keccak_f'][0], at['m_keccak_f'][1]): sys.exit('no patch')
calls, most, seen = U.in_dll(Pi, 'calls'), {}, {}
class Differs(Exception): pass
class Both:
    def __init__(s, c, p): s.c, s.p = c, p
    def go(s, how, e, *a):
        n = calls.value; r = getattr(s.c, how)(e, *a); most[e] = max(most.get(e, 0), calls.value - n); seen[e] = seen.get(e, 0) + 1
        if s.p and tuple(getattr(s.p, how)(e, *a)) != r: raise Differs(e)
        return r
    def start(s, *a): return s.go('start', *a)
    def call(s, *a): return s.go('call', *a)
    def copy(s): q = Both(s.c.copy(), s.p and s.p.copy()); q.who = s.who; return q
class Back:
    def proc(s): return Both(B.proc(), None if alone else moulin.Proc())
def need(x, what):
    if not x: sys.exit('fails: ' + what)
def over(pk, M, y): return moulin.verify(pk, moulin.H(moulin.H(pk) + M), y)
def play(T, f, N, b, kap, phases):
    W = World(Back(), Coord(out + '/coord.so'), seed=b'pi'); W.committee(1, T, f, N, b)
    def aside(n, procs, msgs):
        """close and handed, on clones"""
        if n in (3, 12):
            for e, x in (('close', b''), ('handed', bytes(64 * (N - 1)))): W.call(procs[0].copy(), e, x)
    W.log = aside; fp = W.keygen(1); need(isinstance(fp, bytes), 'key generation')
    def spoil(n, msgs, rep):
        if n == 1 and rep is None: msgs[0] = msgs[0][:99] + bytes([msgs[0][99] ^ 1]) + msgs[0][100:]
    if not alone:      # a changed ciphertext, so that a key comes from J; control: the reference with another J
        need(not isinstance(W.keygen(1, spoil), bytes), 'changed ciphertext'); J, moulin.mlkem.J = moulin.mlkem.J, moulin.mlkem.H
        try: W.keygen(1, spoil); need(0, 'control on J')
        except Differs as e: need(str(e) == 'first', 'control on J'); seen['first'] -= 1
        moulin.mlkem.J = J
    K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x)); need(not K.rows().open and K.keeps(0), 'table')
    G = W.batch(1, fp, list(range(N)), kap, N); need(isinstance(G, dict), 'batch'); W.log = None; good = 0
    ct = len(W.ek[1, 0]) - 96 * (os.environ['LEVEL'] == '65')
    for n in range(phases):
        M = b'\0\0' + bytes([n]) * [7, ct - 34, len(G['pk']) - 66][n % 3]      # inputs of mu as long as those of J and of tr
        s = W.sign(G, M, U=G['W'], A=G['W'][:N - n % 2], silent=[1] * (n == 3)); need(s is not None, 'phase')
        for y in s: need(over(G['pk'], M, y) and not over(G['pk'], M + b'!', y) and verify(G['pk'], M, y) == (mode == 0), 'verdicts'); good += 1
    need(good, 'no signature'); W.committee(2, T, f, N, b); fp2 = W.reshare(1, 2, fp, list(range(N - 2 * f - 1, N)))
    need(isinstance(fp2, bytes) and fp2[64:1000] == fp[64:1000], 'resharing'); return good
try: good = play(85, 42, 128, 85, 22, 2) if alone else play(3, 1, 5, 3, 2, 6)
except Differs as e:
    print('permutation %d: call %d, %s, differs' % (mode, sum(seen.values()), e)); sys.exit(mode != 9 or str(e) != 'keygen')
need(mode != 9 and len(seen) == 14, 'control or entries')
print('permutation %d, %s: %d calls%s, %d signatures, stock verifier %s' % (mode, '85 of 128' if alone else '3 of 5', sum(seen.values()), ' equal' * (not alone), good, 'refuses' if mode else 'accepts'))
print('  most calls of keccak_f:', ' '.join('%s %d' % (e, most[e]) for e in NAMES))
