#!/usr/bin/env python3
"""word.py ADAPTER.so DIR: the mean time of the inputs of the finer test in DIR (time.sh, group encoded) by the low seven bits of a
coefficient of c t0. Prints the coefficient and residue that go most with shorter times, or those given after DIR, and the mean times by row."""
import ctypes as C, glob, hashlib, os, pickle, subprocess, sys, tempfile
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/../../../../tools/ct')
import inputs

runs = np.array([p[0] for f in glob.glob(sys.argv[2] + '/cells/*.finer?.pickle') for p in pickle.load(open(f, 'rb'))[0] if p])
runs -= np.median(runs, axis=1, keepdims=True)
time = np.average(runs, axis=0, weights=1 / runs.var(axis=1))

class Op(C.Structure):
    _fields_ = [(n, C.c_char_p) for n in ('set', 'name', 'inputs')] + [(n, C.c_size_t) for n in 'out flags work prepare run arg len'.split()]
class Lib(C.Structure):
    _fields_ = [('abi', C.c_size_t), ('name', C.c_char_p), ('n', C.c_size_t), ('ops', C.POINTER(Op))]
with tempfile.TemporaryDirectory() as d:
    subprocess.run(['cc', '-shared', '-fPIC', '-xc', '-o', d + '/m.so', '-'], input=b'void ct_mark(void) {}', check=True)
    C.CDLL(d + '/m.so', C.RTLD_GLOBAL)
adapter = C.CDLL(os.path.abspath(sys.argv[1]))
adapter.ct_open.restype = C.POINTER(Lib)
lib = adapter.ct_open(b'').contents
op = next(o for o in lib.ops[:lib.n] if (o.set, o.name) == (b'mldsa65', b'sign_s_encoded'))
table = inputs.randoms('mldsa65', 'sign_s_encoded', op.inputs.decode(), 256, inputs.own(HERE + '/classes.py'))
room = C.create_string_buffer(1 << 17)
work = -C.addressof(room) // 64 * -64
call, t0 = C.CFUNCTYPE(C.c_int, C.c_void_p, C.c_void_p, C.c_void_p, C.c_char_p), []
for record in np.frombuffer(table[8:], np.uint8).reshape(256, -1):
    call(op.prepare)(C.addressof(op), work, work + (1 << 15), record[1:].tobytes())
    bits = int.from_bytes(C.string_at(work + 128 + 128 * 12, 416 * 6), 'little')
    t0.append([4096 - (bits >> 13 * i & 8191) for i in range(1536)])
call(op.run)(C.addressof(op), work + (1 << 16), work, b'')
ball, c, k = hashlib.shake_256(C.string_at(work + (1 << 16), 48)).digest(272), np.zeros(256, int), 8
for i in range(256 - 49, 256):  # SampleInBall
    while ball[k] > i:
        k += 1
    c[i], c[ball[k]], k = c[ball[k]], 1 - 2 * (int.from_bytes(ball[:8], 'little') >> i - 207 & 1), k + 1
product = np.array(t0).reshape(256, 6, 256) @ np.array([[c[(i - j) % 256] * (1 if i >= j else -1) for i in range(256)] for j in range(256)]) % 128
scores = [(np.corrcoef(n, time)[0, 1], j, a) for j in range(256) for a in range(128) if (n := (product[:, :, j] == a).sum(1)).sum() > 8]
r, j, a = min(scores)
if sys.argv[3:]:
    r, j, a = next(s for s in scores if list(s[1:]) == [int(x) for x in sys.argv[3:]])
print(f'coefficient {j}, residue {a}: correlation {r:.2f}; the best other coefficient has {min(s for s in scores if s[1] != j)[0]:.2f}\nrow\tinputs\tcycles against the others')
for row in range(6):
    has = product[:, row, j] == a
    print(row, has.sum(), f'{time[has].mean() - time[(product[:, :, j] != a).all(1)].mean():.1f}' if has.any() else '', sep='\t')
