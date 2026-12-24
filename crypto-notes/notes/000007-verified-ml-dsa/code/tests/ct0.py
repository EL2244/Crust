#!/usr/bin/env python3
"""ct0.py [write | LIB.so.. DRIVER..]: the test on c t0 at ML-DSA-44. Makes ct0.txt with ../ref and compares it with the file (write: writes it); compares its
signatures with note 000003 (LIB.so) and with drivers of stock/build.sh; prints the attempts that only this test rejects in the vectors
of the folder VECTORS (default: those of note 000003)."""
import glob, os, sys
os.environ['SET'] = '44'
from impl import *
import mldsa as F, numpy as np
G2, Z = F.GAMMA2, bytes(32)
attempts = lambda sk, M, rnd: F.attempts(sk, F.H(sk[64:128] + M, 64), rnd)
product = lambda sk, c: F.mod_pm(F.intt(F.ntt(c) * F.ntt(F.sk_decode(sk)[5])), F.Q)
extreme = lambda x: int(x.flat[np.abs(x).argmax()])
alone = lambda p: p['okZ'] and p['okR'] and p['h'].sum() <= F.OMEGA      # passes all other tests
def lines():
    """t0 enters neither the mask nor the challenge. Row r of t0 is set against the challenge of the first attempt on message r that passes
    the tests on z and r0, so that the first coefficient of c t0 in this row has the wanted value."""
    sk = F.keygen(Z)[1]; key = lambda t0: sk[:LOW] + F.pack(4096 - t0, 13); t0 = np.zeros((4, 256), int); want = (G2 - 1, G2, 1 - G2, -G2)
    for r, v in enumerate(want):
        c = attempts(key(0 * t0), fmt(E, bytes([r])), Z)[-1]['c']; at = np.flatnonzero(c)
        for n, i in enumerate(at): t0[r, -i] = (v // F.TAU + (n < v % F.TAU)) * c[i] * (1 if i == 0 else -1)
    for r, v in enumerate(want):
        p = next(p for p in attempts(key(t0), fmt(E, bytes([r])), Z) if p['okZ'] and p['okR'])
        assert alone(p) and extreme(product(key(t0), p['c'])) == v and p['accept'] == (abs(v) < G2)
        yield f'dsa-sign 44 1 sk {key(t0).hex()} - pure {r:02x} - {Z.hex()} {F.sign(key(t0), fmt(E, bytes([r])), Z).hex()}\n'
L = list(lines())
if sys.argv[1:] == ['write']: open(HERE + '/ct0.txt', 'w').writelines(L); sys.exit()
bad = open(HERE + '/ct0.txt').readlines() != L; print('44 ct0.txt:', 'differs' if bad else 'made again, extreme coefficients of c t0 at gamma2 - 1, gamma2, 1 - gamma2, -gamma2')
for x in sys.argv[1:]:
    n = 0
    for f in map(str.split, L):
        if x.endswith('.so'): D = C.CDLL(x); s = C.create_string_buffer(F.SIG_LEN); D.fastpq_mldsa44_sign(D.fastpq_cpu(), s, un(f[4]), un(f[7]), C.c_size_t(1), None, C.c_size_t(0), Z); s = s.raw
        else: s = un(Lines(x).ask('det', un(f[4]), E, un(f[7]))[0])
        n += s == un(f[10])
    bad |= n < 4; print(f'44 ct0.txt: {n} of 4 signatures equal those of', os.path.basename(x))
for path in sorted(glob.glob((os.environ.get('VECTORS') or HERE + '/../../../000003-fast-mlkem-mldsa/vectors') + '/*_dsa.txt')):
    for n, f in enumerate(map(str.split, open(path)), 1):
        if f[:3] != ['dsa-sign', '44', '1']: continue
        sk, m = un(f[4]) if f[3] == 'sk' else F.keygen(un(f[4]))[1], un(f[7])
        P = F.attempts(sk, m, un(f[9])) if f[6] == 'mu' else attempts(sk, fmt(un(f[8]), m) if f[6] == 'pure' else m, un(f[9]))
        for p in P:
            if alone(p) and not p['accept']: print(f'44 {os.path.basename(path)}, line {n}: an attempt is rejected by this test alone, norm gamma2 +', abs(extreme(product(sk, p['c']))) - G2)
sys.exit(bad)
