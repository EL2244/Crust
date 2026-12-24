#!/usr/bin/env python3
"""vectors.py WORK [FILE..]: published vectors (those of note 000003, and ct0.txt) through the binary, the generated C and the shell on each.
Counted apart: verification on mu, which is not offered; secret keys with s out of range, which are not refused; and inputs of a length that the
interface cannot take (a seed, in the shell a key, in the entries a context too long for M')."""
import collections, glob
from impl import *
W = sys.argv[1]; files = sys.argv[2:] or sorted(glob.glob(HERE + '/../../../000003-fast-mlkem-mldsa/vectors/*_dsa.txt')) + [HERE + '/ct0.txt']
assert sys.argv[2:] or files[1:], 'note 000003 must lie beside this note'
class Entries:
    def __init__(s, so): s.I = Lib(so)
    def takes(s, key, n, c): return len(c) < 256
    def keygen(s, xi): return keygen(s.I, xi)
    def sign(s, sk, form, m, c, rnd, quick):
        return sign(s.I, sk, fmt(c, m) if form == 'pure' else m, rnd, ('sign', 'quick')[quick] + '_mu' * (form == 'mu'))
    def verify(s, pk, form, m, c, x): return None if form == 'mu' else verify(s.I, pk, fmt(c, m) if form == 'pure' else m, x)
class Shell:
    def __init__(s, so): s.D = C.CDLL(os.path.abspath(so)); s.f = lambda x: getattr(s.D, f'mldsa{SET}_{x}')
    def takes(s, key, n, c): return len(key) == n
    def keygen(s, xi): pk, sk = C.create_string_buffer(F.PK_LEN), C.create_string_buffer(F.SK_LEN); assert not s.f('keygen_from_seed')(pk, sk, xi); return pk.raw, sk.raw
    def sign(s, sk, form, m, c, rnd, quick):
        o, z = C.create_string_buffer(F.SIG_LEN), C.c_size_t; flags = 2 * quick + (rnd == bytes(32))
        if flags % 2 == 0 and len(c) < 256: s.D.coins_set(rnd)
        if form == 'pure': e = s.f('sign')(o, m, z(len(m)), c, z(len(c)), sk, flags)
        else: e = s.f('sign_mu')(o, m if form == 'mu' else shake('shake256', sk[64:128] + m, 64), sk, flags)
        return E if e else o.raw
    def verify(s, pk, form, m, c, x):
        z = C.c_size_t; return None if form != 'pure' else not s.f('verify')(x, z(len(x)), m, z(len(m)), c, z(len(c)), pk)
def in_range(sk): x = int.from_bytes(sk[128:LOW], 'little'); b = F.ETA // 2 + 2; return all(x >> i & (1 << b) - 1 <= 2 * F.ETA for i in range(0, 8 * (LOW - 128), b))
def case(I, f):      # True, False, or the reason why the case does not apply
    kind, f = f[0][4:], f[2:]
    if kind == 'keygen': return tuple(I.keygen(un(f[0]))) == (un(f[1]), un(f[2]))
    ok = f[0] == '1'
    if kind == 'verify' and not I.takes(un(f[1]), F.PK_LEN, un(f[4])): return not ok and 'other length'
    if kind == 'verify': v = I.verify(un(f[1]), f[2], *map(un, f[3:])); return 'other form' if v is None else v == ok
    key, pk, form, (m, c, rnd, x) = un(f[2]), un(f[3]), f[4], map(un, f[5:])
    if f[1] == 'seed':
        if len(key) != 32: return not ok and 'other length'
        p, key = I.keygen(key)
        if p != pk: return False
    if not I.takes(key, F.SK_LEN, c): return not ok and 'other length'
    if not ok and len(key) == F.SK_LEN and not in_range(key): return 's out of range'
    return all(I.sign(key, form, m, c, rnd, q) == (x if ok else E) for q in (0, 1)) and (not ok or not pk or I.verify(pk, form, m, c, x) in (True, None))
bad = 0
only = os.environ.get('ONLY')      # one build of lib.c in place of the four
for name, I in [('only', Entries(only))] if only else [(k, Entries(f'{W}/{SET}/{k}.so')) for k in ('bin', 'c')] + [('shell-' + k, Shell(f'{W}/shell-{k}.so')) for k in ('bin', 'c')]:
    n = collections.Counter(r if isinstance(r := case(I, f), str) else ('wrong', f[0][4:])[r] for p in files for f in map(str.split, open(p)) if f[1] == str(SET))
    w = n.pop('wrong', 0); bad += w; print('vectors', SET, name + ':', ', '.join(f'{v} {k}' for k, v in sorted(n.items())) + f'; {w} wrong')
sys.exit(bad > 0)
