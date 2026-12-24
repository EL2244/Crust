"""The six files of a branch with real proofs, as the Lean validators read them (Br0.of), for any name and rules."""
import chain, hashlib, os
from primitives import *
import ledger, seal_files
def call(kind, height, index, a, b=Z32, c=Z32): return hashlib.blake2b(z(b' ' + le(index, 4) + bytes([kind, height, 0]) + a + b + c, 128)).digest()[:32]
def tree(kind, words):
    a = [call(kind, 0, i // 3, *words[i:i + 3]) for i in range(0, len(words), 3)]; h = 1
    while len(a) > 1: a = [call(kind, h, i // 2, Z32, *a[i:i + 2]) for i in range(0, len(a), 2)]; h += 1
    return a[0]
chunks = lambda s, n=None: [z(s[i:i + 32], 32) for i in range(0, 32 * n if n else len(s), 32)]
def digest(b, hashed):      # f0 of the branch's files, with the given digests of the programs that V hashes and does not read
    src = seal_files.files(b)[0]; rd = lambda n: open(src + '/' + n, 'rb').read(); n = len(b['K']); tabs = rd('tabs')
    return tree(8, [P0, J(le(x, 4) for x in (0, 133, 5, 2, 1, 0, len(tabs), 22160 + 576 * n)), tree(23, chunks(tabs))] + chunks(GO(3, 'hm', P0, 144), 6) + chunks(hashed[:-32]) +
                [tree(7, chunks(rd('%s%d' % (p, s)))) for s in range(n) for p in ('full', 'pair')] + [hashed[-32:]] + chunks(rd('entries')))
def write(b, out):
    src = seal_files.files(b)[0]; rd = lambda n: open(src + '/' + n, 'rb').read(); K = b['K']; bd = bytes.fromhex(b['bd']); tabs, hashed = rd('tabs'), b.get('hashed') or rd('hashed'); hm = GO(3, 'hm', P0, 144)
    for n in ['tabs'] + ['%s%d' % (p, s) for s in range(len(K)) for p in ('full', 'pair')]: os.symlink(src + '/' + n, out + '/' + n)
    ty, o = b'', 64
    for k in K: n = num(tabs[o:o + 8]); ty += Gr('id', P0 + bd + J(le(x, 4) for x in (2, k, E, LAG, LA)) + Gr('pm', tabs[o + 8:o + 8 + n])); o += 8 + n
    ty = z(ty); aty = Gr('ty a', J(le(x, 4) for x in (71, 64, 4, 37, 5, 26, 4, 60, 0, 0, 0)) + P0 + hm + bd)
    fd = call(24, 0, 0, bytes.fromhex(b['f0']), call(40, 1, 0, Z32, call(40, 0, 0, bd, ty[:32], ty[32:]), call(40, 0, 1, aty)))
    open(out + '/m', 'wb').write(PID + bytes([len(K)]) + hm + bd + ty + aty + fd + hashed[-32:] + z(J(le(k, 2) for k in K), 4) + J(le(b['rules'][r]) for r in ledger.RN) + hashed[:-32] + rd('entries'))
