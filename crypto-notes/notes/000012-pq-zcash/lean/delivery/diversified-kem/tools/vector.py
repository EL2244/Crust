# writes VectorData.lean: the oracle and sampler outputs behind the first test vector of code/delivery/diversified-kem/reference.py
# usage, from this folder's parent: python3 tools/vector.py > VectorData.lean
import os, struct, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../code/delivery/diversified-kem'))
import reference as kem

z = kem.O(b'K', bytes([0]), 144)
dk, d, mu, ad = z[:32], z[32:48], z[48:78] + bytes([z[78] & 127, 0]), z[80:112]
a = kem.addr(dk, d)
c, P = kem.enc(a, mu, ad)
A, t = kem.X(a[:48])
G = kem.O8(b'Gc', P, 25344)
e1 = kem.wide(1280, G[4480:])
pol = lambda p: hex(sum((x % 2 ** 32) << 32 * i for i, x in enumerate(p)))
vec = lambda v: '![' + ',\n  '.join(map(pol, v)) + ']'
print('/- Written by tools/vector.py. A number holds a polynomial: coefficient i, modulo 2^32, is in bits 32 i to 32 i + 31. -/')
print('import Mathlib.Data.Fin.VecNotation\nnamespace DiversifiedKem.Vector')
print('def A : Fin 4 → Fin 4 → ℕ := ![' + ',\n  '.join(map(vec, A)) + ']')
for name, v in (('t', t), ('s', kem.key(dk)), ('e', kem.wide(1024, kem.O8(b'E', dk + a[:48], 16768))),
                ('r', kem.chi(16, 1024, G[:4480])), ('e1', e1[:1024]), ('Tu', kem.Tu)):
    print('def %s : Fin 4 → ℕ := %s' % (name, vec(kem.ent(v))))
print('def e2 : ℕ := ' + pol(e1[1024:]))
print('def Tv : ℕ := ' + pol(kem.Tv))
print('/- byte strings of the vector, as little-endian numbers: the seed, the packed b, u and v -/')
for name, b in (('mu', mu), ('b', a[48:]), ('u', c[:1408]), ('v', c[1408:1568])):
    print('def %s : ℕ := %s' % (name, hex(int.from_bytes(b, 'little'))))
print('/- the index d, the mask M(mu, ad) and the whole ciphertext -/')
for name, b in (('d', d), ('mask', kem.O(b'M', mu + ad, 16)), ('ct', c)):
    print('def %s : ℕ := %s' % (name, hex(int.from_bytes(b, 'little'))))
print('/- the lines "decode m": the modulus of the input and the decoded bits -/')
print('def decodes : List (ℕ × ℕ) := [' + ',\n  '.join('(%d, %s)' % (m, hex(int.from_bytes(kem.decode([(i ** 3 // 11 + i // 3) * (9973 if m > 2000 else 1) % m - m // 2 for i in range(256)]), 'little')))
    for m in (2, 3, 5, 17, 1001, 2 ** 21)) + ']')
print('/- the narrow tables (32 and 192 bits an entry), and the line "chi.esc 16 1024 40": words, spares and output -/')
C1, C2 = kem.TB[16]
w = kem.O8(b'E', bytes([1]), 4480)
x, y = kem.u32(w[:4096]), struct.unpack('<48Q', w[4096:])
for j in range(40):
    x[(j * j * 37 + j * 11) % 1024] |= 2 ** 32 - 2
wide = lambda p: hex(sum(v << 192 * i for i, v in enumerate(p)))
print('def C1 : ℕ := %s\ndef C2 : ℕ := %s\ndef words : ℕ := %s' % (pol(C1), wide(C2), pol(x)))
print('def spares : ℕ := ' + wide([(y[j] >> 1) << 126 | (y[16 + j] >> 1) << 63 | y[32 + j] >> 1 for j in range(16)]))
print('def draws : ℕ := ' + pol(kem.chi(16, 1024, struct.pack('<1024I', *x) + w[4096:])))
print('end DiversifiedKem.Vector')
