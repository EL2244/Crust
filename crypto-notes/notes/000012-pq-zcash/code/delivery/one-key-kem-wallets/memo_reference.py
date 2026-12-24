# the one-key memo in plain Python, on the KEM's reference.py and the blake3 package: prints one address and one entry,
# which memo_test.c must reproduce
import os, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'diversified-kem'))
import reference as kem
from blake3 import blake3

num = lambda x: x.to_bytes(32, 'little')
word = lambda b: bytes([b]) * 32
xor = kem.xor
network, chainid = 1, word(7)
H = lambda t, *x: blake3(
    b'pq-hash\0' + bytes(8) + t.to_bytes(8, 'little') + network.to_bytes(8, 'little') + chainid + b''.join(x)
).digest()
par = num(3 + (49 << 64) + (2 << 128) + (49 << 192))
key = lambda s, role, *i: H(240, s, par, num(role), *i)
pad = lambda role, *k: H(247, *k, num(role))

# payee: account key, view root, index
avk, vr, j = word(1), word(2), int.from_bytes(word(3), 'little') % 2**120 + (3 << 120)
ik = key(vr, 0, num(0))
sd, g = key(ik, 3, num(0)), key(ik, 4, num(j))
name = num(j)[:16] + g
A, t = kem.X(name)
s = kem.ent(kem.key(sd))
b = kem.pack(
    12,
    kem.Rd(
        12, kem.add(kem.lst([kem.dotp(A[i], s) for i in range(4)]), kem.wide(1024, kem.O8(b'E', sd + name, 16768))), t
    ),
)
pk = H(3, H(1, avk, H(31, vr, num(1), num(j))), H(2, H(31, vr, num(2), num(j))))
tau = key(ik, 11, num(j), pk)
hr = H(242, H(241, g, b), pk, tau)
fp = H(243, par, num(j), pk, hr)

# payer: outgoing key, last descriptor, note
ovk, ad = key(word(4), 1, num(0)), key(word(5), 9, num(0))
r, v, text, psi, p = word(6), 12345, [word(8), word(9)], word(10), 2
rcm = H(36, H(244, r, fp, num(v), H(248, *text), hr), psi)
cm = H(5, H(4, rcm, pk), psi, num(v))
mu = num(int.from_bytes(H(245, ovk, ad, fp, cm, num(p)), 'little') % 2**247)
c, _ = kem.enc(name + b, mu, ad)
ct, x = c[:1568], c[1568:]
h = H(246, ct)
k = pad(5, kem.O(b'K', mu + ad + num(j)[:16] + bytes(32), 32), H(241, g), h)
entry = [
    x + xor(num(p << 128), pad(0, k))[16:],
    xor(r, pad(6, k, cm)),
    xor(k, pad(1, ovk, h)),
    xor(pk, pad(7, k, cm)),
    xor(hr, pad(2, ovk, h, cm)),
    xor(num(v + (j << 64) + (p << 192)), pad(3, r, h)),
    xor(text[0], pad(11, r, h)),
    xor(text[1], pad(19, r, h)),
    ct,
]
print('address', (num(j) + pk + tau + g + b).hex())
print('commitment', cm.hex())
print('entry', b''.join(entry).hex())
