# Statistical term of the hiding bound, (sqrt(2 Q1) + sqrt(2 Q2)) 2^-160, for 2^n two-step releases,
# and a toy showing that a shift chosen by the prover does not bind.
from math import log2
import hashlib

l, r = 65280, 8
for n in (34.2, 40):
    a = (1 + n + log2(l + r) - 320) / 2
    b = (1 + n + log2(r) - 320) / 2
    print('log2 releases', n, 'wrap', round(a, 2), 'inner posts', round(b, 2), 'sum', round(log2(2**a + 2**b), 2))
H = lambda b: hashlib.sha256(b).digest()
x = lambda a, b: bytes(i ^ j for i, j in zip(a, b))
s = H(b'salt') + H(b'pad')[:16]
k = H(b'shift')
Ts = H(b'T' + s)
d = H(x(x(H(b'tau'), k), Ts) + s)
k2 = x(k, x(H(b'tau'), H(b'other')))
print('free shift: post reopened to another value', H(x(x(H(b'other'), k2), Ts) + s) == d)
