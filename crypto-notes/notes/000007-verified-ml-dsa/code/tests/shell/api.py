#!/usr/bin/env python3
"""api.py LIB.so: the C interface of one set against Python's cryptography; refusals, unchanged inputs, outputs on failure."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from impl import *
from cryptography.hazmat.primitives.asymmetric import mldsa
D = C.CDLL(os.path.abspath(sys.argv[1])); B = C.create_string_buffer; z = C.c_size_t; R = Rng('shell'); n = 0
class L: keygen, keygen_from_seed, sign, sign_mu, verify = (getattr(D, f'mldsa{SET}_{x}') for x in 'keygen keygen_from_seed sign sign_mu verify'.split())
def t(x): global n; n += 1; assert x, n
for i in range(40):
    pk, sk, sd, s, s2 = B(F.PK_LEN), B(F.SK_LEN), B(32), B(F.SIG_LEN), B(F.SIG_LEN); t(L.keygen(pk, sk, sd) == 0)
    K = getattr(mldsa, f'MLDSA{SET}PrivateKey').from_seed_bytes(sd.raw); P = K.public_key(); t(P.public_bytes_raw() == pk.raw); k0 = (pk.raw, sk.raw)
    p2, k2 = B(F.PK_LEN), B(F.SK_LEN); t(L.keygen_from_seed(p2, k2, sd) == 0 and (p2.raw, k2.raw) == k0); t(L.keygen(p2, k2, None) == 0 and p2.raw != pk.raw)
    m, c = R(i * 7), R((0, 1, 255)[i % 3]); S = lambda o, f, c=c: L.sign(o, m, z(len(m)), c, z(len(c)), sk, f); V = lambda x, c=c, m=m: L.verify(x, z(len(x)), m, z(len(m)), c, z(len(c)), pk)
    for f in range(4):
        t(S(s, f) == 0 and S(s2, f ^ 2) == 0 and (s.raw == s2.raw) == bool(f & 1)); P.verify(s.raw, m, c); t(V(s.raw) == 0 and V(s.raw) == 0)
        t(V(s.raw, c + b'x') == -1 and V(s.raw, c, m + b'x') == -1 and V(s.raw[:-1]) == -1 and V(s.raw + b'\0') == -1)
    t(V(K.sign(m, c)) == 0); u = mu(pk.raw, fmt(c, m)); t(L.sign_mu(s2, u, sk, 1) == 0 and S(s, 1) == 0 and s.raw == s2.raw)
    t(S(s, 0, bytes(256)) == -1 and s.raw == bytes(F.SIG_LEN)); t(S(s2, 4) == -1 and s2.raw == bytes(F.SIG_LEN)); t(V(K.sign(m, c), bytes(256)) == -1); t((pk.raw, sk.raw) == k0)
    t(L.sign(s, m, z(2**31), c, z(len(c)), sk, 0) == -1); t(L.sign(s, None, z(0), None, z(0), sk, 0) == 0); P.verify(s.raw, b'')
print(SET, os.path.basename(sys.argv[1]), 'api:', n, 'checks pass')
