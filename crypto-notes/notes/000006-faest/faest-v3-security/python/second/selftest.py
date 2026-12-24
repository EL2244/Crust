"""Tests the second implementation, and its verifier on the 24 vectors that ../make_vectors.py makes with it.

Arguments choose parameter sets for the vectors.
"""

import json
import os
import random
import sys
from multiprocessing import Pool

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

import faest as F

VECTORS = os.path.join(F.HERE, "..", "..", "..", "lean", "Test", "kats_second.json")


def irreducible(f):
    n = f.bit_length() - 1
    return all(F.polymod(f, g) for g in range(2, 1 << (n // 2 + 1)))


def primitives():
    """Check the field arithmetic, the embedding of F_256, and AES against OpenSSL."""
    rnd = random.Random(1)
    for _ in range(300):
        a, b = rnd.getrandbits(rnd.randint(1, 768)), rnd.getrandbits(rnd.randint(1, 768))
        assert F.clmul(a, b) == F.clmul_py(a, b)
    for k in (128, 192, 256, 384, 576, 768):
        m = F.field_mul(k)
        P = (1 << k) | sum(1 << e for e in F.P_LOW[k])
        a, b = rnd.getrandbits(k), rnd.getrandbits(k)
        assert m(a, b) == F.polymod(F.clmul_py(a, b), P)
        t = 2
        for _ in range(k):
            t = m(t, t)
        assert t == 2
    for n in ("128f", "192f", "256f"):
        p = F.Params(n)
        a = p.a8pow
        a8 = p.mul(a[7], a[1])
        assert a8 ^ a[4] ^ a[3] ^ a[1] ^ 1 == 0
        k, x = rnd.randbytes(p.lam // 8), rnd.randbytes(16)
        e = Cipher(algorithms.AES(k), modes.ECB()).encryptor()
        assert F.OWF(p, k, x) == e.update((x + F.xor1(x))[: 16 * p.beta])
    for n in ("EM-192f", "EM-256f"):
        p = F.Params(n)
        z = bytes(p.lam // 8)
        print("Rijndael zero key/block", p.lam, F.OWF(p, z, z).hex())
    print("PASS primitives")


def tables(n):
    """The checks of Appendix B.6 on the tables of one parameter set."""
    p = F.Params(n)
    P = 1
    for m in p.M:
        P = F.clmul_py(P, m)
    assert P == p.Mtree
    exp = []
    for dg, cnt in ((p.k, p.tau1), (p.k - 1, p.tau0)):
        exp += [f for f in range(1 << dg, 2 << dg) if irreducible(f)][:cnt]

    def res(f):
        o = pos = 0
        for m, d in zip(p.M, p.d):
            o |= F.polymod(f, m) << pos
            pos += d
        return o

    T = lambda rows, n: [sum(F.bit(r, j) << i for i, r in enumerate(rows)) for j in range(n)]
    Fc, Gc, Wgc, Wtc = T(p.F, p.lam), T(p.G, p.nD), T(p.Wgate, p.nmult), T(p.Wtree, p.nD)
    for j, D in enumerate(p.Wcrt_cols):
        assert res(D) == 1 << j and D.bit_length() <= p.nD
        i0 = [i for i in range(p.tau) for _ in range(p.d[i])][j]
        st = sum(p.d[:i0])
        r = 1 << (j - st)
        for i in range(p.lam):  # res(x^i * D) is x^i * x^b mod M_i0 in block i0
            assert p.mul(1 << i, D) == F.matvec_cols(Wtc, r << st) ^ F.matvec_cols(
                Wgc, Fc[i] & Gc[j]
            )
            r = F.polymod(r << 1, p.M[i0])
    assert exp == p.M  # the moduli are the numerically smallest irreducible polynomials
    return f"PASS tables of {n}"


def refused(p, k, pk):
    try:
        F.Sign(p, b"", k, pk, bytes(p.lam // 8))
    except ValueError:
        return True
    return False


def one(job):
    """Verify one test vector. For the second of each set, check that changes are rejected."""
    idx, vector = job
    n = vector["set"]
    k, x, y, msg, rho, sig = (
        bytes.fromhex(vector[name]) for name in ("k", "x", "y", "msg", "rho", "sig")
    )
    p, pk = F.Params(n), (x, y)
    lb = p.lam // 8
    assert (
        len(sig) == p.sig_bytes and len(pk[0] + pk[1]) == p.pk_bytes and F.Verify(p, msg, pk, sig)
    )
    rej = []
    if idx == 1:
        rnd = random.Random(n)
        pos = 0
        T = []
        for f, ln in F.layout(p):
            T.append((f, pos + rnd.randrange(ln)))
            if f == "decomI":
                T += [
                    ("decomI.com", pos),
                    ("decomI.node0", pos + p.nleafcom * p.tau * lb),
                    ("decomI.last", pos + ln - 1),
                ]
            if f == "chall3":
                T += [("chall3.first", pos), ("chall3.last", pos + ln - 1)]
            pos += ln
        for f, o in T:
            s = bytearray(sig)
            s[o] ^= 1 << (7 if f == "chall3.last" else rnd.randrange(8))
            assert not F.Verify(p, msg, pk, bytes(s)), (n, f)
            rej.append(f)
        assert not F.Verify(p, msg + b"\0", pk, sig)
        assert not F.Verify(p, msg, (pk[0], F.xor1(pk[1])), sig)
        assert not F.Verify(p, msg, (F.xor1(pk[0]), pk[1]), sig)
        assert not F.Verify(p, msg, pk, sig[:-1]) and not F.Verify(p, msg, pk, sig + b"\0")
        # Keys of the wrong length are refused, also when a byte moves between the fields, and so is a wrong secret key.
        assert not F.Verify(p, msg[1:], (x, y + msg[:1]), sig)
        for other in ((x + y[:1], y[1:]), (x[:-1], x[-1:] + y), (x[:-1], y), (x, y[:-1]), (x, y + b"\0")):
            assert not F.Verify(p, msg, other, sig) and refused(p, k, other)
        assert all(refused(p, other, pk) for other in (k + b"\0", k[:-1], k[:-1] + bytes([k[-1] ^ 1])))
        low_bits = bytes([k[0] | 3]) + k[1:]
        assert refused(p, low_bits, (x, F.OWF(p, low_bits, x)))
        # Key generation draws again exactly if the two low bits of the key are set.
        for low in range(8):
            draws = [bytes([low]) + k[1:]] + [k] * (low & 3 == 3) + [x]
            assert F.KeyGen(p, lambda size: draws.pop(0)[:size])[0][0] == (k[0] if low & 3 == 3 else low)
        assert F.Verify(p, msg, pk, F.Sign(p, msg, k, pk, rho, "xk"))
    return f"PASS {n} vector {idx}: {len(rej)} changed signatures rejected"


if __name__ == "__main__":
    assert set(sys.argv[1:]) <= set(F.TABLE32)
    primitives()
    with Pool(4) as pool:
        for r in pool.imap(
            tables, ["128s", "128f", "192s", "192f", "256s", "256f", "EM-192s", "EM-192f"]
        ):
            print(r, flush=True)
        with open(VECTORS) as file:
            vectors = json.load(file)
        assert [v["set"] for v in vectors] == [n for n in F.TABLE32 for _ in (0, 1)]
        for r in pool.imap(one, [(i % 2, v) for i, v in enumerate(vectors) if v["set"] in (sys.argv[1:] or F.TABLE32)]):
            print(r, flush=True)
