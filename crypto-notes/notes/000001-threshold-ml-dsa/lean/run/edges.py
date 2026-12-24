#!/usr/bin/env python3
"""Prints edges.txt: cases at edges of FIPS 204 and SP 800-185 that the published vectors do not reach, in the format of
code/common/mldsa/vectors/README.md. Each case was added for a row of plants.tsv. The values come from hashlib, from sponge.py beside
these vectors and from the few lines of ML-DSA-44 below."""
import sys
from hashlib import sha3_256, shake_128, shake_256
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code/common/mldsa/vectors"))
from sponge import cshake256, sponge  # noqa: E402

Q, G1, G2, K, L, TAU, BETA, OMEGA = 8380417, 1 << 17, 95232, 4, 4, 39, 78, 80
H = lambda x, n: shake_256(x).digest(n)
pack = lambda values, bits: sum(v << bits * i for i, v in enumerate(values)).to_bytes(len(values) * bits // 8, "little")
case = lambda *fields: print(*[(f.hex() or "-") if isinstance(f, bytes) else f for f in fields])
print("# Printed by edges.py.")

# Under the key with t1 = 0, the response z = 0 with no hint gives w1 = 0, so the hash of mu and zeros is a signature. Key and signature end in zeros.
pk = bytes(32 + 320 * K)
blank = lambda mu: H(mu + bytes(192 * K), 32) + pack([G1] * 256 * L, 18) + bytes(OMEGA + K)
mu, sig = bytes(64), blank(bytes(64))
print("key edge-pk", pk.hex())
print("key edge-z", sig.hex())
case("verifymu 44 no-hints @edge-pk", mu, "@edge-z", 1)
case("verifymu 44 longer-key", pk + b"\0", mu, "@edge-z", 0)
case("verifymu 44 shorter-key", pk[:-1], mu, "@edge-z", 0)
case("verifymu 44 shorter-signature @edge-pk", mu, sig[:-1], 0)
for name, at in ("first", -OMEGA - K), ("last", -K - 1):
    case(f"verifymu 44 {name}-unused-hint-byte @edge-pk", mu, sig[:at] + b"\1" + sig[at + 1:], 0)
oid, digest = bytes.fromhex("0609608648016503040201"), bytes(32)
for n in 255, 256:
    formatted = bytes([1, n % 256]) + bytes(n) + oid + digest
    case(f"hashverify 44 context-{n} @edge-pk", bytes(n), oid[-1:], digest, blank(H(H(pk, 64) + formatted, 64)), int(n < 256))
    case(f"hashsign 44 context-{n} s:" + "00" * 32, bytes(n), oid[-1:], digest, "-", "*" if n < 256 else "!")
case("cshake 256 full-block", bytes(129), b"x", 32, cshake256(b"", bytes(129), b"x", 32))
for size, rate in (128, 168), (256, 136):
    case(f"turbo {size} two-blocks 1f", bytes(range(200)), sponge(rate, bytes(range(200)), 0x1F, 200, 12))


# A key with s1 = s2 = 0 and a chosen t0, for which the first attempt passes each test but has a coefficient of c t0 equal to gamma2.
def times(a, b):
    full = [0] * 512
    for i, x in enumerate(a):
        for j, y in enumerate(b if x else []):
            full[i + j] += x * y
    return [full[i] - full[i + 256] for i in range(256)]


def entry(r, s):
    """An entry of the matrix under the seed 0. The transform lists the values at the odd powers of 1753 in bit-reversed order."""
    o = shake_128(bytes(32) + bytes([s, r])).digest(900)
    values = [v for v in (int.from_bytes(o[i:i + 3], "little") & 0x7FFFFF for i in range(0, 900, 3)) if v < Q][:256]
    roots = [pow(1753, -(2 * int(f"{i:08b}"[::-1], 2) + 1), Q) for i in range(256)]
    return [sum(v * pow(x, j, Q) for v, x in zip(values, roots)) * pow(256, -1, Q) % Q for j in range(256)]


def split(r):
    low = (r % Q + G2 - 1) % (2 * G2) - G2 + 1
    return (0, low - 1) if r % Q - low == Q - 1 else ((r % Q - low) // (2 * G2), low)


def attempt(rnd, kappa):
    """The response, w, the commitment hash and the challenge, or nothing if a test on the response or on the low bits fails."""
    seed = H(bytes(32) + rnd + mu, 64)
    y = [[G1 - (int.from_bytes(H(seed + (kappa + r).to_bytes(2, "little"), 576), "little") >> 18 * i) % 2**18 for i in range(256)] for r in range(L)]
    w = [[sum(x) for x in zip(*map(times, row, y))] for row in A]
    ct = H(mu + pack([split(x)[0] for row in w for x in row], 6), 32)
    c, i, o = [0] * 256, 256 - TAU, H(ct, 200)
    for j in o[8:]:
        if i < 256 and j <= i:
            c[i] = c[j]
            c[j] = 1 - 2 * (int.from_bytes(o[:8], "little") >> i + TAU - 256 & 1)
            i += 1
    if max(abs(x) for row in y for x in row) < G1 - BETA and max(abs(split(x)[1]) for row in w for x in row) < G2 - BETA:
        return y, w, ct, c


A = [[entry(r, s) for s in range(L)] for r in range(K)]
rnd = next(r for r in (bytes([n]) * 32 for n in range(256)) if attempt(r, 0))
t0, left = [0] * 256, G2
for j, sign in enumerate(attempt(rnd, 0)[3]):
    part = min(left, 4095) * abs(sign)
    t0[255 - j], left = sign * part, left - part
for kappa in range(0, 4000, L):
    if found := attempt(rnd, kappa):
        y, w, ct, c = found
        ct0 = times(c, t0)
        hints = [j for j in range(256) if split(w[0][j] + ct0[j])[0] != split(w[0][j])[0]]
        assert kappa or (max(map(abs, ct0)) == G2 and len(hints) <= OMEGA)
        if max(map(abs, ct0)) < G2 and len(hints) <= OMEGA:
            break
sk = bytes(128) + pack([2] * 256 * (K + L), 3) + pack([4096 - x for x in t0 + [0] * 768], 13)
sig = ct + pack([G1 - x for row in y for x in row], 18) + bytes(hints) + bytes(OMEGA - len(hints)) + bytes([len(hints)] * K)
case("signmu 44 ct0-at-gamma2", sk, mu, rnd, "#" + sha3_256(sig).hexdigest())
