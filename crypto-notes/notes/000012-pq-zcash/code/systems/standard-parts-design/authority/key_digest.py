"""A second implementation of the key digest of E.1, from FIPS 204 and the page alone.
It reads lines "vk kd" in hexadecimal and recomputes kd."""
import hashlib
import sys

from blake3 import blake3

Q = 8380417
ALG, TEXT = 2, b"pq shielded test ML-DSA-87 key 1"
MASK = [0x700000, 0x000FFF, 0x7FFF00, 0x700000, 0x000FFF, 0x7FFF00, 0x700000, 0x700FFF]


def expand_a(rho, i, j):
    s = hashlib.shake_128(rho + bytes([j, i])).digest(3 * 400)
    v = (int.from_bytes(s[k:k + 3], "little") & 0x7FFFFF for k in range(0, len(s), 3))
    return [x for x in v if x < Q][:256]


def ntt(w):
    """The values at the odd powers of 1753, in the order of FIPS 204."""
    points = [pow(1753, 2 * int(f"{i:08b}"[::-1], 2) + 1, Q) for i in range(256)]
    out = []
    for x in points:
        s = 0
        for c in reversed(w):
            s = (s * x + c) % Q
        out.append(s)
    return out


def digest(vk):
    rho, t = vk[:32], int.from_bytes(vk[32:], "little")
    data = ALG.to_bytes(8, "little") + TEXT + hashlib.shake_256(vk).digest(64)
    for i in range(8):
        t1 = [t >> (10 * (256 * i + p)) & 1023 for p in range(256)]
        for j in range(8):
            y = expand_a(rho, i, j) if j < 7 else ntt([-(x << 13) for x in t1])
            x = [(y[4 * (p % 64) + p // 64] + MASK[j]) % Q ^ MASK[j] for p in range(256)]
            for u in range(4):
                for b in range(23):
                    data += sum((x[64 * u + l] >> b & 1) << l for l in range(64)).to_bytes(8, "little")
    assert len(data) == 47208
    key = blake3(b"", derive_key_context="pq shielded testmlk").digest()
    return blake3(data, key=key).digest()


for line in sys.stdin:
    vk, kd = map(bytes.fromhex, line.split())
    d = digest(vk)
    print(d.hex(), "equal" if d == kd else "DIFFERENT")
    if d != kd:
        sys.exit(1)
