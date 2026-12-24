"""SPEC.md on Python integers; prints test vectors.  Not constant time."""
import hashlib, os, sys
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "writeup", "programs")]
from curves import CURVES, b2i

P521 = next(c for c in CURVES.values() if c.bits == 521)


def H(c, role, ctx, data, m):
    label = b"FASTP-SCHNORR-P521-SHAKE256"
    return hashlib.shake_256(bytes([len(label)]) + label + bytes([role, len(ctx)]) + ctx + data).digest(m)


def expand(c, seed):
    e = H(c, 0, b"", seed, 2 * c.size + 32)
    a = b2i(e[:c.size + 32]) % c.n or 1
    return a, e[c.size + 32:], c.compress(c.mul(a, c.G))


def challenge(c, ctx, R, pk, M):
    return b2i(H(c, 2, ctx, R + pk + M, c.size + 32)) % c.n


def sign(c, seed, ctx, M):
    a, prefix, pk = expand(c, seed)
    r = b2i(H(c, 1, ctx, prefix + pk + M, c.size + 32)) % c.n or 1
    R = c.compress(c.mul(r, c.G))
    return R + c.i2b((r + challenge(c, ctx, R, pk, M) * a) % c.n)


def verify(c, pk, ctx, M, sig):
    s, A, R = b2i(sig[c.size + 1:]), c.decompress(pk), c.decompress(sig[:c.size + 1])
    if len(sig) != 2 * c.size + 1 or s >= c.n or A is None or R is None:
        return False
    return c.mul(s, c.G) == c.add(R, c.mul(challenge(c, ctx, sig[:c.size + 1], pk, M), A))


def weight_bytes(c, rnd, ctx, items):
    """t, for items (pk, M, sig)"""
    data = b"".join(pk + sig + c.i2b(challenge(c, ctx, sig[:c.size + 1], pk, M)) for pk, M, sig in items)
    return H(c, 3, b"", rnd + len(items).to_bytes(8, "big") + data, 16 * len(items))


def verify_batch(c, rnd, ctx, items):
    t, left, right = weight_bytes(c, rnd, ctx, items), 0, None
    for i, (pk, M, sig) in enumerate(items):
        s, A, R = b2i(sig[c.size + 1:]), c.decompress(pk), c.decompress(sig[:c.size + 1])
        if len(sig) != 2 * c.size + 1 or s >= c.n or A is None or R is None:
            return False
        w = (b2i(t[16 * i:16 * i + 16]) | 1) << 130 * (i % 4)
        left += w * s
        right = c.add(right, c.add(c.mul(w, R), c.mul(w * challenge(c, ctx, sig[:c.size + 1], pk, M), A)))
    return c.mul(left, c.G) == right


if __name__ == "__main__":
    print("# curve seed ctx message pk signature (hex, - for empty)")
    c = P521
    for i, (ctx, M) in enumerate([(b"", b""), (b"", b"abc"), (b"context", b"message"), (bytes(range(255)), b"\0" * 135),
                                  (b"", bytes(range(256)) * 8)] + [(b"", bytes([j % 256]) * j) for j in range(1, 280, 9)]):
        seed = bytes(range(c.size)) if i < 5 else hashlib.shake_256(bytes([i])).digest(c.size)
        pk, sig = expand(c, seed)[2], sign(c, seed, ctx, M)
        assert verify(c, pk, ctx, M, sig) and not verify(c, pk, ctx, M + b"x", sig)
        print(c.name, *(x.hex() or "-" for x in (seed, ctx, M, pk, sig)))
