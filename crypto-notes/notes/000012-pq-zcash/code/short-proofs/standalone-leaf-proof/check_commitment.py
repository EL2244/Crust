# Recomputes rounds 0 and 1 of the proofs that the tests leave in build/, from the page's definitions:
# keys, leaves, trees, the transcript and the first grinding search.
import struct
from sets import SETS

IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
LEAF, COS, NODE, ABS, CH = 0x100, 0x200, 0x300, 0x400, 0x500
M = 2**32 - 1


def compress(cv, block, low, high, family):
    """The first 256 bits of BLAKE3's compression function, with the counter's two words."""
    v, m = [*struct.unpack('<8I', cv), *IV, low, high, 64, family], struct.unpack('<16I', block.ljust(64, b'\0'))
    for _ in range(7):
        for i, (a, b, c, d) in enumerate(((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                                          (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14))):
            for x, r, s in ((m[2 * i], 16, 12), (m[2 * i + 1], 8, 7)):
                v[a] = v[a] + v[b] + x & M
                v[d] = ((v[d] ^ v[a]) >> r | (v[d] ^ v[a]) << 32 - r) & M
                v[c] = v[c] + v[d] & M
                v[b] = ((v[b] ^ v[c]) >> s | (v[b] ^ v[c]) << 32 - s) & M
        m = [m[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
    return struct.pack('<8I', *(v[i] ^ v[i + 8] for i in range(8)))


def num(b):
    return int.from_bytes(b, 'little')


def mul(a, b):
    """The product in GF(2)[X]/(X^256 + X^10 + X^5 + X^2 + 1)."""
    p = 0
    for i in range(256):
        p ^= a if b >> i & 1 else 0
        a = a << 1 ^ (1 << 256 | 0x425 if a >> 255 else 0)
    return p


def leaf(x, column, L, salt, t, k, key):
    planes = bytes(v & 255 for v in column) + bytes(v >> 8 & 255 for v in column)
    for b in range(16, L):
        planes += sum((v >> b & 1) << i for i, v in enumerate(column)).to_bytes((len(column) + 7) // 8, 'little')
    blocks = [planes[i:i + 64] for i in range(0, len(planes), 64)]
    for u, block in enumerate(blocks):
        key = compress(key, block, x, u | (u == len(blocks) - 1) << 16, LEAF)
    mask = num(k) ^ mul(num(t[:32]), num(salt[:32])) ^ mul(num(t[32:]), num(salt[32:]))
    return compress((num(key) ^ mask).to_bytes(32, 'little'), salt, x, 0, COS)


failed = False
for name, _, _, _, _, L, _, _, _, r, n0, h, q, *_ in SETS:
    state, st, pf, after_k, after_round = (bytes.fromhex(x) for x in open('build/%s.hex' % name))
    c = 0
    for i in range(0, len(st), 64):
        state, c = compress(state, st[i:i + 64], c, 0, ABS), c + 1
    state, key1, key2 = (compress(state, b'', c, i, CH) for i in range(3))
    bits, width = num(pf[96 + 64 * q:]), ((n0 << h) - 1).bit_length()
    xs = [bits >> width * i & (1 << width) - 1 for i in range(q)]
    bits >>= width * q
    level = {x: leaf(x, [bits >> L * (r * i + j) & (1 << L) - 1 for j in range(r)], L, pf[96 + 64 * i:160 + 64 * i],
                     pf[:64], pf[64:96], key1) for i, x in enumerate(xs)}
    known, missing = set(xs), 0
    for _ in range(h):
        missing, known = missing + sum(x ^ 1 not in known for x in known), {x // 2 for x in known}
    given = iter(pf[i:i + 32] for i in range(len(pf) - 32 * (missing + n0 - len(known)), len(pf), 32))
    for height in range(1, h + 1):
        for x in sorted(level):
            level.setdefault(x ^ 1, None)
            level[x ^ 1] = level[x ^ 1] or next(given)
        level = {x // 2: compress(key2, level[x] + level[x + 1], x // 2, height, NODE) for x in level if x % 2 == 0}
    for block in [level.get(j) or next(given) for j in range(n0)] + [pf[:64], pf[64:96]]:
        c += 1
        state = compress(state, block, c, 0, ABS)
    tries = (compress(state, struct.pack('<I', nonce), c + 1, 0, CH) for nonce in range(1 << 21))
    ok = state == after_k and next(d for d in tries if num(d[:8]) < 1 << 52) == after_round
    print('ok  ' if ok else 'FAIL', name + ': rounds 0 and 1 agree with the definitions')
    failed |= not ok
raise SystemExit(failed)
