"""BLAKE3 (plain hash mode) and the oracle G, as the circuit file uses them."""
import hashlib
import struct

IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
M32 = 0xFFFFFFFF


def compress(cv, block, counter, length, flags):
    """One call of BLAKE3's compression; returns the new chaining value."""
    m = list(struct.unpack("<16I", block.ljust(64, b"\0")))
    v = list(cv) + list(IV[:4]) + [counter & M32, counter >> 32, length, flags]

    def g(a, b, c, d, x, y):
        for w, r, s in ((x, 16, 12), (y, 8, 7)):
            v[a] = (v[a] + v[b] + w) & M32
            t = v[d] ^ v[a]
            v[d] = (t >> r | t << 32 - r) & M32
            v[c] = (v[c] + v[d]) & M32
            t = v[b] ^ v[c]
            v[b] = (t >> s | t << 32 - s) & M32

    for _ in range(7):
        for i in range(4):
            g(i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1])
        for i in range(4):
            g(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i])
        m = [m[p] for p in PERM]
    return tuple(v[i] ^ v[i + 8] for i in range(8))


def _node(data, chunk, root):
    if len(data) <= 1024:
        cv, n = IV, max(1, (len(data) + 63) // 64)
        for i in range(n):
            block = data[64 * i:64 * i + 64]
            flags = (i == 0) | (2 | root if i == n - 1 else 0)
            cv = compress(cv, block, chunk, len(block), flags)
        return cv
    half = 1024 << ((len(data) - 1) // 1024).bit_length() - 1
    left = _node(data[:half], chunk, 0)
    right = _node(data[half:], chunk + half // 1024, 0)
    return compress(IV, struct.pack("<16I", *left, *right), 0, 64, 4 | root)


def blake3(data):
    try:
        import blake3 as fast
        return fast.blake3(data).digest()
    except ImportError:
        return struct.pack("<8I", *_node(data, 0, 8))


def oracle_g(tag, cv, data):
    """BLAKE2b-512 of tag (8 bytes), cv (32) and data (88); the first 32 bytes are the digest."""
    block = struct.pack("<Q", tag) + cv + data.ljust(88, b"\0")
    return hashlib.blake2b(block, person=b"pq-proof-tower-G").digest()


def circuit_digest(m):
    """The root of the G-tree over 96-byte leaves; pin hashes it with the length."""
    zero = bytes(32)
    n = (len(m) + 95) // 96
    m = m.ljust(96 * max(n, 1), b"\0")
    level = [oracle_g(7 | i << 32, m[96 * i:96 * i + 32], m[96 * i + 32:96 * i + 96])[:32] for i in range(max(n, 1))]
    height = 0
    while len(level) > 1:
        height += 1
        level.append(zero)
        level = [oracle_g(7 | height << 8 | i << 32, zero, level[2 * i] + level[2 * i + 1])[:32]
                 for i in range(len(level) // 2)]
    return level[0]


def pin(m):
    return oracle_g(8, circuit_digest(m), struct.pack("<QQ", len(m), 0))[:32]
