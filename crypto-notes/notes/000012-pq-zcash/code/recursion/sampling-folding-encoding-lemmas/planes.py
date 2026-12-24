# Lemma B7: BLAKE3's compression function cut into four planes. Needs the package blake3.
# A bit is a set of variables, read as their XOR and stored as an integer. Variable 32w+i is bit i of input word w
# (words 0-7 chaining value, 8-15 constants, 16-31 message), and variable 1024+n is wire n.
import random, blake3

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
gates = []  # wire n: (its plane, A, B, C), with value A*B + C


def wire(pos, a, b, c):
    gates.append((pos % 4, a, b, c))
    return 1 << 1023 + len(gates)


def add(p, q):
    k = 0
    out = []
    for i in range(32):
        out.append(p[i] ^ q[i] ^ k)
        if i < 31:
            k = wire(i + 1, p[i] ^ k, q[i] ^ k, k)
    return out


rot = lambda p, q, r: [p[(i + r) % 32] ^ q[(i + r) % 32] for i in range(32)]


def mix(s, a, b, c, d, x, y):
    s[a] = add(add(s[a], s[b]), x)
    s[d] = rot(s[d], s[a], 16)
    s[c] = add(s[c], s[d])
    s[b] = rot(s[b], s[c], 12)
    s[a] = add(add(s[a], s[b]), y)
    s[d] = rot(s[d], s[a], 8)
    s[c] = add(s[c], s[d])
    s[b] = [wire(i, 0, 0, v) for i, v in enumerate(rot(s[b], s[c], 7))]


word = lambda w: [1 << 32 * w + i for i in range(32)]
s = [word(w) for w in range(16)]
m = [word(16 + w) for w in range(16)]
for r in range(7):
    for g, t in enumerate(
        [
            (0, 4, 8, 12),
            (1, 5, 9, 13),
            (2, 6, 10, 14),
            (3, 7, 11, 15),
            (0, 5, 10, 15),
            (1, 6, 11, 12),
            (2, 7, 8, 13),
            (3, 4, 9, 14),
        ]
    ):
        mix(s, *t, m[2 * g], m[2 * g + 1])
    m = [m[i] for i in PERM]
by = [[n for n, g in enumerate(gates) if g[0] == l] for l in range(4)]
mask = [sum(1 << v for v in range(l, 1024, 4)) + sum(1 << 1024 + n for n in by[l]) for l in range(4)]
assert all(x & ~mask[(l - 1) % 4] == 0 for l, *f in gates for x in f)
assert all(x & ~mask[i % 4] == 0 for w in s for i, x in enumerate(w))
print('(a), (b): each wire reads only the plane before its own; wires by plane', [len(x) for x in by])

ev = lambda x, val: (x & val).bit_count() & 1
gate = lambda n, val: ev(gates[n][1], val) & ev(gates[n][2], val) ^ ev(gates[n][3], val)
state = lambda val: [[ev(x, val) for x in w] for w in s]


def holds(val, final):
    # val holds the inputs and the wires of plane 0. Derive planes 1, 2, 3, then test the closing and output
    # constraints.
    for l in (1, 2, 3):
        val += sum(gate(n, val) << 1024 + n for n in by[l])
    return all(gate(n, val) == val >> 1024 + n & 1 for n in by[0]) and state(val) == final


rng = random.Random(1)
good = refused = 0
for _ in range(20):
    msg = rng.randbytes(64)
    words = IV + IV[:4] + [0, 0, 64, 11] + [int.from_bytes(msg[4 * i : 4 * i + 4], 'little') for i in range(16)]
    val = sum(x << 32 * w for w, x in enumerate(words))
    for n in range(len(gates)):
        val |= gate(n, val) << 1024 + n
    final = state(val)
    out = b''.join(sum((final[w][i] ^ final[w + 8][i]) << i for i in range(32)).to_bytes(4, 'little') for w in range(8))
    assert out == blake3.blake3(msg).digest()
    val &= mask[0] | (1 << 1024) - 1
    good += holds(val, final)
    for _ in range(5):
        refused += not holds(val ^ 1 << 1024 + rng.choice(by[0]), final)
        w, i = rng.randrange(16), rng.randrange(32)
        final[w][i] ^= 1
        refused += not holds(val, final)
        final[w][i] ^= 1
assert good == 20 and refused == 200
print(
    '(c):',
    good,
    'of 20 true runs pass and give the BLAKE3 digest;',
    refused,
    'of 200 runs with one flipped bit are refused',
)
