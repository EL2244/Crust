# reversible circuits for the background ciphers in the gate set (X, CNOT, Toffoli, Fredkin = 1 gate); the adder is run,
# gates are counted
import random
from math import log2 as lg


def add(a, b):  # b += a in place, 4 gates a bit, one zero ancilla
    n = len(a)
    w = [0] + a[:]
    b = b[:]
    g = 0
    for i in range(n):
        b[i] ^= w[i + 1]
        g += 2
        if b[i]:
            w[i], w[i + 1] = w[i + 1], w[i]
    for i in range(n - 1, -1, -1):
        if b[i]:
            w[i], w[i + 1] = w[i + 1], w[i]
        b[i] ^= w[i]
        g += 2
    assert w == [0] + a
    return b, g


B = lambda x, n: [x >> i & 1 for i in range(n)]
for n in (32, 64):
    for _ in range(2000):
        x, y = random.getrandbits(n), random.getrandbits(n)
        r, g = add(B(x, n), B(y, n))
        assert r == B(x + y, n) and g == 4 * n
# one pass: 28 gates a word bit and mixing step for the BLAKEs (six additions, four xors), the count of
# cipher_circuits.py for Keccak-f
# For the BLAKEs this formula is an upper bound: the circuits of cipher_circuits.py take 170,304 and 49,168 gates.
for nm, g0, one, l in (
    ('BLAKE2b', 17.65, 96 * 28 * 64, 1024),
    ('BLAKE3', 15.85, 56 * 28 * 32, 512),
    ('Keccak-f', 17.22, 208320, 1600),
):
    e = 3 * one + 6 * l
    print(
        nm,
        'one pass at most %d = %.2f g0; both ways, three passes %d = 2^%.2f = %.2f g0'
        % (one, one / 2**g0, e, lg(e), e / 2**g0),
    )
for nm, g0, one, l in (
    ('BLAKE2b', 17.65, 170304, 1024),
    ('BLAKE3', 15.85, 49168, 512),
    ('Keccak-f', 17.22, 208320, 1600),
):
    print(nm, 'built circuit: one pass %.3f g0; two passes and a copy %.3f g0' % (one / 2**g0, (2 * one + l) / 2**g0))
