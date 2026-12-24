# Products in GF(2)[x]/(x^128 + x^7 + x^2 + x + 1), on integers.
# Spreading the bits of each factor eight places apart turns a carry-less product into an ordinary one:
# a column of the product sums at most 128 ones, and the parity is its low bit.
SPREAD = [sum((b >> i & 1) << 8 * i for i in range(8)).to_bytes(8, 'little') for b in range(256)]
LOW = bytes(48 + (b & 1) for b in range(256))


def spread(a):
    return int.from_bytes(b''.join([SPREAD[b] for b in a.to_bytes(16, 'little')]), 'little')


def mul(a, b):
    if a < 2 or b < 2:
        return a * b
    p = int((spread(a) * spread(b)).to_bytes(256, 'big').translate(LOW), 2)
    for _ in range(2):
        h = p >> 128
        p = (p & (1 << 128) - 1) ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return p
