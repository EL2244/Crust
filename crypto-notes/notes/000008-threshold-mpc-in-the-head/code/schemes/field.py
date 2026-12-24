"""The field K = GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1).

A single element is a Python integer. A vector over K is a numpy array of
shape (n, 16) and type uint8: row i holds element i in little-endian byte
order, so a string of 16 n bytes is read as a vector without any conversion.
Addition is the operator ^ in both forms.
"""
import numpy as np

MODULUS = (1 << 128) | 0x87


def mul(a, b):
    """Product of two elements."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> 128:
            a ^= MODULUS
    return result


def inverse(a):
    """Inverse of a nonzero element, as a^(2^128 - 2)."""
    result = 1
    for _ in range(127):
        a = mul(a, a)
        result = mul(result, a)
    return result


def vector(data):
    """The vector whose bytes are data (a multiple of 16 bytes)."""
    return np.frombuffer(bytes(data), np.uint8).reshape(-1, 16).copy()


def from_ints(elements):
    return vector(b"".join(e.to_bytes(16, "little") for e in elements))


def to_ints(v):
    return [int.from_bytes(row.tobytes(), "little") for row in v]


def total(v):
    """Sum of the entries of a vector, as a row of 16 bytes."""
    return np.bitwise_xor.reduce(v, axis=0)


def scale(c, v):
    """The vector c v for an element c, by one table for each byte position."""
    result = np.zeros_like(v)
    power = c  # c X^i for the bit i that is handled next
    for position in range(16):
        table = [0]
        for _ in range(8):
            table += [entry ^ power for entry in table]
            power = mul(power, 2)
        result ^= from_ints(table)[v[:, position]]
    return result


def times_x(v):
    """The vector X v."""
    words = np.ascontiguousarray(v).view("<u8")
    low, high = words[:, 0], words[:, 1]
    one, top = np.uint64(1), np.uint64(63)
    result = np.empty_like(words)
    result[:, 0] = (low << one) ^ ((high >> top) * np.uint64(0x87))
    result[:, 1] = (high << one) | (low >> top)
    return result.view(np.uint8)


def scale_each(points, v):
    """Entry i of v times points[i], for an array of small integers read as elements."""
    result = np.zeros_like(v)
    for bit in range(int(points.max(initial=0)).bit_length()):
        chosen = (points >> bit) & 1 == 1
        result[chosen] ^= v[chosen]
        v = times_x(v)
    return result


def inner(u, v):
    """Inner product of two lists of elements."""
    result = 0
    for a, b in zip(u, v, strict=True):
        result ^= mul(a, b)
    return result
