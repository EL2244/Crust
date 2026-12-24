"""Encodings, hashing and arithmetic in K = GF(2^128).

Bit vectors and field elements are integers in which bit i is coefficient i, so addition
is XOR. Conversions to bytes are little-endian. Polynomials list the low coefficient first.
"""

import functools
import hashlib
import itertools
import operator

from native import multiply


class Refused(Exception):
    """An honest party will not go on."""


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def are_bytes(*values):
    """Other buffers can misreport their length, which would make an encoding ambiguous."""
    return all(type(value) is bytes for value in values)


def to_int(data):
    return int.from_bytes(data, "little")


def to_bytes(value, length):
    return value.to_bytes(length, "little")


def chunks(sequence, length):
    return [sequence[i:i + length] for i in range(0, len(sequence), length)]


def encode(values, length=16):
    return b"".join(to_bytes(value, length) for value in values)


def decode(data, length=16):
    return [to_int(chunk) for chunk in chunks(data, length)]


def cut(data, *lengths):
    """Splits a byte string that must have exactly these parts."""
    require(are_bytes(data) and len(data) == sum(lengths), "length")
    return [data[end - n:end] for n, end in zip(lengths, itertools.accumulate(lengths))]


def xor(left, right):
    return bytes(a ^ b for a, b in zip(left, right, strict=True))


def with_lengths(fields, width):
    require(are_bytes(*fields), "type")
    return b"".join(to_bytes(len(field), width) + field for field in fields)


def tagged_hash(length, *fields):
    """SHAKE128 on length-prefixed fields, with a domain byte that FAEST does not use."""
    return hashlib.shake_128(with_lengths(fields, 4) + b"\xf0").digest(length)


def total(terms):
    return functools.reduce(operator.xor, terms, 0)


def add_vectors(*vectors):
    return [total(entries) for entries in zip(*vectors, strict=True)]


def dot(left, right):
    return total(multiply(a, b) for a, b in zip(left, right, strict=True))


def evaluate(polynomial, point):
    value = 0
    for coefficient in reversed(polynomial):
        value = multiply(value, point) ^ coefficient
    return value


def powers(base, count):
    return list(itertools.accumulate([base] * (count - 1), multiply, initial=1))


def power(base, exponent):
    result = 1
    for bit in bin(exponent)[2:]:
        result = multiply(result, result)
        if bit == "1":
            result = multiply(result, base)
    return result


def divide(a, b):
    return multiply(a, power(b, 2**128 - 2))


# Linear algebra over GF(2)

def combine(columns, bits):
    """The sum of the columns that bits selects."""
    return total(column for i, column in enumerate(columns) if bits >> i & 1)


def apply_rows(rows, bits):
    return sum(((row & bits).bit_count() & 1) << i for i, row in enumerate(rows))


def solver(columns):
    """A function that finds one x with combine(columns, x) == target, or None; and a
    basis of the kernel."""
    pivots, kernel = {}, []

    def reduce(vector, x):
        while vector.bit_length() in pivots:
            pivot, preimage = pivots[vector.bit_length()]
            vector, x = vector ^ pivot, x ^ preimage
        return vector, x

    for i, column in enumerate(columns):
        rest, x = reduce(column, 1 << i)
        if rest:
            pivots[rest.bit_length()] = rest, x
        else:
            kernel.append(x)

    def solve(target):
        rest, x = reduce(target, 0)
        return None if rest else x

    return solve, kernel
