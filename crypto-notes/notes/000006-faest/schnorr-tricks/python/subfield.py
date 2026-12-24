"""K = GF(2^128) as a vector of eight symbols of its subfield F = GF(2^16).

A symbol is a 16-bit integer, and eight symbols are the 128 bits of one integer.
Evaluating a polynomial over K at a point of F acts on each of the eight separately.
"""

from common import chunks, multiply, power, powers, solver, to_bytes, total


def linear_map(columns):
    """The GF(2)-linear map with these columns, by one table lookup for each input byte."""
    tables = []
    for eight in chunks(columns, 8):
        tables.append([0])
        for column in eight:
            tables[-1] += [entry ^ column for entry in tables[-1]]
    return lambda bits: total(map(list.__getitem__, tables, to_bytes(bits, len(tables))))


def _inverse(columns):
    solve, _ = solver(columns)
    return [solve(1 << i) for i in range(len(columns))]


_SYMBOL_BASIS = powers(power(2, (2**128 - 1) // (2**16 - 1)), 16)
BASIS = [multiply(element, 1 << a) for a in range(8) for element in _SYMBOL_BASIS]

embed = linear_map(_SYMBOL_BASIS)  # from one symbol to K
pack = linear_map(BASIS)  # from eight symbols to K
unpack = linear_map(_inverse(BASIS))


def symbols(element):
    bits = unpack(element)
    return [bits >> 16 * a & 0xFFFF for a in range(8)]


# Bit i of a symbol s is the low bit of the symbol DUAL[i] * s.
DUAL = [embed(symbol) for symbol in _inverse(
    [sum((unpack(multiply(f, g)) & 1) << i for i, g in enumerate(_SYMBOL_BASIS))
     for f in _SYMBOL_BASIS])]
