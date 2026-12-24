#!/usr/bin/env python3
"""Write the CRT multiplication tables of FAEST v3.0 for lambda = 128.

The tables describe a bilinear algorithm for the product u * Delta in
GF(2^128), where Delta is given by its residues Delta' modulo the tree moduli:

    u * Delta = W_tree . (residues of the unreduced product at the tree moduli)
              + W_gate . ((F . u) AND (G . Delta'))

The derivation is that of faest-v3-security/python/first/crt_tables.py, which
follows Appendix B of the specification and says what it fixes beyond the text.

Polynomials over GF(2), bit vectors and linear forms are all integers in which
bit i is coefficient i. A matrix is a list of rows unless stated otherwise.

Run as a script, this checks the tables and writes them to crates/faest/tables.
"""

import argparse
import functools
import importlib.util
import pathlib
import sys
from typing import NamedTuple

LAMBDA = 128
FIELD_POLYNOMIAL = 1 << 128 | 0x87

# (tau, w_grind) of the "s" and "f" sets. The EM sets use the same tables.
SHAPES = ((11, 7), (17, 8))

_path = pathlib.Path(__file__).resolve().parents[3] / "faest-v3-security/python/first/crt_tables.py"
_spec = importlib.util.spec_from_file_location("first_crt_tables", _path)
generator = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(generator)


def degree(a):
    return a.bit_length() - 1


def poly_mul(a, b):
    return combine([a << i for i in range(b.bit_length())], b)


def poly_product(factors):
    return functools.reduce(poly_mul, factors, 1)


def poly_mod(a, modulus):
    while (shift := a.bit_length() - modulus.bit_length()) >= 0:
        a ^= modulus << shift
    return a


def combine(vectors, selector):
    """XOR the selected vectors: multiply by a matrix given as columns."""
    result = 0
    for i, vector in enumerate(vectors):
        if selector >> i & 1:
            result ^= vector
    return result


def apply_rows(rows, vector):
    """Multiply by a matrix given as rows."""
    return sum(((row & vector).bit_count() & 1) << i
               for i, row in enumerate(rows))


def transpose(vectors, width):
    """Transpose the first 'width' bits of the vectors."""
    return [sum((vector >> j & 1) << i for i, vector in enumerate(vectors))
            for j in range(width)]


def concatenate(vectors, widths):
    """Join bit vectors of the given widths, the first in the lowest bits."""
    result = offset = 0
    for vector, width in zip(vectors, widths, strict=True):
        result |= vector << offset
        offset += width
    return result


class Tables(NamedTuple):
    moduli: list[int]  # M_i, one for each tree
    m_tree: int  # the product of the moduli
    w_crt: list[int]  # the n_Delta COLUMNS of the lift from Delta' to Delta
    w_tree: list[int]  # 128 x n_Delta
    w_gate: list[int]  # 128 x n_mult
    f: list[int]  # n_mult x 128
    g: list[int]  # n_mult x n_Delta

    @property
    def mask_basis(self):
        """The 128 columns of the map from u_low || u_hi to a field mask."""
        w_grind = LAMBDA - len(self.w_crt)
        return self.w_crt + [self.m_tree << i for i in range(w_grind)]


@functools.cache
def derive(tau, w_grind):
    """Derive the tables for tau trees and w_grind grinding bits."""
    found = generator.tables(LAMBDA, tau, w_grind)
    return Tables(*(found[key] for key in "M Mt Wc Wt Wg F G".split()))


# Self-checks (Appendix B.6)

def require(condition, claim):
    if not condition:
        raise AssertionError(f"self-check failed: {claim}")


def check_gate_counts():
    """Compare the costs of small products with the table in Appendix B.3."""
    sizes = range(1, 13)
    require([len(generator.full(n)) for n in sizes]
            == [1, 3, 6, 9, 13, 18, 22, 26, 30, 35, 39, 44],
            "full products have the specified costs")
    require([len(generator.short(n)) for n in sizes]
            == [1, 3, 5, 8, 11, 15, 19, 23, 28, 32, 36, 40],
            "short products have the specified costs")


def check(tables):
    """Check the tables without relying on how they were derived."""
    n_delta, n_mult = len(tables.w_crt), len(tables.f)
    depths = [degree(modulus) for modulus in tables.moduli]

    def tree_residues(a):
        return concatenate([poly_mod(a, m) for m in tables.moduli], depths)

    require(len(set(tables.moduli)) == len(depths), "the moduli are distinct")
    require(tables.m_tree == poly_product(tables.moduli),
            "M_tree is the product of the moduli")
    require(all(degree(column) < n_delta and tree_residues(column) == 1 << j
                for j, column in enumerate(tables.w_crt)),
            "W_crt is the CRT lift")
    require(degree(max(tables.mask_basis)) < LAMBDA
            and generator.rank(tables.mask_basis) == LAMBDA,
            "W_crt and the multiples of M_tree form a basis of the field")

    f_columns = transpose(tables.f, LAMBDA)
    g_columns = transpose(tables.g, n_delta)
    tree_columns = transpose(tables.w_tree, n_delta)
    gate_columns = transpose(tables.w_gate, n_mult)
    require(n_mult == len(tables.g) == 312, "n_mult is that of Table B.1")
    require(all(tables.f) and all(tables.g) and all(gate_columns)
            and len(set(zip(tables.f, tables.g))) == n_mult,
            "no gate is zero, unused or repeated, so none is pruned")

    # Both sides are bilinear, so they agree if they do on all basis pairs.
    for j, delta in enumerate(tables.w_crt):
        for i in range(LAMBDA):
            product = (combine(tree_columns, tree_residues(delta << i))
                       ^ combine(gate_columns, f_columns[i] & g_columns[j]))
            require(product == poly_mod(delta << i, FIELD_POLYNOMIAL),
                    "the tables compute the field product")


def serialize(tables):
    """Rust constants: the W matrices by columns, F and G by rows."""
    lists = [
        ("MODULI", 16, tables.moduli),
        ("W_MASK", LAMBDA, tables.mask_basis),
        ("W_TREE", LAMBDA, transpose(tables.w_tree, len(tables.w_crt))),
        ("W_GATE", LAMBDA, transpose(tables.w_gate, len(tables.f))),
        ("F", LAMBDA, tables.f),
        ("G", LAMBDA, tables.g),
    ]
    text = "// Written by tools/crt_tables.py.\n"
    for name, width, words in lists:
        text += f"pub const {name}: [u{width}; {len(words)}] = [\n"
        text += "".join(f"    0x{word:0{width // 4}x},\n" for word in words) + "];\n"
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true",
                        help="compare the table files instead of writing them")
    arguments = parser.parse_args()

    repository = pathlib.Path(__file__).resolve().parent.parent
    check_gate_counts()
    status = 0
    for tau, w_grind in SHAPES:
        tables = derive(tau, w_grind)
        check(tables)
        name = f"crates/faest/tables/{LAMBDA}-{tau}-{w_grind}.rs"
        path = repository / name
        contents = serialize(tables).encode()
        if not arguments.check:
            path.write_bytes(contents)
            print(f"{name}: written")
        elif path.exists() and path.read_bytes() == contents:
            print(f"{name}: identical")
        else:
            print(f"{name}: DIFFERENT OR MISSING")
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
