#!/usr/bin/env python3
"""Derive FAEST v3's CRT multiplication tables (Appendix B of its specification) for any parameters.

    crt.py tau grind [tau grind ...]     writes crt-tau-grind.bin in the current directory

Binary polynomials and linear forms are integers. An operand is a list of linear forms, one per
coefficient, and a gate is a pair of forms to be multiplied. The output maps are found by solving
the specification's equation (3) on all basis pairs, which also verifies them. Where Appendix B
leaves a choice open (the order of gates, the representation over GF(4)), we choose as FAEST's
reference code does, so that 11 7 and 17 8 give its tables.
"""

import sys
from functools import cache, reduce
from operator import xor
from pathlib import Path

FIELD, INFINITY = 1 << 128 | 0x87, 0
SHORT = [0, 1, 3, 5, 8, 11, 15]  # gates for a product modulo x^n
GATES = {2: 3, 3: 6, 4: 9, 5: 13, 6: 15, 7: 22, 8: 24}  # gates modulo an irreducible of each degree
FULL = {
    1: "0",
    2: "1 0 01",
    3: "2 0 012 12 02 01",
    4: "3 2 23 1 0 01 13 02 0123",
    5: "01234 0234 0124 0134 023 124 34 01 04 4 3 1 0",
}


def degree(a):
    return a.bit_length() - 1


def total(xs):
    return reduce(xor, xs, 0)


def select(xs, mask):
    return total(x for i, x in enumerate(xs) if mask >> i & 1)


def times(a, b):
    return total(a << i for i in range(b.bit_length()) if b >> i & 1)


def apply(columns, a, n):
    return [total(x for x, c in zip(a, columns) if c >> i & 1) for i in range(n)]


def mod(a, m):
    while degree(a) >= degree(m):
        a ^= m << degree(a) - degree(m)
    return a


def powers(m, n, x=2):
    """The first n powers of x modulo m."""
    out = [1]
    while len(out) < n:
        out.append(mod(times(out[-1], x), m))
    return out


def residue(a, m, x=2):
    """The operand a, evaluated at x modulo m."""
    return apply(powers(m, len(a), x), a, degree(m))


def solve(vectors, targets):
    """For each target, the subset of the vectors that sums to it."""
    basis, out = {}, []
    for i, v in enumerate(vectors + targets):
        used = 1 << i if i < len(vectors) else 0
        while degree(v) in basis:
            v, used = map(xor, (v, used), basis[degree(v)])
        if i >= len(vectors):
            assert v == 0
            out.append(used)
        elif v:
            basis[degree(v)] = v, used
    return out


@cache
def irreducibles(d):
    """The smallest 32 of degree d, or all of them if there are fewer."""
    found = (q for q in range(1 << d, 2 << d) if all(mod(q, f) for f in range(2, 2 << d // 2)))
    return [q for q, _ in zip(found, range(32))]


def tree_moduli(tau, grind):
    """One distinct irreducible per vector, or None if there are too few."""
    depth, larger = divmod(128 - grind, tau)
    moduli = irreducibles(depth + 1)[:larger] + irreducibles(depth)[: tau - larger]
    return tuple(moduli) if len(moduli) == tau else None


@cache
def places(deficit, taken=(), largest=8):
    """The fewest gates, and the places (q, multiplicity), that supply the missing degree."""
    groups = [[(q, e, e, SHORT[e]) for e in range(1, min(7, largest + 1))] for q in (INFINITY, 2, 3)]
    groups += [[(7, 1, 2, 3), (7, 2, 4, 9)]]
    groups += [
        [(q, 1, d, GATES[d])] for d in range(3, largest + 1) for q in irreducibles(d) if q not in taken
    ]
    best = {0: (0, [])}
    for group in groups:
        for have, (gates, chosen) in list(best.items()):
            for q, e, d, cost in group:
                new, at = (gates + cost, chosen + [(q, e)]), min(deficit, have + d)
                best[at] = min(best.get(at, new), new)
    return best[deficit]


def gate_count(tau, grind):
    return places(127, tuple(q for q in tree_moduli(tau, grind) if q < 512))[0]


def full(a, b):
    """Gates for the whole product of two operands."""
    if len(a) in FULL:
        return [tuple(total(x[int(i)] for i in s) for x in (a, b)) for s in FULL[len(a)].split()]
    return [g for q, e in places(2 * len(a) - 1, (), 4)[1] for g in gates_at(q, e, a, b)]


def short(a, b):
    """Gates for the product modulo x^len(a)."""
    return full(a, b) if len(a) == 1 else full(a[:-1], b[:-1]) + [(a[0], b[-1]), (a[-1], b[0])]


def tower(a, q):
    """Write a residue modulo q as a polynomial over GF(4), and evaluate it at five or six places."""
    d = degree(q)
    maps = []  # from GF(2)[x] / q to GF(4)[y] / (y^3 + y^2 + 1) or GF(4)[y] / (y^4 + omega y^3 + y^2 + 1)
    for omega in (w for w in range(1 << d) if mod(times(w, w), q) == w ^ 1):
        for y in (powers(q, 5, y) for y in range(1 << d)):
            if y[d // 2] ^ y[2] ^ 1 == (mod(times(omega, y[3]), q) if d == 8 else 0):
                basis = [mod(times(w, p), q) for p in y[: d // 2] for w in (1, omega)]
                maps.append(solve(basis, [1 << i for i in range(d)]))
    a = apply(min(maps, key=lambda m: [m[1] >> i & 3 for i in range(0, d, 2)]), a, d)
    c = list(zip(a[::2], a[1::2]))
    add = lambda x, y: (x[0] ^ y[0], x[1] ^ y[1])
    turn = lambda x, n=1: turn((x[1], x[0] ^ x[1]), n - 1) if n else x  # multiplies by omega^n
    values = [c[0]] + [reduce(add, (turn(x, i * n) for i, x in enumerate(c))) for n in range(3)] + [c[-1]]
    if d == 8:  # modulo y^2 + omega y + 1
        lo, hi = add(add(c[0], c[2]), turn(c[3])), add(c[1], turn(add(c[2], c[3])))
        values += [lo, hi, add(lo, hi)]
    return [f for x, y in values for f in (x, y, x ^ y)]


def gates_at(q, e, a, b):
    """Gates for the product at the place q, with multiplicity e."""
    if q == INFINITY:
        return short(a[::-1][:e], b[::-1][:e])
    if q in (2, 3):
        return short(residue(a, 1 << e, q), residue(b, 1 << e, q))
    a, b = (residue(x, reduce(times, [q] * e)) for x in (a, b))
    return list(zip(tower(a, q), tower(b, q))) if degree(q) in (6, 8) else full(a, b)


def write(tau, grind, directory="."):
    """Write the tables in the order in which voleith.h's load_tables reads them."""
    n, moduli = 128 - grind, tree_moduli(tau, grind)
    u, delta = [1 << i for i in range(128)], [1 << i for i in range(n)]
    gates = [g for q, e in places(127, moduli)[1] for g in gates_at(q, e, u, delta)]
    assert len(gates) == gate_count(tau, grind)
    # A bilinear form has bit 128 i + j set if it contains u_i * delta_j.
    product = [total(1 << 128 * i + k - i for i in range(128) if 0 <= k - i < n) for k in range(127 + n)]
    known = [f for q in moduli for f in residue(product, q)]
    known += [select([g << 128 * i for i in range(128)], f) for f, g in gates]
    output = apply(solve(known, residue(product, FIELD)), u, len(known))
    from_residues = solve([f for q in moduli for f in residue(delta, q)], delta)
    lift = apply(from_residues, delta, n) + [reduce(times, moduli) << i for i in range(grind)]
    words = [len(gates), *moduli, *lift, *output[:n]]
    words += [x for (f, g), w in zip(gates, output[n:]) for x in (f, select(from_residues, g), w)]
    Path(directory, f"crt-{tau}-{grind}.bin").write_bytes(b"".join(w.to_bytes(16, "little") for w in words))


if __name__ == "__main__":
    if len(sys.argv) % 2 == 0 or len(sys.argv) < 3:
        sys.exit("usage: crt.py TAU GRIND [TAU GRIND]...")
    for tau, grind in zip(sys.argv[1::2], sys.argv[2::2]):
        write(int(tau), int(grind))
