"""Regenerates the CRT tables of FAEST v3 from Appendix B of the specification.

Appendix B leaves open the representation over F_4 and the choice among formulas of equal cost.
There we choose as the FAEST team's generator does (tables/vole_mult_tables.cpp, faest-ref 3.0.3);
../check_reference.py confirms that the tables are equal. Run as a script, this file builds the
eight table sets, checks them and prints their statistics.

Polynomials over F_2, vectors of bits and linear forms are integers, with bit i for coefficient i.
A gate is a pair of linear forms, one on each factor, whose values are multiplied. A place is a
pair (q, e), for the modulus q^e, or ("inf", e), for the highest e coefficients.
"""

from collections import Counter
from functools import cache, reduce
from itertools import accumulate

FIELDS = {128: 1 << 128 | 0x87, 192: 1 << 192 | 0x87, 256: 1 << 256 | 0x425}
INFINITY, X, X_PLUS_1 = "inf", 0b10, 0b11
LARGEST_PLACE = 12  # the searches consider places up to this degree
TOWER_GATES = {6: 15, 8: 24}  # gates modulo an irreducible polynomial of these degrees

# The formulas of Karatsuba and Montgomery. A gate multiplies the sums of the listed coefficients.
FORMULAS = {
    1: "0",
    2: "1 0 01",
    3: "2 0 012 12 02 01",
    5: "01234 0234 0124 0134 023 124 34 01 04 4 3 1 0",
}
# Two fixed choices among options of equal cost. The second is from Table B.1.
PLACES_FOR_SEVEN_TERMS = ((INFINITY, 1), (X, 1), (X_PLUS_1, 3), (7, 1), (11, 1), (13, 1))
MULTIPLICITY_AT_INFINITY = 3


def degree(f):
    return f.bit_length() - 1


def product(f, g):
    return comp(g, (f << i for i in range(g.bit_length())))


def remainder(f, g):
    while degree(f) >= degree(g):
        f ^= g << degree(f) - degree(g)
    return f


def powers(base, modulus, count):
    """The first count powers of base, reduced."""
    step = lambda power, _: remainder(product(power, base), modulus)
    return list(accumulate(range(count - 1), step, initial=1))


@cache
def irreducibles(d):
    """The irreducible polynomials of degree d, in increasing order."""
    divisors = [q for smaller in range(1, d // 2 + 1) for q in irreducibles(smaller)]
    return [f for f in range(1 << d, 2 << d) if all(remainder(f, q) for q in divisors)]


def par(x):
    return x.bit_count() & 1


def comp(form, rows):
    """The sum of the rows that the bits of form select."""
    total = 0
    for bit, row in zip(reversed(f"{form:b}"), rows):
        if bit == "1":
            total ^= row
    return total


def units(n):
    return [1 << i for i in range(n)]


def transpose(columns, height):
    return [sum((c >> r & 1) << i for i, c in enumerate(columns)) for r in range(height)]


def tensor(form, vector, width):
    """Copies of vector in fields of width bits, with field i filled if form has bit i."""
    return comp(form, (vector << width * i for i in range(form.bit_length())))


def eliminate(basis, vector, used=0):
    """Clears the leading bit while the basis can, and tracks the columns that this adds."""
    while degree(vector) in basis:
        other, mask = basis[degree(vector)]
        vector, used = vector ^ other, used ^ mask
    return vector, used


def echelon(columns):
    """A basis of the span by leading bit, each vector with the mask of columns that sum to it."""
    basis = {}
    for i, column in enumerate(columns):
        vector, used = eliminate(basis, column, 1 << i)
        if vector:
            basis[degree(vector)] = vector, used
    return basis


def rank(columns):
    return len(echelon(columns))


def solve(columns, targets):
    """For each target, a mask of columns that sum to it, or None."""
    basis = echelon(columns)
    return [None if rest else used for rest, used in (eliminate(basis, t) for t in targets)]


def solve_lin(cols, target):
    return solve(cols, [target])[0]


def substitute(gates, left, right):
    """The gates, for factors whose coefficients are the forms in left and in right."""
    return [(comp(f, left), comp(g, right)) for f, g in gates]


@cache
def full(n):
    """Gates for the product of two polynomials with n terms."""
    if n in FORMULAS:
        forms = [sum(1 << int(i) for i in gate) for gate in FORMULAS[n].split()]
        return list(zip(forms, forms))
    options = []
    if n % 2 == 0:  # Karatsuba's formula on halves
        low, high = units(n)[: n // 2], units(n)[n // 2 :]
        both = [a ^ b for a, b in zip(low, high)]
        options.append([g for s in (high, low, both) for g in substitute(full(n // 2), s, s)])
    if n == 7:
        places = PLACES_FOR_SEVEN_TERMS
        assert cost(places) == cost(cheapest_places(13, 6, [INFINITY]))
    else:
        places = cheapest_places(2 * n - 1, n - 1, [INFINITY])
    options.append(gates_at(places, n, n))
    return min(options, key=len)


@cache
def short(n):
    """Gates for the lowest n coefficients of the product."""
    options = [full(n)]
    for m in range((n + 1) // 2, n):  # the lowest m terms in full, then the two cross products
        low, high = units(n - m), units(n)[m:]
        cross = substitute(short(n - m), low, high) + substitute(short(n - m), high, low)
        options.append(full(m) + cross)
    return min(options, key=len)


def to_extension(q):
    """Forms that write a residue modulo q as a polynomial in y over F_4 = {0, 1, omega, omega+1}.

    The modulus in y is y^3 + y^2 + 1 for degree 6, and y^4 + omega y^3 + y^2 + 1 for degree 8.
    Form 2i gives the constant part of coefficient i, and form 2i + 1 the part in omega. Of the
    isomorphisms, we take the one with the least image of x, compared from coefficient 0 up.
    """
    d = degree(q)
    multiply = lambda f, g: remainder(product(f, g), q)
    isomorphisms = []
    for omega in range(1 << d):
        if multiply(omega, omega) != omega ^ 1:
            continue
        for root in range(1 << d):
            y = powers(root, q, 5)
            value = y[3] ^ y[2] ^ 1 if d == 6 else y[4] ^ multiply(omega, y[3]) ^ y[2] ^ 1
            if value == 0:
                basis = [multiply(c, power) for power in y[: d // 2] for c in (1, omega)]
                isomorphisms.append(solve(basis, units(d)))
    image_of_x = lambda columns: [columns[1] >> i & 3 for i in range(0, d, 2)]
    return transpose(min(isomorphisms, key=image_of_x), d)


@cache
def tower(q):
    """Gates for the product modulo q, of degree 6 or 8, by evaluation over F_4."""
    forms = to_extension(q)
    c = list(zip(forms[::2], forms[1::2]))
    add = lambda a, b: (a[0] ^ b[0], a[1] ^ b[1])
    turn = lambda a, n=1: turn((a[1], a[0] ^ a[1]), n - 1) if n else a  # multiplies by omega^n
    at_power = lambda n: reduce(add, (turn(a, i * n) for i, a in enumerate(c)))
    values = [c[0], at_power(0), at_power(1), at_power(2), c[-1]]  # y = 0, 1, omega, omega^2, inf
    if degree(q) == 8:  # and Karatsuba's formula modulo y^2 + omega y + 1
        low, high = add(add(c[0], c[2]), turn(c[3])), add(c[1], turn(add(c[2], c[3])))
        values += [low, high, add(low, high)]
    gates = [(f, f) for a, b in values for f in (a, b, a ^ b)]
    assert len(gates) == TOWER_GATES[degree(q)]
    return gates


def place_degree(q, e):
    return e if q == INFINITY else e * degree(q)


def in_tower(q, e):
    return e == 1 and place_degree(q, e) in TOWER_GATES


def local_gates(q, e):
    """Gates for the product of two residues at the place."""
    if q in (INFINITY, X, X_PLUS_1):
        return short(e)
    return tower(q) if in_tower(q, e) else full(place_degree(q, e))


def cost(places):
    """The number of gates at these places."""
    count = lambda q, e: TOWER_GATES[degree(q)] if in_tower(q, e) else len(local_gates(q, e))
    return sum(count(q, e) for q, e in places)


def residue_forms(q, e, n):
    """The coefficients of the residue at the place, as forms on a polynomial with n terms."""
    if q == INFINITY:
        return units(n)[::-1][:e]
    if q == X_PLUS_1:  # in the basis of powers of x + 1
        return transpose(powers(X_PLUS_1, 1 << e, n), e)
    return transpose(powers(X, reduce(product, [q] * e), n), place_degree(q, e))


def gates_at(places, left_terms, right_terms):
    """The gates at all the places, as forms on the coefficients of the two factors."""
    gates = []
    for q, e in places:
        left, right = residue_forms(q, e, left_terms), residue_forms(q, e, right_terms)
        gates += substitute(local_gates(q, e), left, right)
    return gates


def cheapest_places(total, largest, first=(), taken=()):
    """Places whose degrees sum to total, each at most largest, with the fewest gates.

    The candidates are first, then the irreducible polynomials outside taken in increasing order.
    Among choices of equal cost, the earlier candidates get the higher multiplicities.
    """
    candidates = list(first)
    for d in range(1, largest + 1):
        candidates += [q for q in irreducibles(d) if q not in taken][: total // d]
    best = {0: (0, ())}  # by sum of degrees, for the candidates after the current one
    for q in reversed(candidates):
        later, best = best, {}
        for e in range(largest // place_degree(q, 1), -1, -1):
            place = ((q, e),) if e else ()
            gates_here = cost(place)
            for have, (gates, places) in later.items():
                have, gates = have + place_degree(q, e), gates + gates_here
                if have <= total and (have not in best or gates < best[have][0]):
                    best[have] = gates, place + places
    return best[total][1]


def degrees(lam, tau, w):
    """The block sizes d_i, the larger size k and the number tau_1 of blocks that have it."""
    smaller, larger_blocks = divmod(lam - w, tau)
    sizes = [smaller + 1] * larger_blocks + [smaller] * (tau - larger_blocks)
    return sizes, smaller + 1, larger_blocks


@cache
def tables(lam, tau, w):
    sizes, k, larger_blocks = degrees(lam, tau, w)
    terms = lam - w
    moduli = irreducibles(k)[:larger_blocks] + irreducibles(k - 1)[: tau - larger_blocks]
    residues = lambda n: [form for q in moduli for form in residue_forms(q, 1, n)]
    lift = solve(transpose(residues(terms), terms), units(terms))

    # The product u * Delta has lam + terms - 1 coefficients, and its residues supply terms bits.
    missing = lam - 1 - MULTIPLICITY_AT_INFINITY
    places = ((INFINITY, MULTIPLICITY_AT_INFINITY),)
    places += cheapest_places(missing, LARGEST_PLACE, taken=moduli)
    gates = gates_at(places, lam, terms)

    # A bilinear form has bit lam * i + j if it contains u_i Delta_j. We write each coefficient of
    # the product in the field as a sum of residues and gates.
    length = lam + terms - 1
    coefficients = [
        sum(1 << lam * i + n - i for i in range(lam) if 0 <= n - i < terms) for n in range(length)
    ]
    known = [comp(form, coefficients) for form in residues(length)]
    known += [tensor(f, g, lam) for f, g in gates]
    wanted = [comp(form, coefficients) for form in residue_forms(FIELDS[lam], 1, length)]
    sums = solve(known, wanted)

    lift_rows = transpose(lift, terms)
    return dict(
        lam=lam,
        tau=tau,
        w=w,
        ds=sizes,
        k=k,
        t1=larger_blocks,
        M=moduli,
        Mt=reduce(product, moduli),
        Wc=lift,
        F=[f for f, _ in gates],
        G=[comp(g, lift_rows) for _, g in gates],
        Wt=[s & (1 << terms) - 1 for s in sums],
        Wg=[s >> terms for s in sums],
        nmult=len(gates),
        places=places,
    )


def check(table):
    """Asserts the cost, the ranks and properties (2) and (3). Returns the number of pairs."""
    lam, w, moduli, lift = table["lam"], table["w"], table["M"], table["Wc"]
    terms, starts = lam - w, list(accumulate(table["ds"], initial=0))
    assert table["nmult"] == cost(cheapest_places(lam - 1, LARGEST_PLACE, [INFINITY], moduli))
    assert rank(lift) == terms
    assert rank(lift + [table["Mt"] << i for i in range(w)]) == lam

    # Field i of the integers below holds a value for u = x^i, so one comparison covers lam pairs.
    pack = lambda values: sum(value << lam * i for i, value in enumerate(values))
    times_x = lambda f, modulus: list(
        accumulate(range(lam - 1), lambda g, _: remainder(g << 1, modulus), initial=f)
    )
    tree_columns = transpose(table["Wt"], terms)
    gate_columns = transpose(table["Wg"], table["nmult"])
    gate_outputs = [tensor(f, column, lam) for f, column in zip(table["F"], gate_columns)]
    pairs = 0
    for column, unit, active in zip(lift, units(terms), transpose(table["G"], terms)):
        residues = [remainder(column, q) for q in moduli]
        assert degree(column) < terms
        assert sum(r << start for r, start in zip(residues, starts)) == unit
        (block,) = (i for i, r in enumerate(residues) if r)  # the other residues stay zero
        columns = tree_columns[starts[block] : starts[block + 1]]
        from_tree = pack(comp(r, columns) for r in times_x(residues[block], moduli[block]))
        assert pack(times_x(column, FIELDS[lam])) == from_tree ^ comp(active, gate_outputs)
        pairs += lam
    return pairs


def describe(table, pairs):
    F, G, places = table["F"], table["G"], table["places"]
    assert len(set(F[:5])) == len(set(G[:5])) == 4
    names = {INFINITY: "inf", X: "x", X_PLUS_1: "(x+1)", 7: "(x^2+x+1)"}
    listed = [f"{names[q]}^{e}" for q, e in places if q in names]
    others = Counter(place_degree(q, e) for q, e in places if q not in names)
    listed.append("others by degree " + " ".join(f"{n}x{d}" for d, n in others.items()))
    used = reduce(int.__or__, table["Wg"]).bit_count()
    print(f"lambda {table['lam']}, tau {table['tau']}, w {table['w']}: {len(F)} gates")
    print(f"  {len(places)} places, degrees sum to {sum(place_degree(*p) for p in places)}:")
    print("   ", ", ".join(listed))
    print(
        f"  gates: {sum(0 in gate for gate in zip(F, G))} zero,",
        f"{len(F) - len(set(zip(F, G)))} repeated, {len(F) - used} unused",
    )
    print(
        f"  rank of F {rank(F)}, rank of G {rank(G)}, repeated rows of F {len(F) - len(set(F))},",
        f"least weight of a row of G {min(g.bit_count() for g in G)}",
    )
    print(f"  {pairs} basis pairs checked", flush=True)


if __name__ == "__main__":
    SETS = [(128, 11, 7), (128, 17, 8), (192, 16, 12), (192, 24, 8)]
    SETS += [(192, 16, 8), (192, 25, 8), (256, 22, 6), (256, 33, 8)]
    print("gates for full products: ", [len(full(n)) for n in range(1, LARGEST_PLACE + 1)])
    print("gates for short products:", [len(short(n)) for n in range(1, LARGEST_PLACE + 1)])
    assert cost([(INFINITY, 3), (7, 2)]) == cost([(INFINITY, 5), (7, 1)]) == 14
    for parameters in SETS:
        describe(tables(*parameters), check(tables(*parameters)))
    sizes = [degrees(*parameters)[0] for parameters in SETS]
    for d in sorted(set().union(*sizes)):
        most, available = max(s.count(d) for s in sizes), len(irreducibles(d))
        print(f"degree {d}: at most {most} tree moduli, of {available} irreducible polynomials")
