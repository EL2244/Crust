"""Small copy of the batch proof's inner protocol (Section 5), run against a greedy cheater.

Usage: toy_batch.py RUNS SEED

This is the batch proof of Section 5 over F = GF(256): 8 copies, 8 slots of which 4
are live, 3 lanes of 2 bits, two chi layers of a toy Keccak, a straight-line program
undone in two stages of products, the four-bits-to-a-byte packing of Lemma 3, and
end batching with the ring switch of Lemma 2. Section 10 compares its pass rates
with the bound 1 - prod(1 - d/q) of Lemma 1 and Theorem 2.

The script first searches for the elements phi and psi of Lemma 3 and prints them.
It then prints the pass rates of honest runs, of two false tables and of four
mutants of the verifier, each beside the bound from its rounds' degrees.
"""

import itertools
import random
import sys

import gf
from gf import (
    CANTOR,
    Claim,
    Rejected,
    eq,
    fold,
    inner,
    inv,
    lagrange_at,
    mul,
    omega,
    pass_rate,
    poly_eval,
    poly_mul,
    power,
    xor_sum,
)

# RC_l of the two toy layers, on the two bits of lane 0.
ROUND_CONSTANTS = [[1, 0], [1, 1]]

# The schedule of Section 5: for each stage, the sums to expand, then the products
# u*w to open, grouped by the factor u.
SCHEDULE = (((11, 12), [(9, [10, 2])]), ((9, 10), [(0, [1, 5]), (2, [3]), (4, [1])]))


# Lemma 3: the packing elements phi and psi.


def trace(a):
    """Tr(a), the sum of the eight conjugates of a."""
    return xor_sum(power(a, 1 << j) for j in range(8))


def rank(vectors):
    """The rank of a list of bytes over GF(2)."""
    basis = []
    for x in vectors:
        for y in basis:
            x = min(x, x ^ y)
        if x:
            basis.append(x)
    return len(basis)


def find_packing():
    """The first triple, in order, that gives phi with sum 1 and a psi with
    Tr(psi_i phi_k phi_l) = [i = k = l]; psi_i is the last such element."""
    for a, b, c in itertools.combinations(range(2, 256), 3):
        phi = [a, b, c, 1 ^ a ^ b ^ c]
        products = [mul(x, y) for x, y in itertools.combinations(phi, 2)]
        if rank(products) > 4 or rank(products + [mul(x, x) for x in phi]) != rank(products) + 4:
            continue
        psi = [
            [
                t
                for t in range(256)
                if all(trace(mul(t, phi[k], phi[l])) == (k == l == i) for k in range(4) for l in range(4))
            ][-1]
            for i in range(4)
        ]
        return phi, psi


PHI, PSI = find_packing()
print('phi', PHI, 'psi', PSI)


def novel_basis(count):
    """The basis polynomials X_i of Section 2, products of the sigma_j over the set bits of i."""
    basis = [[1]]
    for i in range(1, count):
        j = i.bit_length() - 1
        sigma = [0, 1]
        for _ in range(j):
            sigma = [a ^ b for a, b in zip(poly_mul(sigma, sigma), sigma + [0] * len(sigma))]
        basis.append(poly_mul(basis[i - (1 << j)], sigma))
    return basis


# The skip round's map: the sum over the 4 points of X_i is [i = 3].
NOVEL_BASIS = novel_basis(10)
assert [xor_sum(poly_eval(x, omega(d)) for d in range(4)) for x in NOVEL_BASIS] == [0, 0, 0, 1] + [0] * 6


# Small helpers.


def multilinear(table, point):
    """The multilinear extension of table at point."""
    return xor_sum(mul(eq(point, i), table[i]) for i in range(len(table)))


def linear_combination(a, x, b, z):
    """x a + z b, for linear forms given as dicts from wires to coefficients."""
    combined = {u: mul(c, x) for u, c in a.items()}
    for u, c in b.items():
        combined[u] = combined.get(u, 0) ^ mul(c, z)
    return combined


def apply_linear(matrix, bits):
    """The linear part L of the toy round, over GF(2)."""
    return [xor_sum(a & b for a, b in zip(row, bits)) for row in matrix]


def chi(b):
    """chi on 3 lanes of 2 bits: bit k is bit k & 1 of lane k // 2."""
    return [b[k] ^ mul(b[(k + 2) % 6] ^ 1, b[(k + 4) % 6]) for k in range(6)]


def chi_value(tables):
    """Sum over lanes a of <weight_a, b_a + (b_(a+1) + 1) b_(a+2)>, with three weight
    tables followed by three input tables."""
    return xor_sum(
        inner(tables[a], tables[3 + a])
        ^ inner(tables[a], [u ^ 1 for u in tables[3 + (a + 1) % 3]], tables[3 + (a + 2) % 3])
        for a in range(3)
    )


def sum_rounds(claim, tables, value, count, degree):
    """count sum rounds, each folding the top bit of every table. Returns the folded
    tables and the new point, lowest bit first."""
    point = []
    for _ in range(count):
        halve = lambda t: [fold(x, [1 ^ t, t]) for x in tables]
        t = claim.sum_round(value(tables), lambda t: value(halve(t)), degree)
        tables = halve(t)
        point.insert(0, t)
    return tables, point


def entry(states, n, d, i):
    """The state of copy 4 (n & 1) + i at slot 4 (n >> 1) + d, so that bit 1 of n tells
    whether the slot is live, d is the digit of the skip round and i the packed index."""
    return states[4 * (n & 1) + i][4 * (n >> 1) + d]


# The table and the relation.


class BatchTable:
    """The committed bits In, the uncommitted states S_l, and the program.

    views[u] maps (slot, 0 for In or 1 for Out, bit) to a coefficient. Wires 0 to 7 are
    views, wire 8 is the statement wire, and wires 9 to 12 are sums, each given as
    (constant, linear terms (wire, coefficient), products (wire, wire)).
    """

    def __init__(self, linear, inputs, states, views, sums, statement):
        self.linear = linear
        self.inputs = inputs
        self.states = states
        self.views = views
        self.sums = sums
        self.statement = statement

    def wires(self, i):
        """The program's wires in copy i."""
        w = [
            xor_sum(mul(c, (self.states[2] if out else self.inputs)[i][slot][k]) for (slot, out, k), c in view.items())
            for view in self.views
        ] + [self.statement[i]]
        for j in range(9, 13):
            constant, linear, products = self.sums[j]
            w.append(
                constant ^ xor_sum(mul(a, w[u]) for u, a in linear) ^ xor_sum(mul(w[u], w[t]) for u, t in products)
            )
        return w


def make_table(bad):
    """A random table on which constraints 11 and 12 (wires 11 and 12 are zero) hold,
    with one bit flipped in copy 5 if bad."""
    linear = [[random.getrandbits(1) for _ in range(6)] for _ in range(6)]
    inputs = [[[random.getrandbits(1) for _ in range(6)] for s in range(8)] for i in range(8)]
    # S_0 = In on live slots; S_(l+1) = chi(L S_l) + RC_l there; zero elsewhere.
    states = [[[x if s < 4 else [0] * 6 for s, x in enumerate(copy)] for copy in inputs]]
    for l in (0, 1):
        states.append(
            [
                [
                    (
                        [
                            a ^ (ROUND_CONSTANTS[l][k] if k < 2 else 0)
                            for k, a in enumerate(chi(apply_linear(linear, x)))
                        ]
                        if s < 4
                        else x
                    )
                    for s, x in enumerate(copy)
                ]
                for copy in states[l]
            ]
        )
    views = [{(random.randrange(4), j & 1, k): gf.draw() for k in range(6)} for j in range(6)]
    # Views 6 and 7 pack the bits of slots 4-5 and 6-7 of In into a byte.
    views += [{(a + k // 6, 0, k % 6): 1 << k for k in range(8)} for a in (4, 6)]
    c0, c1 = gf.draw(), gf.draw()
    sums = {
        9: (c0, [(4, c1)], [(0, 1), (2, 3)]),
        10: (0, [(8, 1)], [(0, 5)]),
        11: (0, [(6, 1)], [(9, 10), (9, 2)]),
        12: (0, [(10, 1), (7, 1)], [(4, 1)]),
    }
    statement = [gf.draw() for _ in range(8)]
    table = BatchTable(linear, inputs, states, views, sums, statement)
    # Set the free slots so that wires 11 and 12 vanish.
    for i in range(8):
        w = table.wires(i)
        for slot, value in ((4, w[11]), (6, w[12])):
            for k in range(8):
                inputs[i][slot + k // 6][k % 6] ^= value >> k & 1
    if bad:
        inputs[5][4][0] ^= 1
    return table


# Step 2: undo the products.


def undo_products(claim, sums, wires, point, linear_weights, mutant):
    """Stages 2 and 1: expand, eq rounds, cross rounds, and move (P).
    Returns the point r and the weights on the remaining wires."""
    product_weights = {}
    for expand, openings in SCHEDULE:
        for j in expand:
            a = linear_weights.pop(j)
            constant, linear, products = sums[j]
            claim.value ^= mul(a, constant)
            for u, b in linear:
                linear_weights[u] = linear_weights.get(u, 0) ^ mul(a, b)
            for pair in products:
                product_weights[pair] = a
        opened = {(u, t): product_weights.pop((u, t)) for u, factors in openings for t in factors}
        # Lambda: the terms that count as one table.
        rest = [
            xor_sum(mul(a, wires[u][i]) for u, a in linear_weights.items())
            ^ xor_sum(mul(a, wires[u][i], wires[t][i]) for (u, t), a in product_weights.items())
            for i in range(8)
        ]

        def value_at(y):
            return multilinear(rest, y) ^ xor_sum(
                mul(a, multilinear(wires[u], y), multilinear(wires[t], y)) for (u, t), a in opened.items()
            )

        def partial(y):
            return xor_sum(
                mul(eq(point[len(y) :], i), value_at(y + [i >> j & 1 for j in range(3 - len(y))]))
                for i in range(8 >> len(y))
            )

        # Eq rounds renew r.
        y = []
        for j in range(3):
            y.append(claim.eq_round(partial(y), lambda t: partial(y + [t]), point[j]))
        point = y

        # Cross rounds halve sum_u A_u B_u down to one product; scale tracks prod y.
        pairs = [({u: 1}, {t: opened[u, t] for t in factors}) for u, factors in openings]
        rest_value = multilinear(rest, point)
        form = lambda d: xor_sum(mul(a, multilinear(wires[u], point)) for u, a in d.items())
        total = lambda pairs, scale: xor_sum(mul(form(a), form(b)) for a, b in pairs) ^ mul(scale, rest_value)
        scale = 1
        while len(pairs) > 1:
            half = (len(pairs) + 1) // 2
            pairs += [({}, {})] * (2 * half - len(pairs))
            halve = lambda t: [
                (
                    linear_combination(pairs[i][0], 1, pairs[half + i][0], t),
                    linear_combination(pairs[i][1], t, pairs[half + i][1], 1),
                )
                for i in range(half)
            ]
            t = claim.cross_round(total(pairs, scale), lambda t: total(halve(t), mul(scale, t)))
            pairs = halve(t)
            scale = mul(scale, t)

        # Move (P): the prover sends a for A, choosing it to absorb any defect.
        defect = claim.value ^ total(pairs, scale)
        b = form(pairs[0][1])
        a = form(pairs[0][0]) ^ (mul(defect, inv(b)) if b else 0)
        gamma = 0 if mutant == 'P' else gf.draw()
        claim.degrees.append(1)
        if not scale:
            raise Rejected
        claim.value = mul(claim.value ^ mul(gamma, a), inv(scale))
        linear_weights = linear_combination(
            linear_weights, 1, linear_combination(pairs[0][0], gamma, pairs[0][1], a), inv(scale)
        )
    return point, linear_weights


# Step 4: undo one chi layer.


def undo_chi_layer(claim, table, layer, weights, live_point, digit_weights, copy_weights, mutant):
    """Turn a claim on <U, S_(layer+1)>, folded by eq(live_point, n) digit_weights[d]
    copy_weights[i], into one on S_layer. Returns the new U and fold weights."""
    folded = [
        xor_sum(
            mul(eq(live_point, n), digit_weights[d], copy_weights[i], entry(table.states[layer + 1], n, d, i)[k])
            for n in range(4)
            for d in range(4)
            for i in range(4)
        )
        for k in range(6)
    ]

    # (a) Laurent round on two groups, lanes 0 and 1, and lane 2.
    def group_weights(t):
        return [
            poly_eval(weights[:4], inv(t)),
            mul(poly_eval(weights[:4], inv(t)), t, t),
            poly_eval(weights[4:], inv(t)),
        ]

    laurent = claim.interpolate(
        inner(weights, folded),
        lambda t: mul(t, t, t, xor_sum(mul(group_weights(t)[k // 2], power(t, k & 1), folded[k]) for k in range(6))),
        6,
        [0, 0, 0, 1, 0, 0, 0],
        3,
        3,
    )
    kappa = group_weights(laurent)
    # RC_l, on live slots, moves into v.
    claim.value ^= mul(kappa[0], poly_eval(ROUND_CONSTANTS[layer], laurent), 1 ^ live_point[1])

    # (b) Lemma 3: pack the four bits indexed by i into a byte.
    packed = [
        [
            xor_sum(
                mul(PHI[i], apply_linear(table.linear, entry(table.states[layer], n, d, i))[2 * a + z])
                for i in range(4)
            )
            for d in range(4)
            for n in range(4)
            for z in (0, 1)
        ]
        for a in range(3)
    ]

    def frobenius_weights(j, a):
        """The weights of term j of the trace, for lane a."""
        return [
            mul(
                xor_sum(mul(power(copy_weights[i], 1 << j), PSI[i]) for i in range(4)),
                power(mul(digit_weights[d], eq(live_point, n), kappa[a], power(laurent, z)), 1 << j),
            )
            for d in range(4)
            for n in range(4)
            for z in (0, 1)
        ]

    terms = [chi_value([frobenius_weights(j, a) for a in range(3)] + packed) for j in range(8)]
    defect = power(claim.value, 128) ^ xor_sum(power(terms[j], 128 >> j) for j in range(8))
    error = [0] * 8
    while defect:
        error = gf.lie(7, [0] * 7 + [1], gf.draw() or 1)
        if mutant == 'gamma':
            error[0] ^= poly_eval(error, 2)
        if xor_sum(power(error[j], 128 >> j) for j in range(8)) == defect:
            break
    gamma = 2 if mutant == 'gamma' else gf.draw()
    claim.degrees.append(7)
    sent = [a ^ b for a, b in zip(terms, error)][:7]
    # v^128 = sum v_k^(2^(7-k)) defines v_7; then v = sum gamma^k v_k.
    claim.value = poly_eval(
        sent + [power(claim.value, 128) ^ xor_sum(power(sent[j], 128 >> j) for j in range(7))], gamma
    )
    tables = [
        [poly_eval(c, gamma) for c in zip(*[frobenius_weights(j, a) for j in range(8)])] for a in range(3)
    ] + packed

    # (c) Skip round on the digit d, then sum rounds on n and z.
    skip = lambda t: [fold(u, lagrange_at(4, t)) for u in tables]
    zeta = claim.interpolate(
        chi_value(tables),
        lambda t: chi_value(skip(t)),
        9,
        [xor_sum(power(omega(d), i) for d in range(4)) for i in range(10)],
        3,
    )
    tables, point = sum_rounds(claim, skip(zeta), chi_value, 3, 3)

    # (d) The prover sends the folded inputs b of chi; a cheater searches for passing ones.
    values = [u[0] for u in tables[3:]]
    true_values = values[:]
    for _ in range(3000):
        if claim.value == chi_value(tables[:3] + [[u] for u in values]) or mutant == 'check':
            break
        values = [u ^ c for u, c in zip(true_values, gf.lie(2, [0, 0, 1], gf.draw() or 1))]
    else:
        raise Rejected

    # (e) Merge by alpha and pull back through L.
    alpha = gf.draw()
    claim.degrees.append(2)
    claim.value = poly_eval(values, alpha)
    weights = [
        xor_sum(mul(table.linear[k][j], power(alpha, k // 2), eq(point[:1], k & 1)) for k in range(6)) for j in range(6)
    ]
    return weights, point[1:], lagrange_at(4, zeta), PHI


# Step 5: end batching.


def end_batching(claim, inputs, input_value, input_weights, first_weight, weights, last_weight, mutant):
    """Step 5 with two claims on In: merge by mu, sum rounds, open to a_0 and a_1,
    merge by mu', open to the s_c and ring-switch (Lemma 2)."""
    mu = gf.draw()
    claim.degrees.append(1)
    claim.value = input_value ^ mul(mu, claim.value)

    def folded_inputs(weight):
        return [xor_sum(mul(weight(i, t), inputs[i][t][k]) for i in range(8) for t in range(8)) for k in range(6)] + [
            0,
            0,
        ]

    tables, xi = sum_rounds(
        claim,
        [input_weights + [0, 0], folded_inputs(first_weight), weights + [0, 0], folded_inputs(last_weight)],
        lambda x: inner(*x[:2]) ^ mul(mu, inner(*x[2:])),
        3,
        2,
    )
    u0, a0, u1, a1 = [u[0] for u in tables]
    u1 = mul(u1, mu)
    defect = claim.value ^ mul(u0, a0) ^ mul(u1, a1)
    if defect:
        if u0 == u1:
            raise Rejected
        defect = mul(defect, inv(u0 ^ u1))
        a0 ^= defect
        a1 ^= defect

    mu2 = 1 if mutant == 'mu' else gf.draw()
    claim.degrees.append(1)
    # A symbol packs the two bits c of lane a.
    index = [(a, i, t) for a in range(4) for i in range(8) for t in range(8)]
    symbol_weights = [mul(eq(xi[1:], a), first_weight(i, t) ^ mul(mu2, last_weight(i, t))) for a, i, t in index]

    def bits(c):
        return [inputs[i][t][2 * a + c] if a < 3 else 0 for a, i, t in index]

    sent = [inner(symbol_weights, bits(c)) for c in (0, 1)]
    defect = a0 ^ mul(mu2, a1) ^ multilinear(sent, xi[:1])
    sent = [u ^ defect for u in sent]
    varsigma = [gf.draw(), gf.draw()]
    claim.degrees.append(1)
    claim.value = xor_sum(mul(varsigma[j], CANTOR[c], power(sent[c], 1 << j)) for j in (0, 1) for c in (0, 1))
    tables, _ = sum_rounds(
        claim,
        [
            [mul(varsigma[0], u) ^ mul(varsigma[1], u, u) for u in symbol_weights],
            [omega(a + 2 * b) for a, b in zip(bits(0), bits(1))],
        ],
        lambda t: inner(*t),
        2,
        2,
    )
    return claim.value == inner(*tables), claim.degrees


def run(bad, mutant, honest_only=False):
    """One run of the toy batch proof. Returns (accepted, degrees). bad = 1 flips a bit
    of copy 5, bad = 2 also pushes the defect into the first value; mutant weakens one
    check. honest_only, which only toy_history.py uses, is ignored here."""
    table = make_table(bad)
    wires = list(zip(*[table.wires(i) for i in range(8)]))
    claim = Claim()
    # Step 1: r, and the weight of constraint 12 (constraint 11 has weight 1).
    point = [gf.draw() for _ in range(3)]
    linear_weights = {11: 1, 12: gf.draw()}
    claim.degrees.append(4)
    point, linear_weights = undo_products(claim, table.sums, wires, point, linear_weights, mutant)

    # Step 3: the statement wire moves into v, and the views become weights on In and Out.
    claim.value ^= mul(linear_weights.pop(8), multilinear(table.statement, point))
    weights = [0] * 96
    for u, a in linear_weights.items():
        for (slot, out, k), c in table.views[u].items():
            weights[12 * slot + 6 * out + k] ^= mul(a, c)
    folded = [
        multilinear([(table.states[2] if out else table.inputs)[i][slot][k] for i in range(8)], point)
        for slot in range(8)
        for out in (0, 1)
        for k in range(6)
    ]
    (weights, folded), slot_point = sum_rounds(claim, [weights, folded], lambda t: inner(*t), 3, 2)
    # The prover's value for the In part; its defect waits until step 5.
    input_value = inner(weights[:6], folded[:6]) ^ (claim.value ^ inner(weights, folded) if bad == 2 else 0)
    claim.value ^= input_value
    input_weights = weights[:6]

    def first_weight(i, t):
        return mul(eq(point, i), eq(slot_point, t))

    # Step 4: undo the two chi layers.
    weights = weights[6:]
    live_point = [point[2], slot_point[2]]
    digit_weights = [eq(slot_point[:2], d) for d in range(4)]
    copy_weights = [eq(point[:2], i) for i in range(4)]
    for layer in (1, 0):
        weights, live_point, digit_weights, copy_weights = undo_chi_layer(
            claim, table, layer, weights, live_point, digit_weights, copy_weights, mutant
        )

    def last_weight(i, t):
        return mul(eq(live_point, i >> 2), digit_weights[t], copy_weights[i & 3]) if t < 4 else 0

    return end_batching(claim, table.inputs, input_value, input_weights, first_weight, weights, last_weight, mutant)


def main():
    random.seed(int(sys.argv[2]))
    runs = int(sys.argv[1])
    print('honest', pass_rate(run, 30, 0, ''))
    for bad, name in ((1, 'row, pushed to the layers'), (2, 'row, pushed to the first value')):
        print('false', name, pass_rate(run, runs, bad, ''))
    for mutant in ('P', 'gamma', 'check', 'mu'):
        print('mutant', mutant, pass_rate(run, 30, 1, mutant))


if __name__ == '__main__':
    main()
