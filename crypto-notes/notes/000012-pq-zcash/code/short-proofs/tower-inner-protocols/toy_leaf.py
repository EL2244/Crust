"""toy_leaf.py RUNS SEED: a small copy of the wallet proof's inner protocol.

It runs steps 1 to 4 of the protocol Pi_0 of Section 4 (the wallet proofs)
over the toy fields of gf.py, F = GF(256), K = GF(16) and
B = GF(4), for the tests of Section 10. The table has two layers: layer 1 plays
the page's layer 3, with closing constraints, and layer 0 holds gates and two
check positions. There are 4 blocks of 8 four-bit words, 16 positions per layer,
glue between blocks in K[Y]/(Y^3+Y+1), one public word, pads, the ring switch of
Lemma 2, the round of b and the short vector h.

It prints how often an honest prover passes, how often a cheater passes with each
kind of false table, and how often it passes against four broken verifiers
(mutants), each beside the bound 1 - prod(1 - d/q) from the rounds' degrees.
"""

import random
import sys

import gf
from gf import (
    CANTOR,
    Claim,
    Rejected,
    coefficients,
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
    radix_public,
    xor_sum,
)

# theta generates K = GF(16) inside F, and a four-bit word w is read as
# hat(w) = sum of w_z theta^z.
THETA = next(t for t in range(2, 256) if power(t, 16) == t and power(t, 4) != t)


def word_value(W, block, j):
    """hat(w) for word j of a block, which is bits 4j to 4j+3."""
    return xor_sum(power(THETA, z) for z in range(4) if W[block][4 * j + z])


K_ELEMENTS = [t for t in range(256) if power(t, 16) == t]
BITS_OF = {xor_sum(power(THETA, z) for z in range(4) if u >> z & 1): u for u in range(16)}


def reduce_upsilon(p):
    """Reduce a polynomial of degree at most 4 modulo Upsilon = Y^3 + Y + 1."""
    p = p + [0] * (5 - len(p))
    for i in (4, 3):
        p[i - 2] ^= p[i]
        p[i - 3] ^= p[i]
    return p[:3]


def upsilon(y):
    return power(y, 3) ^ y ^ 1


# Length of the vectors p (pads), m and d of step 4.
VECTOR_LENGTH = 128


# The table and its constraints.


def random_form(layer):
    """Two of the committed bits 0..7, and at layer 1 one of the entries 0..5 of layer 0 (index 32 + p)."""
    return random.sample(range(8), 2) + ([32 + random.randrange(6)] if layer else [])


def random_coefficients():
    """A coefficient in K[Y]_<3."""
    return [random.choice(K_ELEMENTS) for _ in range(3)]


def form_value(bits, form):
    """A form is an XOR of bits."""
    return xor_sum(bits[i] for i in form)


def layer_entries(W, gates, layer, block):
    """The entries AB + C of a layer for one block. Layer 1 also reads layer 0."""
    bits = W[block] + (layer_entries(W, gates, 0, block) if layer else [])
    return [form_value(bits, a) & form_value(bits, b) ^ form_value(bits, c) for a, b, c in gates[layer]]


def glue_value(W, form):
    """A glue form in K[Y]_<3: a sum of coefficient polynomials times words hat(w)."""
    return [xor_sum(mul(f[j], word_value(W, block, w)) for block, w, f in form) for j in range(3)]


def make_table(bad):
    """A table that is a witness, then made false in the way that bad names."""
    # gates[layer][p] = (A, B, C). Layer 1's C adds the committed wire 8 + p (closing
    # constraints); layer 0's C at the check positions 6, 7 adds committed bit 10 + p.
    gates = [
        [
            (random_form(l), random_form(l), random_form(l) + ([8 + p] if l else [10 + p] if p > 5 else []))
            for p in range(8)
        ]
        for l in (0, 1)
    ]
    W = [[random.getrandbits(1) for _ in range(32)] for _ in range(4)]
    # Make the check constraints and the closing constraints hold.
    for block in range(4):
        for p in (6, 7):
            W[block][10 + p] ^= layer_entries(W, gates, 0, block)[p]
        for p in range(8):
            W[block][8 + p] ^= layer_entries(W, gates, 1, block)[p]
    # Glue of block I: A_0 B_0 + C_0 + A_1 B_1 = 0 modulo Upsilon, where A and B read
    # words 0 and 1 of random blocks and C_0 reads words 5, 6, 7 of block I.
    glue = {}
    for block in range(4):
        for i in (0, 1):
            factors = [[(random.randrange(4), k, random_coefficients())] for k in (0, 1)]
            constant = [(block, 5 + j, [int(j == u) for u in range(3)]) for j in range(3)] if i == 0 else []
            glue[block, i] = factors + [constant]
    for block in range(4):
        products = [poly_mul(glue_value(W, glue[block, i][0]), glue_value(W, glue[block, i][1])) for i in (0, 1)]
        remainder = reduce_upsilon([u ^ w for u, w in zip(*products)])
        for j in range(3):
            W[block][20 + 4 * j : 24 + 4 * j] = [BITS_OF[remainder[j]] >> z & 1 for z in range(4)]
    # The statement: word 0 of block 0 equals a public word.
    public = word_value(W, 0, 0)
    if bad in (1, 5):
        W[2][8] ^= 1  # a closing constraint
    if bad == 2:
        W[1][16] ^= 1  # a check constraint of layer 0
    if bad in (3, 5):
        W[2][20] ^= 1  # a glue constraint
    if bad == 4:
        public ^= 1  # the statement
    return gates, W, glue, public


def layer_tables(W, gates, glue, layer, eta):
    """The tables of A, B and C, each 4 blocks by 16 positions: the gates at 0..7,
    the glue terms evaluated at Y = eta at 8, 9 (layer 1 only), and zeros."""
    tables = []
    for kind in range(3):
        table = []
        for block in range(4):
            bits = W[block] + (layer_entries(W, gates, 0, block) if layer else [])
            row = [form_value(bits, gates[layer][p][kind]) for p in range(8)]
            row += [poly_eval(glue_value(W, glue[block, i][kind]), eta) if layer else 0 for i in (0, 1)]
            table.append(row + [0] * 6)
        tables.append(table)
    return tables


def fold_blocks(table, y):
    """Fold a table over its block index I by eq(y, I)."""
    return [xor_sum(mul(eq(y, I), table[I][p]) for I in range(4)) for p in range(len(table[0]))]


def fold_digit(m, y, public, table):
    """Fold the top digit of a radix round: the public table by L_j/a_j, the other by L_j."""
    return fold(public, radix_public(m, y)), fold(table, lagrange_at(m, y))


def radix_fold(claim, public, table, digits):
    """Radix rounds (m, 2) on the inner product of two tables, one for each m in digits.
    Returns the folded tables and the weights of the folded indices."""
    weights = [1]
    for m in digits:
        y = claim.radix_round(inner(public, table), lambda y: inner(*fold_digit(m, y, public, table)), m, 2)
        public, table = fold_digit(m, y, public, table)
        weights = [mul(a, b) for a in weights for b in lagrange_at(m, y)]
    return public, table, weights


def fold_positions(y, U, A, B, C):
    """Fold the top digit of a position for a radix round (4, 3)."""
    return (fold(U, radix_public(4, y)), *[fold(t, lagrange_at(4, y)) for t in (A, B, C)])


# The steps of Pi_0.


def weigh_constraints(claim, gates, W, glue, mutant):
    """Step 1: weigh layer 1 and the glue, and send the quotient of Sigma(Y) by Upsilon."""
    r = [gf.draw(), gf.draw()]
    vartheta = gf.draw()
    glue_weight = 1 if mutant == 'nu' else gf.draw()
    claim.degrees.append(3)
    # U_3(p) = vartheta^(p_1) x^(p_0) on the gates, and vartheta' on both glue terms.
    U = [mul(power(vartheta, p // 4), 1 << p % 4) for p in range(8)] + [glue_weight] * 2 + [0] * 6

    def sigma_at(y):
        A, B, C = layer_tables(W, gates, glue, 1, y)
        return xor_sum(mul(eq(r, I), U[p], mul(A[I][p], B[I][p]) ^ C[I][p]) for I in range(4) for p in range(16))

    sigma = coefficients(sigma_at, 4)
    quotient = [sigma[3], sigma[4]]
    if any(reduce_upsilon(sigma)):
        # The cheater fits the quotient at two values of eta.
        a, b = random.sample([t for t in range(256) if upsilon(t)], 2)
        u, w = [mul(poly_eval(sigma, t), inv(upsilon(t))) for t in (a, b)]
        quotient[1] = mul(u ^ w, inv(a ^ b))
        quotient[0] = u ^ mul(a, quotient[1])
    sent = [claim.send(c) for c in quotient]
    eta = gf.draw()
    claim.degrees.append(4)
    # v = Upsilon(eta) (Q_0 + eta Q_1)
    claim.add(upsilon(eta), sent[0])
    claim.add(mul(eta, upsilon(eta)), sent[1])
    return r, U, eta


def descend_layer(claim, layer, table, eta, r, U, u, glue_weights, mutant):
    """Step 2 for one layer: an eq round on two bits, two radix rounds (4, 3), then (P)
    and the pull-back. Returns the new r, the weights on the next layer, and the
    glue and statement weights G(I, j) / eq(r, I) once they are set at layer 1.
    The weights u on the committed bits are updated in place."""
    gates, W, glue, public = table
    A, B, C = layer_tables(W, gates, glue, layer, eta)
    words = [[word_value(W, I, j) for j in range(8)] for I in range(4)]

    def value(y):
        total = (
            inner(U, fold_blocks(A, y), fold_blocks(B, y)) ^ inner(U, fold_blocks(C, y)) ^ inner(u, fold_blocks(W, y))
        )
        return total ^ (inner(fold_blocks(glue_weights, y), fold_blocks(words, y)) if glue_weights else 0)

    # Eq rounds on both bits of I at once [4]: g[j][i] is the coefficient of Y_0^i Y_1^j.
    old = xor_sum(mul(eq(r, I), value([I & 1, I >> 1])) for I in range(4))

    def coefficient_in_second(j):
        return lambda a: coefficients(lambda b: value([a, b]), 2)[j]

    g = [coefficients(coefficient_in_second(j), 2) for j in range(3)]

    def functional(i, j):
        return mul(r[0] if i else 1, r[1] if j else 1)

    assert xor_sum(mul(g[j][i], functional(i, j)) for i in range(3) for j in range(3)) == old
    defect = claim.read() ^ old
    if defect:
        lie_0, lie_1 = gf.lie(2, [1, r[0], r[0]], defect), gf.lie(2, [1, r[1], r[1]], 1)
    else:
        lie_0, lie_1 = [0] * 3, [0] * 3
    sent = {(i, j): claim.send(g[j][i] ^ mul(lie_0[i], lie_1[j])) for j in range(3) for i in range(3) if i + j}
    y = [gf.draw(), gf.draw()]
    claim.degrees.append(4)
    for (i, j), c in sent.items():
        claim.add(mul(power(y[0], i), power(y[1], j)) ^ functional(i, j), c)
    r = y
    A, B, C = fold_blocks(A, r), fold_blocks(B, r), fold_blocks(C, r)
    if glue_weights:
        # The glue and statement term joins u, since hat(w) is linear in the bits.
        for j, c in enumerate(fold_blocks(glue_weights, r)):
            for z in range(4):
                u[4 * j + z] ^= mul(c, power(THETA, z))

    # A pad sits in the folded A at position 15, where U, B and C vanish. It is the
    # pad that a will use, after the 18 coefficients of the two radix rounds.
    linear = inner(u, fold_blocks(W, r))
    pad_index = claim.next_pad + 18
    A[15] = claim.pads[pad_index]
    E = [1]
    folded_U = U

    def combined(U_, A_, B_, C_):
        return inner(U_, A_, B_) ^ inner(U_, C_) ^ linear

    for _ in (0, 1):
        y = claim.radix_round(
            combined(folded_U, A, B, C), lambda y: combined(*fold_positions(y, folded_U, A, B, C)), 4, 3
        )
        folded_U, A, B, C = fold_positions(y, folded_U, A, B, C)
        E = [mul(a, b) for a in E for b in lagrange_at(4, y)]

    # Move (P): the prover sends a for the folded A, and cheats if the claim is false.
    a = A[0] ^ (1 if claim.read() != combined(folded_U, A, B, C) else 0)
    gamma = [gf.draw() for _ in range(3)]
    claim.degrees.append(1)
    claim.next_pad += 1
    if mutant == 'c1':
        gamma[1] = 0
    if mutant == 'c2':
        gamma[2] = 0
    claim.value ^= mul(gamma[0], a)
    claim.weights[pad_index] = mul(gamma[0], E[15])
    # The claim is linear in A, B, C: pull it back to the bits and to the next layer.
    form_weights = [gamma[0], mul(folded_U[0], a), folded_U[0]]
    next_U = [0] * 16
    for p in range(8):
        for kind in range(3):
            for i in gates[layer][p][kind]:
                if i < 32:
                    u[i] ^= mul(form_weights[kind], E[p])
                else:
                    next_U[i - 32] ^= mul(form_weights[kind], E[p])
    if layer:
        # The check constraints of layer 0 join with gamma_1 E(p).
        for p in (6, 7):
            next_U[p] ^= mul(gamma[1], E[p])
        if any(t < 2 for t in r):
            raise Rejected
        # The statement, with gamma_2, and the glue enter as G(I, j) / eq(r, I).
        glue_weights = [[0] * 8 for _ in range(4)]
        glue_weights[0][0] = mul(gamma[2], inv(eq(r, 0)))
        claim.value ^= mul(gamma[2], public)
        for (I, i), forms in glue.items():
            for kind in range(3):
                for block, w, f in forms[kind]:
                    glue_weights[block][w] ^= mul(
                        form_weights[kind], E[8 + i], eq(r, I), poly_eval(f, eta), inv(eq(r, block))
                    )
    return r, next_U, glue_weights


def bits_to_symbols(claim, W, masks, r, u, mutant):
    """Step 3: fold the symbols, send the bits s_c, ring-switch by Lemma 2, fold again."""
    # Twenty symbols in B per block: sixteen from the bits, a mask for even blocks, zeros.
    symbols = [
        [omega(W[I][2 * a] + 2 * W[I][2 * a + 1]) for a in range(16)] + [0 if I & 1 else masks[I // 2]] + [0] * 3
        for I in range(4)
    ]
    bits_of_symbol = {omega(t): t for t in range(4)}
    folded_bits = [
        xor_sum(mul(eq(r, I), bits_of_symbol[symbols[I][a]] >> c & 1) for I in range(4))
        for a in range(20)
        for c in (0, 1)
    ]
    u = u + [0] * 8
    u, folded_bits, symbol_weights = radix_fold(claim, u, folded_bits, (5, 4))
    defect = claim.read() ^ inner(u, folded_bits)
    deltas = [0, 0]
    slope = u[1] ^ mul(u[0], CANTOR[1])
    if defect and slope:
        # The cheater kills e and the first conjugate, but not the second.
        t = mul(defect, inv(slope))
        deltas = [mul(t, CANTOR[1]), t]
    sent = [a ^ b for a, b in zip(folded_bits, deltas)]
    gamma = [gf.draw(), gf.draw(), gf.draw()]
    varsigma = [mul(gamma[0], gamma[2]), 0 if mutant == 'ring' else mul(gamma[1], gamma[2])]
    claim.degrees.append(2)
    claim.value ^= inner(u, sent) ^ xor_sum(
        mul(varsigma[j], CANTOR[c], power(sent[c], 1 << j)) for j in (0, 1) for c in (0, 1)
    )
    # The claim on the symbols, indexed by 2a + j, folded over a and then over iota.
    u, _, symbol_fold = radix_fold(
        claim,
        [mul(varsigma[j], power(symbol_weights[a], 1 << j)) for a in range(20) for j in (0, 1)],
        [xor_sum(mul(power(eq(r, I), 1 << j), symbols[I][a]) for I in range(4)) for a in range(20) for j in (0, 1)],
        (5, 4),
    )
    u, _, low_fold = radix_fold(
        claim,
        [mul(u[j], power(eq(r[:1], i), 1 << j)) for i in (0, 1) for j in (0, 1)],
        [
            xor_sum(mul(power(eq(r[1:], c), 1 << j), inner(symbol_fold, symbols[2 * c + i])) for c in (0, 1))
            for i in (0, 1)
            for j in (0, 1)
        ],
        (2,),
    )
    return u, symbol_fold, low_fold, symbols


def short_vector(claim, r, u, symbol_fold, low_fold, symbols, pad_vector, mask_vector):
    """Step 4: merge <alpha, d> + <lambda, p> by the round of b, fold n mod 4, check h."""
    alpha = [0] * VECTOR_LENGTH
    d = [gf.draw() for _ in range(VECTOR_LENGTH)]
    pad_weights = [0] * VECTOR_LENGTH
    for c in (0, 1):
        alpha[4 + c] = xor_sum(mul(u[j], power(eq(r[1:], c), 1 << j)) for j in (0, 1))
        d[4 + c] = xor_sum(mul(low_fold[i], inner(symbol_fold, symbols[2 * c + i])) for i in (0, 1))
    # The pads are the entries of p from 5 on.
    for i, c in claim.weights.items():
        pad_weights[5 + i] = c
    claim.weights = {}
    claim.padding = False

    def line(y):
        """(lambda + y alpha, d + y p + y^2 m)."""
        return (
            [a ^ mul(y, b) for a, b in zip(pad_weights, alpha)],
            [a ^ mul(y, b) ^ mul(y, y, c) for a, b, c in zip(d, pad_vector, mask_vector)],
        )

    b = claim.interpolate(
        inner(alpha, d) ^ inner(pad_weights, pad_vector), lambda y: inner(*line(y)), 3, [0, 1, 0, 0], 1
    )

    def by_residue(vector):
        """Reorder so that the top digit is n mod 4."""
        return [vector[4 * a + j] for j in range(4) for a in range(VECTOR_LENGTH // 4)]

    u, h, _ = radix_fold(claim, *map(by_residue, line(b)), (4,))
    return claim.value == inner(u, h)


def run(bad, mutant, honest_only=False):
    """One run of the toy. Returns (accepted, degrees of the rounds).

    bad names the false table (0 for a witness), and mutant a broken verifier
    ('' for none). honest_only, which only toy_history.py uses, is ignored here.
    """
    table = make_table(bad)
    gates, W, glue, public = table
    pad_vector = [gf.draw() for _ in range(VECTOR_LENGTH)]
    mask_vector = [gf.draw() for _ in range(VECTOR_LENGTH)]
    claim = Claim(pad_vector[5:])
    masks = [omega(random.randrange(4)) for _ in range(2)]
    r, U, eta = weigh_constraints(claim, gates, W, glue, mutant)
    u = [0] * 32
    glue_weights = None
    for layer in (1, 0):
        r, U, glue_weights = descend_layer(claim, layer, table, eta, r, U, u, glue_weights, mutant)
    u, symbol_fold, low_fold, symbols = bits_to_symbols(claim, W, masks, r, u, mutant)
    accepted = short_vector(claim, r, u, symbol_fold, low_fold, symbols, pad_vector, mask_vector)
    return accepted, claim.degrees


def main():
    random.seed(int(sys.argv[2]))
    runs = int(sys.argv[1])
    print('honest', pass_rate(run, 60, 0, ''))
    for bad, name in ((1, 'closing row'), (2, 'check row'), (3, 'glue'), (4, 'public'), (5, 'bit and glue')):
        print('false', name, pass_rate(run, runs, bad, ''))
    for bad, name in ((2, 'c1'), (4, 'c2'), (5, 'nu'), (1, 'ring')):
        print('mutant', name, pass_rate(run, 60, bad, name))


if __name__ == '__main__':
    main()
