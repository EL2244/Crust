"""toy_history.py RUNS SEED : the history proof of Section 7, in small.

A small copy of the inner protocol behind Theorem 4, over F = GF(256), K = GF(16)
and B = GF(4). The table has 4 lines of 4 four-bit words. Each line makes 2 Keccak
calls, the second of them idle. One coin gives all the row weights. The table has a
shifted row (a term from the next line) and a summed row (a sum over all lines plus
a public word). There is one chi layer whose b_x are merged without checks, a
ring switch driven by one coin, and monomial folds at the end.

The cheater gives each round's error as many roots as its degree (gf.lie). The
script prints pass rates for an honest prover, for four kinds of false table, and
for four mutants of the verifier, each beside the bound 1 - prod(1 - d/q).
"""

import random
import sys

import gf
from gf import CANTOR, Claim, Rejected, eq, fold, inner, inv, mul, omega, pass_rate, power, xor_sum

# theta: an element of K = GF(16) that is not in GF(4); 4-bit words are read as sums of its powers.
THETA = next(t for t in range(2, 256) if power(t, 16) == t and power(t, 4) != t)
# The element Y, the third point of the radix rounds of step 2.
Y = 2


def hat(word):
    """The word w read as w-hat = sum of w_z theta^z."""
    return xor_sum(power(THETA, z) for z in range(4) if word >> z & 1)


def eq_top(r, index):
    """eq(r, index), with r[0] on the top bit of the index."""
    return eq(r[::-1], index)


def bits_of(words):
    """The bits of 4-bit words, lowest first."""
    return [x >> z & 1 for x in words for z in range(4)]


def linear_layer(matrix, bits):
    """The linear part L of the toy Keccak round, a matrix over F_2."""
    return [xor_sum(a & b for a, b in zip(row, bits)) for row in matrix]


def chi(b):
    """chi on three lanes of 4 bits, plus the round constant on bit 0."""
    return [b[k] ^ ((b[(k + 4) % 12] ^ 1) & b[(k + 8) % 12]) ^ (k == 0) for k in range(12)]


def chi_value(lanes, weights, round_constant):
    """<U, chi(b) + RC> for folded lanes b0, b1, b2: U.b0 + U.b2 + U.b1 b2 + U.RC."""
    return (
        inner(weights, lanes[0])
        ^ inner(weights, lanes[2])
        ^ inner(weights, lanes[1], lanes[2])
        ^ inner(weights, round_constant)
    )


def claimed_sum(tables, point, value_of):
    """The sum over blocks of rows of eq(point, block) times value_of(the tables on that block)."""
    n = len(point)
    return xor_sum(
        mul(eq_top(point, block), value_of([t[block * len(t) >> n : (block + 1) * len(t) >> n] for t in tables]))
        for block in range(1 << n)
    )


def eq_rounds(claim, tables, value_of, point):
    """Eq rounds on all the bits of the row index, top bit first: they renew the point."""
    challenges = []
    for k, r_k in enumerate(point):
        rest = point[k + 1 :]

        def folded(y):
            return [fold(t, [1 ^ y, y]) for t in tables]

        y = claim.eq_round(
            claimed_sum(tables, point[k:], value_of), lambda y: claimed_sum(folded(y), rest, value_of), r_k
        )
        tables = folded(y)
        challenges.append(y)
    return tables, challenges


def run(bad, mutant, honest_only=False):
    """One run of the toy history proof. Returns (accepted, degrees).

    bad chooses the false table: 0 none, 1 an output row, 2 a shifted row,
    3 the summed row, 4 two limbs. mutant names a verifier with one term changed.
    With honest_only, the prover sends the true last value w.
    """
    matrix = [[random.getrandbits(1) for _ in range(12)] for _ in range(12)]
    words = [[random.randrange(16) for _ in range(4)] for _ in range(4)]

    # Shifted row (limb 2): w0(i) = w1(i+1), and zero after the last line.
    words[3][0] = 0
    for i in (2, 1, 0):
        words[i][0] = words[i + 1][1]

    def call_input(i, l):
        return bits_of(words[i][:3]) if l == 0 else [0] * 12

    def call_output(i, l):
        return xor_sum(mul(power(THETA, z), chi(linear_layer(matrix, call_input(i, l)))[z]) for z in range(4))

    # Output row (limb 0): word 3 holds the call's output, with a committed bit set in word 2.
    for i in range(4):
        words[i][2] |= 1
        words[i][3] = next(w for w in range(16) if hat(w) == call_output(i, 0))
    # The public word of the summed row.
    summed = xor_sum(hat(w[2]) for w in words)

    if bad in (1, 4):
        words[1][3] ^= 1
    if bad in (2, 4):
        words[1][0] ^= 1
        words[1][3] = next(w for w in range(16) if hat(w) == call_output(1, 0)) ^ (bad == 4)
    if bad == 3:
        summed ^= 1

    claim = Claim()

    # Step 1: one coin zeta weighs all rows, r_b = zeta^(2^b); reject zeta in {0, 1}.
    coin = gf.draw()
    claim.degrees.append(16)
    if coin < 2:
        raise Rejected
    row_point = [power(coin, 4), power(coin, 2), coin]
    limb_weight = 1 if mutant == 'limb' else power(coin, 8)

    def line_weight(i):
        return eq_top(row_point[:2], i) if i >= 0 else 0

    claim.value = mul(row_point[2], summed)
    rows = [(i, l) for i in range(4) for l in (0, 1)]

    tables = [
        [(words[i][2] & 1) ^ (l & words[i][2]) for i, l in rows],  # A
        [call_output(i, l) ^ (0 if l else hat(words[i][3])) for i, l in rows],  # B
        [0 if l else mul(limb_weight, hat(words[i][0])) for i, l in rows],
        # A term from the next line, counted in its own line times eq(r, i-1)/eq(r, i).
        [mul(line_weight(i - 1), inv(line_weight(i))) for i, l in rows],
        [0 if l else mul(limb_weight, hat(words[i][1])) for i, l in rows],
        # The summed term, times 1/eq(r, i).
        [inv(line_weight(i)) for i, l in rows],
        [mul(l, hat(words[i][2])) for i, l in rows],
    ]
    tables, point1 = eq_rounds(
        claim, tables, lambda x: inner(x[0], x[1]) ^ x[2][0] ^ inner(x[3], x[4]) ^ inner(x[5], x[6]), row_point
    )
    ends = [t[0] for t in tables]

    # The prover sends a and b for the folded factors; they need no check.
    defect = claim.value ^ mul(ends[0], ends[1]) ^ ends[2] ^ mul(ends[3], ends[4]) ^ mul(ends[5], ends[6])
    a, b = ends[:2]
    if defect and b:
        a ^= mul(defect, inv(b))
    gamma = 0 if mutant == 'ab' else gf.draw()
    claim.degrees.append(2)
    claim.value ^= mul(a, b) ^ mul(gamma, a) ^ mul(gamma, gamma, b)

    # Pull back: weights on the committed bits of each line, and U on the outputs of chi.
    not_idle = 1 ^ point1[2]
    bit_weights = [
        mul(c, power(THETA, z))
        for c in (
            mul(not_idle, limb_weight),
            mul(not_idle, limb_weight, ends[3]),
            mul(point1[2], ends[5]),
            mul(not_idle, gamma, gamma),
        )
        for z in range(4)
    ]
    bit_weights[8] ^= mul(not_idle, gamma)
    lane_weights = [mul(gamma, gamma, power(THETA, z)) for z in range(4)]

    # Step 2: undo the Keccak layer.
    lanes = [[x for i, l in rows for x in linear_layer(matrix, call_input(i, l))[4 * c : 4 * c + 4]] for c in range(3)]
    round_constant = [1, 0, 0, 0]
    tables, point2 = eq_rounds(
        claim,
        lanes + [[inner(bit_weights, bits_of(words[i])) for i, l in rows]],
        lambda x: chi_value(x, lane_weights, round_constant) ^ x[3][0],
        point1,
    )
    bits_term = tables.pop()[0]
    eq_z = [1]
    # Two radix rounds (2, 3) fold z.
    for _ in (0, 1):

        def folded(y):
            return (
                [fold(x, [1 ^ y, y]) for x in tables],
                fold(lane_weights, [mul(1 ^ y, inv(1 ^ Y)), mul(y, inv(Y))]),
                fold(round_constant, [1 ^ y, y]),
            )

        y = claim.interpolate(
            chi_value(tables, lane_weights, round_constant) ^ bits_term,
            lambda y: chi_value(*folded(y)) ^ bits_term,
            3,
            [1, Y, Y, Y],
            0,
        )
        tables, lane_weights, round_constant = folded(y)
        eq_z = [mul(p, q) for p in eq_z for q in (1 ^ y, y)]

    # The prover sends the folded inputs b_x of chi, with no check.
    defect = claim.value ^ chi_value(tables, lane_weights, round_constant) ^ bits_term
    if defect and lane_weights[0]:
        tables[0] = [tables[0][0] ^ mul(defect, inv(lane_weights[0]))]
    gamma = 0 if mutant == 'five' else gf.draw()
    claim.degrees.append(3)
    claim.value ^= chi_value(tables, lane_weights, round_constant) ^ xor_sum(
        mul(power(gamma, c + 1), tables[c][0]) for c in range(3)
    )
    # Pull back through L onto the input bits.
    for j in range(12):
        bit_weights[j] ^= mul(
            1 ^ point2[2], xor_sum(mul(matrix[k][j], power(gamma, k // 4 + 1), eq_z[k % 4]) for k in range(12))
        )

    # Step 3: from bits to symbols.
    tables = [
        bit_weights,
        [xor_sum(mul(eq_top(point2[:2], i), bits_of(words[i])[j]) for i in range(4)) for j in range(16)],
    ]
    sum_challenges = []
    for _ in range(4):

        def folded(y):
            return [fold(t, [1 ^ y, y]) for t in tables]

        sum_challenges.append(claim.sum_round(inner(*tables), lambda y: inner(*folded(y)), 2))
        tables = folded(sum_challenges[-1])
    point = point2[:2] + sum_challenges[:3]
    if 1 in point:
        raise Rejected
    weight_end = tables[0][0]
    if honest_only:
        value = tables[1][0]
        assert claim.value == mul(weight_end, value)
    else:
        if not weight_end:
            raise Rejected
        value = mul(claim.value, inv(weight_end))

    # Divide eq(xi, .) by prod(1 + xi_b), turning the weights into monomials.
    scale = mul(*[1 ^ u for u in point])
    monomials = [mul(eq_top(point, j), inv(scale)) for j in range(32)]
    all_bits = [bit for i in range(4) for bit in bits_of(words[i])]
    halves = [inner(monomials, all_bits[c::2]) for c in (0, 1)]
    last = sum_challenges[3]
    defect = mul(value, inv(scale)) ^ mul(1 ^ last, halves[0]) ^ mul(last, halves[1])
    shift = mul(1 ^ last, CANTOR[1]) ^ last
    if defect:
        if not shift:
            raise Rejected
        defect = mul(defect, inv(shift))
        halves = [halves[0] ^ mul(defect, CANTOR[1]), halves[1] ^ defect]

    # Ring switch with one coin: weights varsigma^(2^k).
    gamma = gf.draw()
    claim.degrees.append(2)
    switch = [gamma, 0 if mutant == 'ring' else mul(gamma, gamma)]
    claim.value = xor_sum(mul(switch[k], CANTOR[c], power(halves[c], 1 << k)) for k in (0, 1) for c in (0, 1))
    tables = [
        [mul(switch[0], u) ^ mul(switch[1], u, u) for u in monomials],
        [omega(p + 2 * q) for p, q in zip(all_bits[::2], all_bits[1::2])],
    ]
    # Two cross rounds are the folds.
    for _ in (0, 1):

        def folded(y):
            return [fold(tables[0], [y, 1]), fold(tables[1], [1, y])]

        tables = folded(claim.cross_round(inner(*tables), lambda y: inner(*folded(y))))
    return claim.value == inner(*tables), claim.degrees


def main():
    random.seed(int(sys.argv[2]))
    runs = int(sys.argv[1])
    print('honest', pass_rate(run, 100, 0, ''))
    for bad, name in ((1, 'output row'), (2, 'shifted row'), (3, 'summed row'), (4, 'two limbs')):
        print('false', name, pass_rate(run, runs, bad, ''))
    for bad, name in ((4, 'limb'), (1, 'ab'), (1, 'five'), (1, 'ring')):
        print('mutant', name, pass_rate(run, 100, bad, name))


if __name__ == '__main__':
    main()
