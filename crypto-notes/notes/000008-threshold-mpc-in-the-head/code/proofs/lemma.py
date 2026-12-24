"""Exhaustive check of the lemma on Rec and the bijection, on toy parameters.

For every vector of hidden indices, the script runs the signer on all values of
the hidden streams. It checks that (a) the equation of the verifier gives the
remaining coefficient from public values, and (b) the map from the hidden
streams to the masked values and free coefficients is a bijection. For form (V)
it also checks the formulas for the inverse. Two cases outside the lemma must
fail: a public key that does not fit the key, and the index vector 0 in form (V).
This tests the formulas; it is not part of a proof.
"""
import hashlib
import itertools
import random
from dataclasses import dataclass, replace
from typing import Callable

coins = random.Random(7)


# The field F_4 = F_2[xi] / (xi^2 + xi + 1), with elements 0 to 3.

def mul(a, b):
    result = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return result ^ 7 if result & 4 else result


def add(u, v):
    return [a ^ b for a, b in zip(u, v)]


def scale(c, u):
    return [mul(c, a) for a in u]


def dot(u, v):
    result = 0
    for a, b in zip(u, v):
        result ^= mul(a, b)
    return result


def hash_to_field(length, *inputs):
    return [byte & 3 for byte in hashlib.shake_128(repr(inputs).encode()).digest(length)]


# Form (T): a line through the key in each of TAU repetitions with N leaves.
# The evaluation point of leaf i is the field element i, and the mask has one entry.

N, TAU = 4, 2


@dataclass
class FormT:
    name: str
    key: list
    shares: list           # all values that the share of the key at one leaf can take
    prefix: int            # leading entries of a share that are its seed and add up to the key
    gamma_each: bool       # one batching matrix for each repetition, or one for all
    constant: Callable     # coefficient of X^0 in F(P, X), as the signer computes it from P(0)
    linear: Callable       # coefficient of X^1, likewise
    evaluate: Callable     # F(p, x), as the verifier computes it


def mirath():
    """m = n = 2, r = 1, k = 2: S has two bits and C' has one."""
    h = [[1, 0] + [coins.getrandbits(1) for _ in range(2)],
         [0, 1] + [coins.getrandbits(1) for _ in range(2)]]
    w = [coins.getrandbits(1) for _ in range(3)]

    def syndrome(e):
        return [dot(row, e) for row in h]

    y = syndrome([w[0], mul(w[0], w[2]), w[1], mul(w[1], w[2])])
    return FormT(
        "Mirath", w, list(itertools.product((0, 1), repeat=3)), 0, False,
        lambda b: syndrome([0, mul(b[0], b[2]), 0, mul(b[1], b[2])]),
        lambda b: syndrome([b[0], mul(b[0], w[2]) ^ mul(b[2], w[0]),
                            b[1], mul(b[1], w[2]) ^ mul(b[2], w[1])]),
        lambda p, x: add(syndrome([mul(x, p[0]), mul(p[0], p[2]), mul(x, p[1]), mul(p[1], p[2])]),
                         scale(mul(x, x), y)))


def ryde():
    """m = 2, r = 2, n = 3, k = 1: s' is one element of F_4 and C has two bits."""
    h = [coins.randrange(4) for _ in range(2)]
    w = [coins.randrange(4), coins.getrandbits(1), coins.getrandbits(1)]

    def syndrome(x):
        return [x[0] ^ mul(h[0], x[2]), x[1] ^ mul(h[1], x[2])]

    y = syndrome([1, w[0], w[1] ^ mul(w[0], w[2])])
    return FormT(
        "RYDE", w, list(itertools.product(range(4), (0, 1), (0, 1))), 0, False,
        lambda b: syndrome([0, 0, mul(b[0], b[2])]),
        lambda b: syndrome([0, b[0], b[1] ^ mul(w[0], b[2]) ^ mul(b[0], w[2])]),
        lambda p, x: add(syndrome([mul(x, x), mul(p[0], x), mul(x, p[1]) ^ mul(p[0], p[2])]),
                         scale(mul(x, x), y)))


def mqom(name, variables, prefix):
    """Two equations over F_4 in variables over F_2 (ComputePz and ComputePzEval)."""
    a = [[[coins.randrange(4) for _ in range(variables)] for _ in range(variables)] for _ in range(2)]
    b = [[coins.randrange(4) for _ in range(variables)] for _ in range(2)]
    w = [coins.getrandbits(1) for _ in range(variables)]

    def times(i, v):
        return [dot(row, v) for row in a[i]]

    y = [dot(add(times(i, w), b[i]), w) for i in range(2)]
    return FormT(
        name, w, list(itertools.product((0, 1), repeat=variables)), prefix, True,
        lambda x0: [dot(times(i, x0), x0) for i in range(2)],
        lambda x0: [dot(times(i, x0), w) ^ dot(add(times(i, w), b[i]), x0) for i in range(2)],
        lambda p, x: [dot(add(times(i, p), scale(x, b[i])), p) ^ mul(y[i], mul(x, x)) for i in range(2)])


def check_index_vector(form, hidden):
    """Run all hidden streams for one vector of hidden indices. Returns whether the
    equation of the verifier holds, whether the map is injective, and the number of streams."""
    leaves = [[(list(coins.choice(form.shares)), coins.randrange(4)) for _ in range(N)]
              for _ in range(TAU)]
    domains = []
    for e in range(TAU):
        seed = form.key[:form.prefix]  # the seed of the hidden leaf, fixed by the open ones
        for i in range(N):
            if i != hidden[e]:
                seed = add(seed, leaves[e][i][0][:form.prefix])
        domains.append([(list(share), mask) for share in form.shares
                        if list(share[:form.prefix]) == seed for mask in range(4)])
    images, equation_holds, count = set(), True, 0
    for streams in itertools.product(*domains):
        masked, base, mask0, mask1 = [], [], [], []
        for e in range(TAU):
            leaves[e][hidden[e]] = streams[e]
            aux, p0, u0, u1 = list(form.key), [0] * len(form.key), 0, 0
            for i, (share, mask) in enumerate(leaves[e]):
                aux, p0 = add(aux, share), add(p0, scale(i, share))
                u0, u1 = u0 ^ mul(i, mask), u1 ^ mask
            assert not any(aux[:form.prefix])
            masked.append(aux), base.append(p0), mask0.append(u0), mask1.append(u1)
        gamma = [hash_to_field(2, form.name, e, masked[e]) if form.gamma_each
                 else hash_to_field(2, form.name, masked) for e in range(TAU)]
        alpha0 = [mask0[e] ^ dot(gamma[e], form.constant(base[e])) for e in range(TAU)]
        alpha1 = [mask1[e] ^ dot(gamma[e], form.linear(base[e])) for e in range(TAU)]
        for e in range(TAU):  # Rec reads neither the key nor the hidden leaf
            point = hidden[e]
            p, u = scale(point, masked[e]), 0
            for i, (share, mask) in enumerate(leaves[e]):
                if i != point:
                    p, u = add(p, scale(point ^ i, share)), u ^ mul(point ^ i, mask)
            expected = u ^ dot(gamma[e], form.evaluate(p, point)) ^ mul(point, alpha1[e])
            equation_holds &= alpha0[e] == expected
        images.add((repr(masked), tuple(alpha1)))
        count += 1
    return equation_holds, len(images) == count, count


def report(name, results):
    assert all(equation for equation, _, _ in results), "equation"
    assert all(injective for _, injective, _ in results), "bijection"
    print(f"{name:8} {len(results)} index vectors: bijection on {results[0][2]} streams"
          " and equation of the verifier", flush=True)


def check_form_t(instance, *parameters):
    """Each index vector gets a new key and new equations."""
    results = []
    for hidden in itertools.product(range(N), repeat=TAU):
        form = instance(*parameters)
        assert form.evaluate(form.key, 1) == [0, 0]
        results.append(check_index_vector(form, hidden))
    report(form.name, results)
    false = replace(form, evaluate=lambda p, x: add(form.evaluate(p, x), [mul(x, x), 0]))
    assert not check_index_vector(false, (1, 2))[0]


# Form (V): one line commitment over K = F_4, from 2 repetitions with 2 leaves each.
# A stream has the parts check, witness and masks, in this order. Leaf i of repetition e
# has the point i xi^e. A polynomial is the list of its coefficients, constant term first.

DEGREE, CHECK_BITS, WITNESS = 3, 1, [1, 0]
MASKS_START = CHECK_BITS + len(WITNESS)
STREAM_BITS = MASKS_START + 2 * (DEGREE - 1)
MONOMIALS = [m for degree in range(DEGREE + 1)
             for m in itertools.combinations_with_replacement(range(len(WITNESS)), degree)]
INVERSE = {1: 1, 2: 3, 3: 2}


def poly_add(*polys):
    result = [0] * max(map(len, polys))
    for poly in polys:
        for k, c in enumerate(poly):
            result[k] ^= c
    return result


def poly_mul(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] ^= mul(a, b)
    return result


def poly_at(poly, x):
    result = 0
    for c in reversed(poly):
        result = mul(result, x) ^ c
    return result


def constraint(coefficients, arguments):
    """A polynomial f of degree DEGREE with f(WITNESS) = 0, applied to polynomials."""
    terms = []
    for c, monomial in zip(coefficients, MONOMIALS):
        term, at_witness = [c], c
        for j in monomial:
            term, at_witness = poly_mul(term, arguments[j]), mul(at_witness, WITNESS[j])
        terms += [term, [at_witness]]
    return poly_add(*terms)


def witness_part(line):
    return line[CHECK_BITS:MASKS_START]


def mask(line, k):
    """Mask number k: two coordinates of the last part, read as one element."""
    return line[MASKS_START + 2 * k] ^ mul(2, line[MASKS_START + 2 * k + 1])


def masking(u, v):
    """X times the sum over k of (u_k + v_k X) X^(d - 2 - k)."""
    return poly_add(*[[0] * (DEGREE - 1 - k) + [mask(u, k), mask(v, k)] for k in range(DEGREE - 1)])


def consistency_row(aux):
    """The row [I | M]."""
    return [1] + [c & 1 for c in hash_to_field(STREAM_BITS - CHECK_BITS, "M", aux)]


def sign_form_v(leaves):
    """The masked values, alpha'_base and the coefficients alpha_0 to alpha_d."""
    u = add(*leaves[0])
    aux = add(u, add(*leaves[1]))
    v = add(scale(1, leaves[0][1]), scale(2, leaves[1][1]))
    row = consistency_row(aux)
    plain, base, delta_wit = dot(row, u), dot(row, v), add(witness_part(u), WITNESS)
    f = hash_to_field(len(MONOMIALS), "f", aux, plain, base, delta_wit)
    line = [[w, slope] for w, slope in zip(WITNESS, witness_part(v))]
    return (aux, plain, delta_wit), base, poly_add(masking(u, v), constraint(f, line))


def verifier_lines(hidden, open_leaves, aux):
    """Delta_inv and q = v + Delta_inv u, without the hidden leaves."""
    delta_inv = hidden[0] ^ mul(2, hidden[1])
    q = add(add(scale(1, open_leaves[0]), scale(2, open_leaves[1])), scale(mul(2, hidden[1]), aux))
    return delta_inv, q


def rec_form_v(hidden, open_leaves, masked, free):
    """alpha'_base, f and alpha_1 from public values and alpha_2 to alpha_d."""
    aux, plain, delta_wit = masked
    delta_inv, q = verifier_lines(hidden, open_leaves, aux)
    delta = INVERSE[delta_inv]
    base = dot(consistency_row(aux), q) ^ mul(delta_inv, plain)
    f = hash_to_field(len(MONOMIALS), "f", aux, plain, base, delta_wit)
    # At X = Delta, u_k + v_k X equals Delta q_k, and witness + v X equals Delta q + Delta_wit.
    value = poly_at(masking([0] * STREAM_BITS, q), delta)
    value ^= constraint(f, [[p] for p in add(scale(delta, witness_part(q)), delta_wit)])[0]
    alpha_1 = mul(delta_inv, value ^ poly_at([0, 0] + free, delta))
    return base, f, alpha_1


def invert_form_v(hidden, open_leaves, masked, free):
    """The hidden streams from the witness, the masked values and alpha_2 to alpha_d."""
    aux, plain, delta_wit = masked
    delta_inv, q = verifier_lines(hidden, open_leaves, aux)
    _, f, _ = rec_form_v(hidden, open_leaves, masked, free)
    u_wit = add(delta_wit, WITNESS)
    v_wit = add(witness_part(q), scale(delta_inv, u_wit))
    g = constraint(f, [[w, slope] for w, slope in zip(WITNESS, v_wit)])
    # From the top: alpha_(d-k) = g_(d-k) + q_k + Delta_inv u_k + u_(k-1), with u_(-1) = 0.
    u_masks, previous = [], 0
    for k in range(DEGREE - 1):
        alpha = free[DEGREE - k - 2]
        previous = mul(INVERSE[delta_inv], alpha ^ g[DEGREE - k] ^ mask(q, k) ^ previous)
        u_masks += [previous & 1, previous >> 1]
    rest = u_wit + u_masks
    u = [plain ^ dot(consistency_row(aux)[CHECK_BITS:], rest)] + rest
    return [add(u, open_leaves[0]), add(add(u, aux), open_leaves[1])]


def check_index_vector_v(hidden):
    open_leaves = [[coins.getrandbits(1) for _ in range(STREAM_BITS)] for _ in range(2)]
    images, formulas_hold, count = set(), True, 0
    for streams in itertools.product(itertools.product((0, 1), repeat=STREAM_BITS), repeat=2):
        streams = [list(stream) for stream in streams]
        leaves = [[streams[e], open_leaves[e]] if hidden[e] == 0 else [open_leaves[e], streams[e]]
                  for e in range(2)]
        masked, base, alpha = sign_form_v(leaves)
        assert alpha[0] == 0 and len(alpha) == DEGREE + 1
        if any(hidden):
            rec_base, _, rec_alpha_1 = rec_form_v(hidden, open_leaves, masked, alpha[2:])
            formulas_hold &= (rec_base, rec_alpha_1) == (base, alpha[1])
            formulas_hold &= invert_form_v(hidden, open_leaves, masked, alpha[2:]) == streams
        images.add(repr((masked, alpha[2:])))
        count += 1
    return formulas_hold, len(images) == count, count


if __name__ == "__main__":
    for form in ((mqom, "MQOM ct", 4, 2), (mqom, "MQOM ot", 3, 0), (mirath,), (ryde,)):
        check_form_t(*form)
    report("SDitH", [check_index_vector_v(hidden) for hidden in ((0, 1), (1, 0), (1, 1))])
    # The index vector (0, 0) gives Delta_inv = 0, and sel rejects it.
    assert not check_index_vector_v((0, 0))[1]
    print("A false public key breaks the equation in form (T), and the index vector 0 the bijection in form (V).")
