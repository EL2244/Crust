"""toy_top.py RUNS SEED: the block proof of Section 6, in small.

A small copy of the inner protocol behind Theorem 3 (the block proof). It is one of
the toys that Section 10 ("Tests") runs over GF(256) against a cheater.

The toy has:
- 2 copies, each holding one even item (V) and one odd item (S);
- two layers of the circuit of Lemma 4, over 4 blocks of 4 positions;
- a list of 2 statements and a table of 4 anchors;
- pads with product rows, that is triples pi, pi', pi'' with pi pi' + pi'' = 0;
- residuals, and one merge of the program constraints with them (step 4);
- a row P of pads.

End batching (step 5) has no sum rounds here (see toy_batch.py). One sum round
plays the eighth fold.

The script prints pass rates for an honest prover, for the cheater of gf.Claim on
nine kinds of false table, and for seven mutated protocols. Each rate is printed
beside the bound 1 - prod(1 - d/q) taken from the degrees of the rounds.
"""

import random
import sys

import gf
from gf import Claim, coefficients, eq, fold, inner, inv, mul, pass_rate, poly_eval, power, xor_sum

BLOCKS = 4  # blocks of the table, each with room for one call
POSITIONS = 4  # positions of a layer in one block
FIRST_FREE_PAD = 26  # entries 8..25 of D are the six product triples
P_PADS = 1000  # pad i of the row P has the key 1000 + i

FALSE_TABLES = [
    'closing row',
    'output row',
    'program row',
    'pad product and list',
    'list',
    'anchor',
    'list, unequal pads',
    'all closing rows and pad product',
    'types swapped',
]
MUTANTS = [(8, 'prod'), (9, 'gamma'), (10, 'not a bit'), (2, 'alpha'), (6, 'y'), (5, 'res'), (1, 'repad')]


def eq_top(r, index):
    """eq(r, index), with the first coin on the top bit of the index."""
    return eq(r[::-1], index)


def multilinear(table, r):
    """The multilinear extension of a table at the point r."""
    return xor_sum(mul(eq_top(r, i), u) for i, u in enumerate(table))


def pack(pair, delta):
    """A star packs a pair: s* = s_0 + delta s_1."""
    return pair[0] ^ mul(delta, pair[1])


def fold_top_bit(tables, t):
    return [fold(x, [1 ^ t, t]) for x in tables]


def eq_weighted(value, tables, r):
    """The sum over positions p of eq(r, p) times value of the tables' entries at p."""
    return xor_sum(mul(eq_top(r, p), value([[x[p]] for x in tables])) for p in range(len(tables[0])))


# The circuit of Lemma 4, in small.
# A block's 11 committed bits are:
#   0-5   inputs,
#   6-9   the committed wires of plane 0,
#   10    an output bit.
# Layer 1 also reads the 4 gates of layer 0 as wires 11-14.
# Layer 0 holds gates, and at position 3 it holds an output constraint.
# Layer 1 holds the closing constraints, each a gate plus its committed wire.


def draw_form(layer_number):
    """An XOR of two inputs, and in layer 1 also of one uncommitted wire 11..13."""
    return random.sample(range(6), 2) + ([11 + random.randrange(3)] if layer_number else [])


def draw_gates():
    """gates[l][p] = (forms A, B, C) of position p of layer l."""
    gates = []
    for l in (0, 1):
        layer_gates = []
        for p in range(POSITIONS):
            form_a = draw_form(l)
            form_b = draw_form(l)
            form_c = draw_form(l)
            if l:
                form_c = form_c + [6 + p]
            elif p == 3:
                form_c = form_c + [10]
            layer_gates.append((form_a, form_b, form_c))
        gates.append(layer_gates)
    return gates


def xor_of(wires, form):
    return xor_sum(wires[i] for i in form)


def block_wires(gates, bits, l, block):
    return bits[block] + (layer_entries(gates, bits, 0, block) if l else [])


def layer_entries(gates, bits, l, block):
    """The entries AB + C of layer l in one block."""
    wires = block_wires(gates, bits, l, block)
    return [(xor_of(wires, a) & xor_of(wires, b)) ^ xor_of(wires, c) for a, b, c in gates[l]]


def form_table(gates, bits, l, k):
    """Form k (A, B or C) of layer l, indexed by (block, position)."""
    return [
        xor_of(block_wires(gates, bits, l, block), gates[l][p][k]) for block in range(BLOCKS) for p in range(POSITIONS)
    ]


def draw_bits(gates, bad):
    """Random inputs, with the output and committed wires set so that all constraints
    hold (or all closing constraints fail, for false table 8)."""
    bits = [[random.getrandbits(1) for _ in range(11)] for _ in range(BLOCKS)]
    for block in range(BLOCKS):
        bits[block][10] ^= layer_entries(gates, bits, 0, block)[3]
        for p in range(POSITIONS):
            bits[block][6 + p] ^= layer_entries(gates, bits, 1, block)[p] ^ (bad == 8)
    return bits


def nonzero_pair():
    return [gf.draw() or 1, gf.draw()]


def program_slots(chosen, statements, item_anchors, d_forms, mutant):
    """The forms A, B, C of the 128 slots of each copy.

    Slots 0-3 give b_i (s_i, a_i) for the copy's even item, and slots 4-5 give b_i s_i
    for its odd item. Slots 8 and 9 form one program constraint. Slots 10-15 hold the
    six pad triples, which the mutant 'prod' leaves out.
    """
    form_a, form_b, form_c = [[0] * 256 for _ in range(3)]
    for k in (0, 1):
        base = 128 * k
        for p in range(6):
            item = 2 * k + p // 4
            form_a[base + p] = chosen[item]
            form_b[base + p] = (statements[item] + item_anchors[item])[p % 4]
        for p in (8, 9):
            form_a[base + p], form_b[base + p] = gf.draw(), gf.draw()
            form_c[base + 8] ^= mul(form_a[base + p], form_b[base + p])
        for t in range(6):
            triple = d_forms[k][8 + 3 * t : 11 + 3 * t] if mutant != 'prod' else (0, 0, 0)
            form_a[base + 10 + t], form_b[base + 10 + t], form_c[base + 10 + t] = triple
    return form_a, form_b, form_c


class Session:
    """The claim being followed, the residuals set aside, and the product triples used."""

    def __init__(self, pads, mutant):
        self.claim = Claim(pads)
        self.claim.next_pad = FIRST_FREE_PAD
        self.mutant = mutant
        self.residuals = []
        self.triples_used = 0

    def set_aside(self):
        """Set the current claim aside, as (value, pad weights), and start from zero."""
        saved = (self.claim.value, self.claim.weights)
        self.claim.value = 0
        self.claim.weights = {}
        return saved

    def restore(self, saved, k=1):
        """Add k times a claim that was set aside."""
        value, weights = saved
        self.claim.value ^= mul(k, value)
        for i, c in weights.items():
            self.claim.weights[i] = self.claim.weights.get(i, 0) ^ mul(k, c)

    def passing_value(self, true_value, k):
        """The value that passes the check v = k * value, or the true value if k = 0."""
        return mul(self.claim.read(), inv(k)) if k else true_value

    def send_product(self, a, b):
        """Send two factors under a fresh triple, and add their product to the claim.

        The product is read as a b + a pi' + b pi + pi'' (Section 6).
        """
        t = 8 + 3 * self.triples_used
        self.triples_used += 1
        pads = self.claim.pads
        a ^= pads[t]
        b ^= pads[t + 1]
        self.claim.add(a, (b, t + 1))
        self.claim.add(b, (0, t))
        self.claim.add(1, (0, t + 2))
        return (a, t), (b, t + 1)

    def frozen_eq_round(self, next_value, r):
        """Mutant 'prod': an eq round in which the prover keeps its defect.

        The round is not recorded among the degrees.
        """
        h = coefficients(next_value, 2)
        t = gf.draw()
        self.claim.add(r ^ t, self.claim.send(h[1]))
        self.claim.add(r ^ mul(t, t), self.claim.send(h[2]))
        return t

    def rounds(self, tables, value, point, degree=2):
        """Run one round on the top bit of the tables' index for each entry of point.

        An entry of None gives a sum round of the given degree. Any other entry gives
        an eq round at that entry.
        Returns the folded tables (as values once each has one entry) and the
        challenges.
        """
        challenges = []
        for i, r in enumerate(point):
            if r is None:
                t = self.claim.sum_round(value(tables), lambda t: value(fold_top_bit(tables, t)), degree)
            else:

                def next_value(t):
                    return eq_weighted(value, fold_top_bit(tables, t), point[i + 1 :])

                if self.mutant == 'prod':
                    t = self.frozen_eq_round(next_value, r)
                else:
                    t = self.claim.eq_round(eq_weighted(value, tables, point[i:]), next_value, r)
            tables = fold_top_bit(tables, t)
            challenges.append(t)
        if len(tables[0]) == 1:
            tables = [x[0] for x in tables]
        return tables, challenges

    def product_tree(self, leaves, point):
        """Product layers, from the level with 2 << len(point) entries down to the leaves.

        Returns the final point.
        """
        levels = [leaves]
        while len(levels[0]) > 2 << len(point):
            levels.insert(0, [mul(u, w) for u, w in zip(levels[0][::2], levels[0][1::2])])
        for level in levels:
            (a, b), point = self.rounds([level[::2], level[1::2]], lambda x: inner(*x), point)
            if self.claim.read() != mul(a, b):
                b = gf.draw() or 1
                a = self.passing_value(a, b)
            sent_a, sent_b = self.send_product(a, b)
            self.residuals.append(self.set_aside())  # the check v = ab
            x = gf.draw()
            self.claim.degrees.append(1)
            self.claim.add(1 ^ x, sent_a)
            self.claim.add(x, sent_b)
            point = point + [x]
        return point


def descend_layers(session, gates, bits):
    """Step 1: from a random point of the closing layer down to the committed bits.

    Returns the claims v_3 and v_2 set aside on W, and their true values.
    """
    claim = session.claim
    point = [gf.draw() for _ in range(4)]
    claim.degrees.append(4)
    set_aside, true_values = [], []
    for l in (1, 0):
        # (a) eq rounds, then a, b, a' for the folded A, B, C, and alpha
        tables = [form_table(gates, bits, l, k) for k in range(3)]
        (a, b, c), y = session.rounds(tables, lambda x: inner(x[0], x[1]) ^ xor_sum(x[2]), point)
        lying = claim.read() != mul(a, b) ^ c and session.mutant != 'prod'
        sent_a, sent_b = session.send_product(a ^ (gf.draw() if lying else 0), b ^ (gf.draw() if lying else 0))
        sent_c = claim.send(claim.read())
        claim.add(1, sent_c)
        session.residuals.append(session.set_aside())  # the check v = ab + a'
        alpha = gf.draw()
        claim.degrees.append(3)
        claim.add(1, sent_c)
        claim.add(alpha, sent_a)
        claim.add(mul(alpha, alpha), sent_b)
        # (b) pull back to the wires
        weights = [0] * 15
        for p in range(POSITIONS):
            position_weight = eq_top(y[2:], p)
            for k in range(3):
                for i in gates[l][p][k]:
                    weights[i] ^= mul([alpha, mul(alpha, alpha), 1][k], position_weight)
        true_values.append(xor_sum(mul(weights[i], multilinear([w[i] for w in bits], y[:2])) for i in range(11)))
        if l:
            # the output constraint of layer 0 rides with alpha^3
            weights[14] ^= 0 if session.mutant == 'alpha' else mul(alpha, alpha, alpha, eq_top(y[2:], 3))
            # (c) the prover sends the term on layer 0, and sum rounds reach it
            second = claim.send(claim.read() ^ true_values[0])
            claim.add(1, second)
            set_aside.append(session.set_aside())  # (d) the claim on W
            claim.add(1, second)
            layer_below = [
                multilinear([layer_entries(gates, bits, 0, block)[p] for block in range(BLOCKS)], y[:2])
                for p in range(POSITIONS)
            ]
            (weight, entry), q = session.rounds([weights[11:], layer_below], lambda x: inner(*x), [None] * 2)
            sent = claim.send(session.passing_value(entry, weight))
            claim.add(weight, sent)
            session.residuals.append(session.set_aside())  # the check v = U'(rho'') v'
            claim.add(1, sent)
            point = y[:2] + q
        else:
            set_aside.append(session.set_aside())
    return set_aside, true_values


def compare_list(session, chosen, statements, public_list):
    """Step 2: a tree of products compares the chosen items with the list.

    Returns delta, the point c and the claim v_F.
    """
    claim = session.claim
    gamma0, delta = gf.draw(), gf.draw()
    gamma1 = gamma0 if session.mutant == 'gamma' else gf.draw()
    claim.degrees.append(4)
    claim.value = mul(gamma0, gamma1, gamma0 ^ pack(public_list[0], delta), gamma1 ^ pack(public_list[1], delta))
    gammas = [gamma0, gamma1]
    leaves = [gammas[i & 1] ^ mul(chosen[i], pack(statements[i], delta)) for i in range(4)]
    point = session.product_tree(leaves, [])
    claim.value ^= gamma0 ^ mul(point[1], gamma0 ^ gamma1)  # move the constants
    return delta, point, session.set_aside()


def lookup_anchors(session, chosen, anchor_index, anchors, item_anchors, d_forms, delta, point):
    """Step 3: one value y claims both sum eq(c,i) b_i a_i* and <T*, M>.

    Returns the claims v_y and v_I, and the point of the second tree.
    """
    claim = session.claim
    counts = [xor_sum(mul(eq_top(point, i), chosen[i]) for i in (0, 2) if anchor_index[i] == j) for j in range(4)]
    packed_table = [pack(u, delta) for u in anchors]
    if session.mutant == 'y':
        y_value = inner(packed_table, counts)
    else:
        y_value = multilinear([mul(chosen[i], pack(item_anchors[i], delta)) for i in range(4)], point)
    sent = claim.send(y_value)
    claim.add(1, sent)
    v_y = session.set_aside()
    claim.add(1, sent)
    (table_value, count_value), rho = session.rounds([packed_table, counts], lambda x: inner(*x), [None] * 2)
    sent = claim.send(session.passing_value(count_value, table_value))
    claim.add(table_value, sent)
    session.residuals.append(session.set_aside())  # the check v = T*(rho) w
    claim.add(1, sent)
    eta = [1 ^ rho[0], 1 ^ rho[1], 1, 0]
    leaves = [eta[t] ^ d_forms[i // 2][4 * (i & 1) + t] for i in range(4) for t in range(4)]
    tree_point = session.product_tree(leaves, point)
    claim.value ^= multilinear(eta, tree_point[2:])  # move the constants
    v_i = session.set_aside()
    claim.next_pad = P_PADS  # from now on the pads come from P
    return v_y, v_i, tree_point


def resend_claims(session, set_aside, true_values):
    """Step 4: send v_2, v_3 again under pads from P; the differences are residuals."""
    claim = session.claim
    for k in (0, 1):
        session.restore(set_aside[k])
        sent = claim.send(true_values[k] if session.mutant == 'repad' else claim.read())
        claim.add(1, sent)
        residual = session.set_aside()
        session.residuals.append(residual if session.mutant != 'repad' else (0, {}))
        claim.add(1, sent)
        set_aside[k] = session.set_aside()


def prove_program(session, claims, point, tree_point, delta, slots, d_forms):
    """Step 4: merge the program constraints with all residuals and prove them.

    Returns the true value of the claim that merges the four folded forms.
    """
    claim = session.claim
    form_a, form_b, form_c = slots
    session.residuals += claims  # v_F, v_y, v_I
    theta = [gf.draw() for _ in range(7)]
    r = [gf.draw()]
    tau = gf.draw()
    count = len(session.residuals)
    claim.degrees.append(1 + count)
    tau_powers = [power(tau, i + 1) for i in range(count)]
    if session.mutant == 'y':
        tau_powers[-2] = 0
    for residual, k in zip(session.residuals, tau_powers):
        session.restore(residual, k)
    copy_pad_weights = {i: claim.weights.pop(i) for i in list(claim.weights) if i < P_PADS}
    session.residuals = []
    # Omega: the program constraints are {8, 9} and each of 10..15.
    omega_weights = (
        [0] * 8 + [eq_top(theta, 8) ^ eq_top(theta, 9)] * 2 + [eq_top(theta, p) for p in range(10, 16)] + [0] * 112
    )
    xi = [
        mul(eq_top(r, k), omega_weights[p])
        ^ (mul(eq_top(point, 2 * k + p // 4), tau_powers[-3 + p % 4 // 2], delta if p & 1 else 1) if p < 8 else 0)
        for k in (0, 1)
        for p in range(128)
    ]
    xi_d = [
        mul(eq_top(r, k), copy_pad_weights.get(p, 0))
        ^ (mul(tau_powers[-1], eq_top(tree_point, 8 * k + p)) if p < 8 else 0)
        for k in (0, 1)
        for p in range(128)
    ]
    (xi_folded, a, b, c, xi_d_folded, d), _ = session.rounds(
        [xi, form_a, form_b, form_c, xi_d, d_forms[0] + d_forms[1]],
        lambda x: inner(x[0], x[1], x[2]) ^ inner(x[0], x[3]) ^ inner(x[4], x[5]),
        [None] * 8,
        3,
    )
    # a and b in the clear, a'' and a' under pads
    claim.value ^= mul(xi_folded, a, b)
    sent_d = claim.send(d)
    claim.add(xi_d_folded, sent_d)
    sent_c = claim.send(c if session.mutant == 'res' else session.passing_value(c, xi_folded))
    claim.add(xi_folded, sent_c)
    session.residuals.append(session.set_aside())
    sigma = [gf.draw(), gf.draw()]
    claim.degrees.append(2)
    for i, sent in enumerate([(a, None), (b, None), sent_c, sent_d]):
        claim.add(eq_top(sigma, i), sent)
    return multilinear([a, b, c, d], sigma)


def end_batching(session, merged_value, set_aside, true_values, row_p):
    """Step 5 with no rounds before the folds.

    Claim 1 is a mask. mu merges the claims and mu' merges the values a_k. tau' adds
    the last three residuals. One sum round is the eighth fold.
    Returns (accepted, degrees).
    """
    claim = session.claim
    values = [merged_value, gf.draw()] + true_values
    mu = gf.draw()
    claim.degrees.append(3)
    session.restore(set_aside[0], power(mu, 2))
    session.restore(set_aside[1], power(mu, 3))
    weights = [1, 0, power(mu, 2), power(mu, 3)]
    defect = claim.read() ^ inner(weights, values)
    errors = gf.lie(3, weights, defect) if defect else [0] * 4
    sent = [claim.send(u ^ w) for u, w in zip(values, errors)]
    for k, s in zip(weights, sent):
        claim.add(k, s)
    session.residuals.append(session.set_aside())
    mu_prime = gf.draw()
    claim.degrees.append(3)
    for i, s in enumerate(sent):
        claim.add(power(mu_prime, i), s)
    merged = claim.read()
    claim.value ^= merged
    session.residuals.append(session.set_aside())
    claim.value = merged
    tau_prime = 0 if session.mutant == 'res' else gf.draw()
    claim.degrees.append(3)
    for i, residual in enumerate(session.residuals):
        session.restore(residual, power(tau_prime, i + 1))
    # the pads become a form on P, in the second half of the last variable
    fold_weights = [1] + [0] * 63 + [claim.weights.get(P_PADS + i, 0) for i in range(64)]
    claim.weights = {}
    claim.padding = False
    table = [poly_eval(values, mu_prime)] + [gf.draw() for _ in range(63)] + row_p
    folded, _ = session.rounds([fold_weights, table], lambda x: inner(*x), [None])
    return claim.value == inner(*folded), claim.degrees


def run(bad, mutant, honest_only=False):
    """One run of the toy block proof. bad numbers a false table (0 for none).

    mutant names a change to the protocol. honest_only, which only
    toy_history.py uses, is ignored here.
    """
    gates = draw_gates()
    bits = draw_bits(gates, bad)
    anchors = [nonzero_pair() for _ in range(3)]
    anchors.append(anchors[0])  # the table T is filled up with T(0)
    statements = [nonzero_pair() for _ in range(4)]
    chosen = [0, 1, 1, 0]
    anchor_index = [random.randrange(4) for _ in range(4)]
    item_anchors = [nonzero_pair(), [0, 0], anchors[anchor_index[2]][:], [0, 0]]
    public_list = [statements[2][:], statements[1][:]]
    pads = [gf.draw() for _ in range(120)]
    for t in range(6):
        pads[3 * t + 2] = mul(pads[3 * t], pads[3 * t + 1])

    if bad == 1:
        bits[2][7] ^= 1
    if bad == 2:
        bits[1][10] ^= 1
    if bad in (4, 8):
        pads[2] ^= 1
    if bad in (4, 5, 7):
        public_list[1][0] ^= 3
    if bad == 6:
        item_anchors[2][1] ^= 5
    if bad == 9:
        public_list = [statements[1][:], statements[2][:]]
    if bad == 10:
        chosen[1] = 7
        public_list[1] = [mul(7, u) for u in statements[1]]

    # the forms D of each copy: the even item's two index bits, 0, b_i; zeros; pads
    d_forms = [[anchor_index[2 * k] >> 1, anchor_index[2 * k] & 1, 0, chosen[2 * k], 0, 0, 0, 0] + pads for k in (0, 1)]
    if bad == 7:
        d_forms[1] = d_forms[1][:26] + [gf.draw() for _ in range(102)]
    slots = program_slots(chosen, statements, item_anchors, d_forms, mutant)
    if bad == 3:
        slots[2][137] ^= 9
    row_p = [gf.draw() for _ in range(64)]
    pad_values = dict(enumerate(d_forms[0]))
    pad_values.update({P_PADS + i: u for i, u in enumerate(row_p)})

    session = Session(pad_values, mutant)
    set_aside, true_values = descend_layers(session, gates, bits)
    delta, point, v_f = compare_list(session, chosen, statements, public_list)
    v_y, v_i, tree_point = lookup_anchors(session, chosen, anchor_index, anchors, item_anchors, d_forms, delta, point)
    resend_claims(session, set_aside, true_values)
    merged_value = prove_program(session, [v_f, v_y, v_i], point, tree_point, delta, slots, d_forms)
    return end_batching(session, merged_value, set_aside, true_values, row_p)


def main():
    random.seed(int(sys.argv[2]))
    runs = int(sys.argv[1])
    print('honest', pass_rate(run, 30, 0, ''))
    for bad, name in enumerate(FALSE_TABLES):
        print('false', name, pass_rate(run, runs, bad + 1, ''))
    for bad, name in MUTANTS:
        print('mutant', name, pass_rate(run, 30, bad, name))


if __name__ == '__main__':
    main()
