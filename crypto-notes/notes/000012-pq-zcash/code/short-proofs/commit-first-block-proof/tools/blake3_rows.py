# blake3_rows.py : checks a layout's carries and its layer DAG against BLAKE3's compression function,
# as the specification defines it.
#
# Usage:  python3 tools/blake3_rows.py
#   Prints 0 if the model passes its known-answer test and 1 if not. The exit status is the same.
# layout_check.py imports this module and calls check(). The faults go into layout_check's counter, here named bad.
#
# A form is a set of bits of a call's words, read as their XOR, and held as a Python integer:
# bit 64 w + b of the integer is bit b of word w.
import random
import sys

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]  # the message permutation between rounds

# Words of a call, numbered as in layout.h (JT, JLF, JM, JK, JX, JY, JC, JCO, JAND, CW0)
T = 44  # the counter
LF = 45  # byte 0: block length, byte 4: flags, bit 56: IV switched in, bit 63: outputs o_4..o_7 switched on
M = 46  # the message, words 46 to 53
K = 54  # the key, words 54 to 57
X, Y, C, CO, AND = 66, 67, 68, 69, 70  # the circuit's own addition X + Y, with carry words C and CO, and X AND Y
CW = 100  # the first carry word: carry place z is bit z counted from here
NP = 12288  # positions 64 j + z of the list AB+C, for j < 192

# Words j of the list AB+C that hold other than adder constraints
OUT_KEY = 168  # o_(4+w) = F_63 (K_w + v_(4+w))
ADD_CHECK = 172  # the addition X + Y
AND_CHECK = 173  # X AND Y
OUT_XOR = 176  # o_w = v_w + v_(4+w)
CARRY_OUT_CHECK = 180  # the word CO

N_CARRY_WORDS = 163
FIRST_NODE = 4096 + 64 * 268  # layout.h N0: DAG ids from here on are XOR nodes; id 4096 + 64 w + b is bit b of word w

# Rows of a call's words in the table of word forms that layout_check builds
ROW_MESSAGE = 44  # message word M + i is in row 44 + i
ROW_KEY = 52  # key word K + i is in row 52 + i
ROW_LF = 57

# The state words that each of the eight G functions of a round works on
G_STATE = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
           (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
G_ROTATIONS = [(16, 12), (8, 7)]  # the rotations of d and of b, in each half of G

# Known answers: 64 bytes of output for '', and the 32-byte digest of 'abc'
KNOWN_ANSWERS = (
    (b'', 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262'
          'e00f03e7b69af26b7faaf09fcd333050338ddfe085b8cc869ca98b206c08243a'),
    (b'abc', '6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85'),
)


def compress(v, m, add, xor, ror):
    """The specification's seven rounds on the state v and message m, with the word operations given.
    add receives first q = (half-round, adder, G), which says where the addition sits in a call."""
    v, m = list(v), list(m)
    for round_index in range(7):
        for g_number, (a, b, c, d) in enumerate(G_STATE):
            half_round = 2 * round_index + g_number // 4
            column = g_number % 4
            for half, (rotate_d, rotate_b) in enumerate(G_ROTATIONS):
                def adder(i):
                    return (half_round, 3 * half + i, column)
                v[a] = add(adder(1), add(adder(0), v[a], v[b]), m[2 * g_number + half])
                v[d] = ror(xor(v[d], v[a]), rotate_d)
                v[c] = add(adder(2), v[c], v[d])
                v[b] = ror(xor(v[b], v[c]), rotate_b)
        m = [m[i] for i in PERM]
    return v


def bit(word, b):
    """The form of bit b of a word."""
    return 1 << (64 * word + b)


def w32(word, i, n=32):
    """Half i of the words from word on, as 32 forms. Bits from n upwards are 0."""
    return [bit(word + i // 2, 32 * (i & 1) + j) if j < n else 0 for j in range(32)]


def place(q):
    """The first place of the addition q = (half-round, adder, G): 768 places a half-round, 128 an adder, 32 a G.
    It is both a carry place and a position of the list AB+C."""
    half_round, adder, column = q
    return 64 * (12 * half_round + 2 * adder + column // 2) + 32 * (column & 1)


def xor_forms(a, b):
    return [x ^ y for x, y in zip(a, b)]


def rotate_forms(a, n):
    return a[n:] + a[:n]


def xor_numbers(a, b):
    return a ^ b


def rotate_number(a, n):
    return ((a >> n) | (a << (32 - n))) & 0xffffffff


def spec():
    """The constraints of a call, from the specification.
    Returns rows, which maps a position of the list AB+C to its forms (A, B, C),
    and ops, which maps a carry place to the operands (p, r) of its addition."""
    rows, ops = {}, {}

    def add(q, p, r):
        z = place(q)
        carry = [0] + [bit(CW, z + i) for i in range(1, 32)]
        for i in range(31):
            # adder constraint: (p+k)(r+k)+k is maj(p, r, k), which must equal the next carry
            rows[z + i] = (p[i] ^ carry[i], r[i] ^ carry[i], carry[i] ^ carry[i + 1])
            ops[z + i + 1] = (p, r)
        return [p[i] ^ r[i] ^ carry[i] for i in range(32)]

    key = [w32(K, i) for i in range(8)]
    iv = [[bit(LF, 56) if IV[i] >> j & 1 else 0 for j in range(32)] for i in range(4)]
    counter_length_flags = [w32(T, 0), w32(T, 1), w32(LF, 0, 8), w32(LF, 1, 8)]
    message = [w32(M, i) for i in range(16)]
    v = compress(key + iv + counter_length_flags, message, add, xor_forms, rotate_forms)

    # the 512 output bits
    for i in range(256):
        word, j = i // 32, i % 32
        rows[64 * OUT_XOR + i] = (0, 0, v[word][j] ^ v[8 + word][j])
        rows[64 * OUT_KEY + i] = (bit(LF, 63), v[8 + word][j] ^ key[word][j], 0)

    # check constraints: X + Y with carries C, whose carry out is CO_0; CO_1 must equal C_0, and CO_b, b > 1, be 0
    for b in range(64):
        c = bit(C, b)
        next_carry = bit(C, b + 1) if b < 63 else bit(CO, 0)
        rows[64 * ADD_CHECK + b] = (bit(X, b) ^ c, bit(Y, b) ^ c, c ^ next_carry)
        rows[64 * AND_CHECK + b] = (bit(X, b), bit(Y, b), bit(AND, b))
        if b:
            rows[64 * CARRY_OUT_CHECK + b] = (0, 0, bit(CO, b) ^ (bit(C, 0) if b == 1 else 0))
    return rows, ops


def output_position(i):
    """The position of output bit i: o_0..o_3, then o_4..o_7."""
    return 64 * OUT_XOR + i if i < 256 else 64 * OUT_KEY + i - 256


def kat(rows):
    """The known-answer test of the model on numbers: with the true carries of the unkeyed hashes of '' and 'abc',
    every adder constraint must be 0 and the output bits must give the known output. Returns 0 if so, else 1."""
    for message, digest in KNOWN_ANSWERS:
        message_int = int.from_bytes(message, 'little')
        length_flags = len(message) | 11 << 32 | 129 << 56  # flags 11 in byte 4, and bits 56 and 63
        key_bits = sum(IV[i] << (64 * K + 32 * i) for i in range(8))
        assignment = message_int << (64 * M) | key_bits | length_flags << (64 * LF)

        def add(q, p, r):
            nonlocal assignment
            total = (p + r) & 0xffffffff
            assignment |= (total ^ p ^ r) << (64 * CW + place(q))
            return total

        state = IV + IV[:4] + [0, 0, len(message), 11]
        message_words = [message_int >> 32 * i & 0xffffffff for i in range(16)]
        compress(state, message_words, add, xor_numbers, rotate_number)

        def parity(form):
            return (form & assignment).bit_count() & 1

        def value(p):
            a, b, c = rows[p]
            return (parity(a) & parity(b)) ^ parity(c)

        if any(value(p) for p in rows if p < 64 * OUT_KEY):
            return 1
        output = sum(value(output_position(i)) << i for i in range(512))
        if not output.to_bytes(64, 'little').hex().startswith(digest):
            return 1
    return 0


def unpack_ids(x):
    """Three ids packed in 21 bits each, as layout.h writes them; -1 means none."""
    return [((x >> (21 * i)) & ((1 << 21) - 1)) - 1 for i in range(3)]


def half_word_words(operand):
    """For an operand whose 32 forms are single bits, the set of words they lie in; otherwise None."""
    if all(x and not x & (x - 1) for x in operand):
        return frozenset((x.bit_length() - 1) // 64 for x in operand)
    return None


def key_operands(p, r):
    """Whether both operands of an addition are plain halves of key words."""
    words_p, words_r = half_word_words(p), half_word_words(r)
    if not words_p or not words_r:
        return False
    both = words_p | words_r
    return min(both) >= K and max(both) < K + 4


def carry_word_facts(carry_order, ops):
    """For each carry word: the message words that its additions add (if every one adds a plain message half word),
    else None; and whether every one of its additions adds two key halves."""
    message_words, key_only = [], []
    for k in range(N_CARRY_WORDS):
        additions = [ops[x] for x in carry_order[64 * k:64 * k + 64] if x >= 0]
        second = [half_word_words(r) for p, r in additions]
        if all(s and M <= min(s) < K for s in second):
            message_words.append(set().union(*second))
        else:
            message_words.append(None)
        key_only.append(all(key_operands(p, r) for p, r in additions))
    return message_words, key_only


def constant_carries(places, ops, assignment):
    """The value of a carry word whose additions read only bits set in assignment."""
    def evaluate(operand):
        return sum(bool(t & assignment) << i for i, t in enumerate(operand))
    word = 0
    for i, carry_place in enumerate(places):
        if carry_place < 0:
            continue
        p, r = ops[carry_place]
        p_value, r_value = evaluate(p), evaluate(r)
        carries = (p_value + r_value) ^ p_value ^ r_value
        word += ((carries >> carry_place % 32) & 1) << i
    return word


def carry_row(k):
    """The row of carry word k: rows 0 to 43, then 128 on."""
    return k + 84 * (k > 43)


def check(dump, offset, carry_order, words, n_blocks, one, glue, bad, mutant):
    """Compares the layout with the specification, and counts faults in bad.
    dump[offset:] is the layer DAG of the verifier's dump, carry_order the committed order of the carries,
    words[call, row] the form of a word over cells (the cell one is the constant 1), and glue the cells named
    elsewhere (in rows, other words, bits). Returns counts of carry words: with a cell, dead, shared, constant."""
    rows, ops = spec()
    bad['kat'] = kat(rows)
    n_nodes = dump[offset]
    offset += 1
    nodes = [unpack_ids(x) for x in dump[offset:offset + n_nodes]]
    offset += n_nodes
    # each position p has ids g0..g4, with A = g0+g3, B = g1+g3, C = g2+g3+g4 (layout.h, pull_dag)
    gates = [unpack_ids(dump[offset + 2 * p]) + unpack_ids(dump[offset + 2 * p + 1]) for p in range(NP)]
    bad['dump length'] = offset + 2 * NP != len(dump)
    rng = random.SystemRandom()
    carry_order = list(carry_order)

    # mutants 3 to 9 damage the DAG, the ids of a position, or the carry order
    if mutant == 3:
        node = nodes[rng.randrange(n_nodes)]
        node[0] = -1
    if mutant == 4:
        node = nodes[rng.randrange(n_nodes)]
        node[1] ^= 1
    if mutant == 5:
        p = rng.choice(list(rows))
        gates[p] = [-1] * 6
    if mutant == 6:
        p = rng.choice(list(rows))
        gates[p], gates[p ^ 1] = gates[p ^ 1], gates[p]
    if mutant == 7:
        gates[4096 * rng.randrange(3) + 4095][0] = 4096 + 64 * K
    if mutant == 8:
        i = rng.randrange(10000)
        carry_order[i] = carry_order[i + 1]
    if mutant == 9:
        i = rng.randrange(400)
        carry_order[i], carry_order[5000 + i] = carry_order[5000 + i], carry_order[i]

    # a node is the XOR of up to three ids, each a bit or an earlier node
    node_forms = []

    def form(x):
        if x < 0:
            return 0
        if x < 4096 or x >= FIRST_NODE + len(node_forms):
            bad['node'] += 1
            return 0
        if x < FIRST_NODE:
            return 1 << (x - 4096)
        return node_forms[x - FIRST_NODE]

    for a, b, c in nodes:
        node_forms.append(form(a) ^ form(b) ^ form(c))

    # each position must give the specification's constraint, with A and B in either order
    for p in range(NP):
        a, b, c, d, e = map(form, gates[p][:5])
        spec_a, spec_b, spec_c = rows.get(p, (0, 0, 0))
        ids = gates[p]
        bad['dag row'] += any([
            (a ^ d, b ^ d) not in ((spec_a, spec_b), (spec_b, spec_a)),
            c ^ d ^ e != spec_c,
            ids[4] >= 0,  # g4 stays unused
            spec_c and ids[2] < 0,  # a nonzero C has its own id g2
            p not in rows and max(ids[:5]) >= 0,  # positions without a constraint are empty
            168 <= p // 64 < 172 and a ^ d != spec_a,  # for o_4..o_7, A is the flag bit
        ])

    # the dump holds the order as unsigned words; read them as signed, where -1 marks a place without a carry
    carry_order = [x - (1 << 64) if x >> 63 else x - (1 << 32) if x >> 31 else x for x in carry_order]
    # the committed order must hold each carry place once
    bad['places'] = sorted(x for x in carry_order if x >= 0) != sorted(ops)
    if bad['places']:
        return {}

    message_words, key_only = carry_word_facts(carry_order, ops)
    owner = {}
    stats = dict(cell=0, dead=0, shared=0, const=0)

    def key_fingerprint(call):
        return tuple(tuple(sorted(words[call, ROW_KEY + i].items())) for i in range(4))

    real = [b for b in range(n_blocks) if words[b, ROW_LF]]

    # mutants 10 to 12 clear a carry word, copy a carry word between calls, or put a glue cell in one
    if mutant == 10:
        words[rng.choice(real), carry_row(rng.randrange(60, 160))].clear()
    if mutant == 11:
        target, donor = rng.sample(real, 2)
        words[target, 200] = dict(words[donor, 200])
    if mutant == 12:
        words[rng.choice(real), 150] = {min(glue): 1}

    for b in range(n_blocks):
        for k in range(N_CARRY_WORDS):
            x = words[b, carry_row(k)]
            # a call whose flags word is 0 is idle, and defines no carry, message, key or counter word
            if not words[b, ROW_LF]:
                bad['idle block'] += bool(x) or any(words[b, u] for u in range(ROW_MESSAGE, ROW_LF))
                continue
            if set(x) - {one}:
                # a carry word with a cell is exactly that cell, a slot below one that no glue names; a second call
                # may use it only for the same word, when that word adds key halves only and the keys are equal
                cell = min(x)
                first = owner.setdefault(cell, (b, k))
                moved = first != (b, k)
                bad['carry cell'] += (x != {cell: 1} or cell in glue or cell >= one
                                      or moved and not (first[1] == k and key_only[k]
                                                        and key_fingerprint(first[0]) == key_fingerprint(b)))
                stats['shared' if moved else 'cell'] += 1
            elif (message_words[k] and not x
                  and not any(words[b, m - M + ROW_MESSAGE] for m in message_words[k])):
                # a word may be 0 when every addition behind it adds a message word that is 0 here
                stats['dead'] += 1
            elif key_only[k] and not any(set(words[b, ROW_KEY + i]) - {one} for i in range(4)):
                # with a constant key, a key-only word must be the constant of the true carries
                key_value = sum(words[b, ROW_KEY + i].get(one, 0) << (64 * (K + i)) for i in range(4))
                expected = constant_carries(carry_order[64 * k:64 * k + 64], ops, key_value)
                bad['const carry'] += x.get(one, 0) != expected
                stats['const'] += 1
            else:
                bad['carry without cell'] += 1

    # forms may define only rows below 63 and carry rows 128 to 246, and only for calls below n_blocks
    bad['word'] = sum((bool(x) and not (u < 63 or 128 <= u < 247)) or b >= n_blocks for (b, u), x in words.items())
    return stats


if __name__ == '__main__':
    failed = kat(spec()[0])
    print(failed)
    sys.exit(bool(failed))
