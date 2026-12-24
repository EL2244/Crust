# layout_check.py: checks that the layout written by layout.h implies the circuit.
#
# Usage: python3 layout_check.py CIRCUIT XDUMP DEFS ID RANK [MUTANT]
#   CIRCUIT  the circuit file that load() in layout.h reads
#   XDUMP    the file that dags() in layout.h writes when the environment variable XDUMP names it
#   DEFS     the file that load() in layout.h writes when the environment variable DEFS names it:
#            each circuit word as a sum of cells times coefficients
#   ID       the expected circuit id (word 0 of CIRCUIT, and public word 51)
#   RANK     the expected rank (public word 52)
#   MUTANT   1-12 plants a fault to test the checker. Mutants 1 and 2 are planted here; the number is also
#            passed to blake3_rows.check.
# Prints CIRCUIT, the number of bit cells, statistics and the nonzero fault counts. The exit status is 1 if any
# fault is counted, and 0 otherwise; a failed assertion or other error also exits with status 1.
#
# A cell is column << 10 | row. A form is a dict from cells to coefficients in GF(2^64). Glue constraints have
# three coordinates, the coefficients of 1, Y and Y^2 modulo Y^3 + Y + 1. Row polynomials are compared at two
# random points over GF(2^64), mod b^2 = b for bits.
import sys
import struct
import random
import collections

args = sys.argv[1:]


def read_circuit(path):
    """Header words, and rows[part, slot]: the rows of each part and slot, each a list of (head, coefficients)."""
    data = open(path, 'rb').read()
    words = struct.unpack('%dQ' % (len(data) // 8), data)
    pos = 8
    rows = {}
    for part in range(2):
        for slot in range(32):
            num_rows, num_entries = words[pos], words[pos + 1]
            ends = (0,) + words[pos + 2:pos + 2 + num_rows]
            entries = words[pos + 2 + num_rows:pos + 2 + num_rows + 4 * num_entries]
            pos += 2 + num_rows + 4 * num_entries
            row_list = []
            for r in range(num_rows):
                row_list.append([(entries[4 * i], entries[4 * i + 1:4 * i + 4]) for i in range(ends[r], ends[r + 1])])
            rows[part, slot] = row_list
    return words[:8], rows


def gf_mul(a, b):
    """Product in GF(2^64) = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)."""
    result = 0
    if a < b:
        a, b = b, a
    while b:
        low = b & -b
        result ^= a * low
        b ^= low
    while result >> 64:
        high = result >> 64
        result = (result & (1 << 64) - 1) ^ high ^ high << 1 ^ high << 3 ^ high << 4
    return result


def gf_inv(a):
    """Inverse in GF(2^64), by Euclid's algorithm on polynomials over GF(2)."""
    u, v, x, y = a, (1 << 64) | 27, 1, 0
    while u != 1:
        shift = u.bit_length() - v.bit_length()
        if shift < 0:
            u, v, x, y, shift = v, u, y, x, -shift
        u ^= v << shift
        x ^= y << shift
    return gf_mul(x, 1)


# Circuit header: id, first block, end block, number of words, log2 of the copies, first shifted block.
circuit_header, circuit_rows = read_circuit(args[0])
first_block, end_block, num_words, copy_bits, first_shifted = circuit_header[1:6]
copies = 1 << copy_bits
num_calls = end_block - first_block
circuit_id = int(args[3])
rank = int(args[4])
mutant = int(args[5]) if len(args) > 5 else 0

# Dump header: calls, call bits, rows, copy bits, counts of glue rows, moved words and constants.
data = open(args[1], 'rb').read()
dump = struct.unpack('%dQ' % (len(data) // 8), data)
dump_calls, call_bits, num_rows, dump_copy_bits, num_glue, num_moved, num_consts = dump[:7]
pos = 12

# DEFS header: committed columns, first data row, number of public forms.
def_lines = open(args[2]).read().split('\n')
num_cols, first_row, num_forms = map(int, def_lines[0].split())
num_bits, num_bit_reads = dump[9:11]
assert not (dump[7] or dump[8] or dump[11]), "gates or selector rows"
# The cell that holds the constant 1.
ONE = num_cols << 10
# The layer's view of each call's words, keyed by (call, row of the virtual table).
layer_words = collections.defaultdict(dict)
faults = collections.Counter()
stats = collections.Counter()


def add_term(form, cell, coeff):
    """Adds coeff * cell to a form, dropping a term that cancels."""
    if coeff:
        form[cell] = form.get(cell, 0) ^ coeff
        if not form[cell]:
            del form[cell]


# Words that the layer reads from a cell, with coefficient 1.
for i in range(num_moved):
    packed = dump[pos + i]
    col, row = packed >> 24 & 0xffff, packed >> 40
    assert col < num_cols and first_row <= row < num_rows
    add_term(layer_words[packed & 0xffff, packed >> 16 & 255], col << 10 | row, 1)
faults['RF twice'] = num_moved - len(set(dump[pos:pos + num_moved]))
pos += num_moved

# Bit cells: bit_host[bit] = (host cell, position of the bit in the host).
bit_host = {dump[pos + 6 * i + 3]: (dump[pos + 6 * i + 4], dump[pos + 6 * i + 5]) for i in range(num_bits)}
faults['bit twice'] = num_bits - len(bit_host)
pos += 6 * num_bits
# Words that the layer reads as bits: (call, virtual row, coefficient, bit cell, circuit word, 0).
bit_reads = [dump[pos + 6 * i:pos + 6 * i + 6] for i in range(num_bit_reads)]
pos += 6 * num_bit_reads
# Per call: bit 0 set if output 1 is unread, bit 1 set if outputs 2 and 3 are unread.
unread_outputs = list(dump[pos:pos + num_calls])
carry_perm = dump[pos + num_calls:pos + num_calls + 10432]
pos += num_calls + 10432
# Bits lie beyond the committed columns; hosts are committed cells holding at most 60 bits.
for bit, (host, position) in bit_host.items():
    assert bit >> 10 > num_cols and host >> 10 < num_cols and first_row <= host & 1023 < num_rows and position < 60


def check_bit_group(bit):
    """Copy y of a bit read by a repeated row is y columns on, in a host y columns on, from an aligned column."""
    faults['bit group'] += bit in bit_host and any(
        bit_host.get(bit + 1024 * y) != (bit_host[bit][0] + 1024 * y, bit_host[bit][1])
        or bit_host[bit][0] >> 10 & copies - 1 for y in range(copies))


# Row of the virtual table for circuit word 44 + i (VW in layout.h).
VIRTUAL_ROW = [56, 57] + list(range(44, 56)) + [64, 65, 66, 67, 68, 69, 70, 71, 58, 59, 60, 61, 62]
bit_read_set = set(entry[:5] for entry in bit_reads)
for entry in bit_reads:
    assert entry[3] in bit_host and entry[4] >= 44 and VIRTUAL_ROW[entry[4] - 44] == entry[1]
    add_term(layer_words[entry[0], entry[1]], entry[3], entry[2])
    # A read repeated for all copies, from an aligned call and column, must use a bit group.
    if copy_bits and entry[0] % copies == 0 and entry[3] // 1024 % copies == 0 and all(
            (entry[0] + y, entry[1], entry[2], entry[3] + 1024 * y, entry[4]) in bit_read_set for y in range(copies)):
        check_bit_group(entry[3])
assert len(bit_read_set) == len(bit_reads)
faults['CN twice'] = num_consts - len(set(dump[pos:pos + 2 * num_consts:2]))
faults['RB twice'] = num_bit_reads - len(set((entry[0], entry[1], entry[3]) for entry in bit_reads))

# Constant words of the layer.
for i in range(num_consts):
    add_term(layer_words[dump[pos] & 0xffff, dump[pos] >> 16], ONE, dump[pos + 1])
    pos += 2


def misaligned(entries, repeated, call):
    """A repeated row must start at an aligned call; a shifted entry needs a repeated row and an aligned column."""
    return bool(repeated and call & copies - 1) or any(
        shifted and (not repeated or col & copies - 1) for col, shifted, row, coeffs in entries)


def expand_row(entries, copy):
    """The three coordinate forms of copy `copy` of a row; a shifted entry moves `copy` columns."""
    forms = [{}, {}, {}]
    for col, shifted, row, coeffs in entries:
        if shifted and not copy:
            check_bit_group(col << 10 | row)
        for j in range(3):
            add_term(forms[j], (col + shifted * copy) << 10 | row, coeffs[j])
    return forms


# glue[call, slot, kind]: the three coordinates of operand kind (0 a, 1 b, 2 c, 3 a public form) at that slot.
glue = {}
for i in range(num_glue):
    packed = dump[pos]
    kind, slot, repeated = packed & 255, packed >> 8 & 255, packed >> 16 & 255
    call, num_entries = packed >> 24 & 0xfffff, packed >> 44
    # Entries: (column, shifted, row, coefficients of the three coordinates).
    entries = []
    for e in range(num_entries):
        head = dump[pos + 1 + 4 * e]
        coeffs = dump[pos + 2 + 4 * e:pos + 5 + 4 * e]
        entries.append((head >> 16, head & 1, (head & 0xffff) >> 1, coeffs))
    pos += 1 + 4 * num_entries
    # Calls must fit in call_bits; c rows use slots up to 43, a and b rows up to 37; public forms are numbered
    # below num_forms and sit unrepeated in call 0.
    out_of_range = call + (copies if repeated else 1) > 1 << call_bits
    max_slot = 43 if kind == 2 else num_forms - 1 if kind == 3 else 37
    bad_slot = slot > max_slot or kind > 3 or kind == 3 and (call or repeated)
    faults['align'] += misaligned(entries, repeated, call) + out_of_range + bad_slot
    if kind == 3:
        faults['form twice'] += (0, slot, 3) in glue
    if mutant == 1 and i == num_glue // 3:
        entries = entries[1:]
    for copy in range(copies if repeated else 1):
        forms = expand_row(entries, copy)
        target = glue.setdefault((call + copy, slot, kind), [{}, {}, {}])
        for j in range(3):
            for cell, coeff in forms[j].items():
                add_term(target[j], cell, coeff)

EMPTY = [{}, {}, {}]


def glue_forms(call, slot, kind):
    return glue.get((call, slot, kind), EMPTY)


rng = random.SystemRandom()
faults['NB'] = num_calls > 1 << call_bits
# The two random points: each cell gets a pair of values, and ONE gets 1 in both.
point = collections.defaultdict(lambda: (rng.getrandbits(64), rng.getrandbits(64)))
point[ONE] = (1, 1)


def evaluate(form):
    """The values of a form at the two points."""
    first = second = 0
    for cell, coeff in form.items():
        x, y = point[cell]
        if coeff == 1:
            first ^= x
            second ^= y
        else:
            first ^= gf_mul(coeff, x)
            second ^= gf_mul(coeff, y)
    return first, second


# Coordinates of Y^e modulo Y^3 + Y + 1, for e < 5.
REDUCED = ((0,), (1,), (2,), (0, 1), (1, 2))


def evaluate_row(products, c):
    """Values at the two points of the three coordinates of sum(a * b) + c, with the square of a bit read as the bit."""
    result = [list(evaluate(form)) for form in c]
    for a, b in products:
        b_values = [evaluate(form) if form else 0 for form in b]
        for i in range(3):
            if not a[i]:
                continue
            a_value = evaluate(a[i])
            for j in range(3):
                if b_values[j]:
                    z = [gf_mul(a_value[0], b_values[j][0]), gf_mul(a_value[1], b_values[j][1])]
                    for cell in a[i]:
                        if cell in bit_host and cell in b[j]:
                            coeff = gf_mul(a[i][cell], b[j][cell])
                            for u in (0, 1):
                                z[u] ^= gf_mul(coeff, gf_mul(point[cell][u], point[cell][u]) ^ point[cell][u])
                    for coord in REDUCED[i + j]:
                        result[coord][0] ^= z[0]
                        result[coord][1] ^= z[1]
    return result


def fingerprint(values):
    """Identifies a polynomial up to a nonzero factor: the ratio of its two values, or a tag if the first is 0."""
    return gf_mul(values[1], gf_inv(values[0])) if values[0] else ('z', values[1] != 0)


def form_key(form):
    return tuple(sorted(form.items()))


# Fingerprints of the layout's glue coordinates, starting with that of the zero polynomial.
known = set([('z', False)])
# Coordinate j of glue rows whose a's lie in the base field, keyed by c's coordinate j: the (a, b_j) pairs.
rows_by_c = collections.defaultdict(list)

# Glue constraints keyed by (call, first slot): dot rows take slots 8g..8g+7, others one slot.
# The output rows 36..38 are checked below with the circuit's outputs.
glue_rows = {}
for (call, slot, kind) in glue:
    if kind < 3 and not 36 <= slot < 39:
        glue_rows[call, slot if slot >= 32 else slot // 8 * 8] = 1


def row_products(call, slot):
    """The (a, b) pairs of the glue constraint whose first slot is `slot`."""
    slots = range(slot, slot + 8) if slot < 32 else [slot]
    return [(glue_forms(call, x, 0), glue_forms(call, x, 1)) for x in slots]


for (call, slot) in glue_rows:
    products = row_products(call, slot)
    c = glue_forms(call, slot, 2)
    # Rows from slot 39 on have no a; a dot row has its c at its first slot only.
    assert slot < 39 or not any(products[0][0])
    assert all(not any(glue_forms(call, x, 2)) for x in range(slot + 1, slot + 8)) or slot >= 32
    for j, values in enumerate(evaluate_row(products, c)):
        known.add(fingerprint(values))
        if slot < 36 and all(not a[1] and not a[2] for a, b in products):
            rows_by_c[form_key(c[j])].append([(a[0], b[j]) for a, b in products])


def unknown_cell(cell):
    """A cell beyond the committed columns that is not a bit, or a cell other than ONE outside the table."""
    if cell >> 10 > num_cols:
        return cell not in bit_host
    return cell != ONE and not (cell >> 10 < num_cols and first_row <= cell & 1023 < num_rows)


for forms in list(glue.values()) + [[form] for form in layer_words.values()]:
    for form in forms:
        faults['unknown cell'] += any(unknown_cell(cell) for cell in form)
# In output rows 36 and 37 a lies in the base field; row 38 has no a.
faults['out row a'] = sum(bool(forms[1] or forms[2]) if slot < 38 else any(map(bool, forms))
                          for (call, slot, kind), forms in glue.items() if kind == 0 and 36 <= slot < 39)

# defs[word]: circuit word (call << 7 | word) as a form; a word without a cell appears as the key -1 - word.
defs = {}
for line in def_lines[1:]:
    if line:
        numbers = list(map(int, line.split()))
        defs[numbers[0]] = {numbers[i]: numbers[i + 1] for i in range(1, len(numbers), 2)}


def word_id(head):
    """The circuit word that the head of a circuit-file entry names."""
    return ((head >> 8) - first_block) << 7 | (head & 255) - 166 + 44


# Words that the circuit reads, starting with words 46.. of block 0: the constant 1 and the public words.
read_words = set(range(46, 50 + num_forms))


def circuit_form(row, part, copy):
    """The three coordinate forms of a circuit row over cells; in part 0, shifted blocks move by the copy."""
    forms = [{}, {}, {}]
    for head, coeffs in row:
        if part == 0 and head >> 8 >= first_shifted:
            head += copy << 8
        read_words.add(word_id(head))
        for j in range(3):
            for cell, coeff in (defs[word_id(head)].items() if coeffs[j] else ()):
                add_term(forms[j], cell, gf_mul(coeff, coeffs[j]))
    return forms


# circuit[slot, index]: part 0 rows repeat for each copy; part 1 rows follow them.
single_base = {slot: len(circuit_rows[0, slot]) << copy_bits for slot in range(32)}
circuit = {}
for part in (0, 1):
    for slot in range(32):
        for r, row in enumerate(circuit_rows[part, slot]):
            for copy in range(copies if part == 0 else 1):
                if row:
                    index = single_base[slot] + r if part else (r << copy_bits) + copy
                    circuit[slot, index] = circuit_form(row, part, copy)


def circuit_forms(slot, index):
    return circuit.get((slot, index), EMPTY)


# Every coordinate of every circuit constraint must match a glue coordinate. Slots 0, 1, 2 are a, b, c of a
# single product; slot 3 is a row with c alone; slots 16+i, 24+i and 8 are the a's, b's and c of a dot row.
for row_type, index in set((0 if s < 3 else 3 if s == 3 else 8, r) for s, r in circuit):
    if row_type == 0:
        products = [(circuit_forms(0, index), circuit_forms(1, index))]
    elif row_type == 3:
        products = []
    else:
        products = [(circuit_forms(16 + i, index), circuit_forms(24 + i, index)) for i in range(8)]
    values = evaluate_row(products, circuit_forms(2 if row_type == 0 else row_type, index))
    missing = [t for t in range(3) if fingerprint(values[t]) not in known]
    # A lone miss in coordinate 1 or 2 passes if the sum of coordinates 1 and 2 matches.
    if missing == [2] or missing == [1]:
        summed = [values[1][0] ^ values[2][0], values[1][1] ^ values[2][1]]
        missing = [] if fingerprint(summed) in known else missing
    faults['row%d' % row_type] += len(missing)

assert defs[46] == {ONE: 1}
faults['header'] = (circuit_header[0] != circuit_id or num_forms != 4 or dump_calls != num_calls
                    or dump_copy_bits != copy_bits)
# Public form i is word 47 + i of block 0, skipping words 51..53.
for i in range(num_forms):
    faults['pub'] += glue_forms(0, i, 3) != [defs[47 + i + i // 4 * 3], {}, {}]


def pinned(i):
    """Word 51 + i of block 0 plus its public value: the id, the rank, or 0."""
    word = defs[51 + i]
    return {**word, **{ONE: word.get(ONE, 0) ^ (circuit_id, rank, 0)[i]}}


faults['pub'] += any(fingerprint(evaluate(pinned(i))) not in known for i in range(3))


def xor_forms(a, b):
    """Sum of two forms."""
    return {k: a.get(k, 0) ^ b.get(k, 0) for k in set(a) | set(b) if a.get(k, 0) != b.get(k, 0)}


# Product bits and two-valued cells, from glue coordinates that hold a single product a * b.
product_defs = {}
two_values = {}
for (call, slot) in glue_rows:
    if slot < 36:
        products = row_products(call, slot)
        c = glue_forms(call, slot, 2)
        terms = [[], [], []]
        for a, b in products:
            for i in range(3):
                for j in range(3):
                    if a[i] and b[j]:
                        for t in REDUCED[i + j]:
                            terms[t].append((a[i], b[j]))
        for t in range(3):
            if len(terms[t]) == 1:
                a, b = terms[t][0]
                cells = (set(a) | set(b) | set(c[t])) - {ONE}
                if all(cell in bit_host for cell in cells):
                    # Only bits: each bit of c outside a and b is defined by this coordinate.
                    for cell in set(c[t]) - set(a) - set(b) - {ONE}:
                        product_defs.setdefault(cell, []).append((a, b, c[t]))
                elif len(cells) == 1:
                    # One cell u with (a_u u + a_1)(b_u u + b_1) = 0, or f f = f: u takes one of two values.
                    u = cells.pop()
                    b = dict(b)
                    c_coord = c[t]
                    if a == c_coord:
                        add_term(b, ONE, 1)
                        c_coord = {}
                    if not c_coord and u in a and u in b:
                        two_values[u] = (gf_mul(a.get(ONE, 0), gf_inv(a[u])), gf_mul(b.get(ONE, 0), gf_inv(b[u])))


def output_coord(call, t, kind):
    """Coordinate t % 3 of operand kind of the output row (36 + t // 3) that reads output t of a call."""
    return glue_forms(call, 36 + t // 3, kind)[t % 3]


# fused[free word]: the product pairs and c of the output row that defines a free output, or None if unread.
fused = {}
# Every word that the circuit reads has a definition.
assert all(u in defs for u in read_words)
free_in_rows = set(k for forms in circuit.values() for form in forms for k in form if k < 0)
faults['free word in a row'] = len(free_in_rows)
if mutant == 2:
    unread_outputs[next(b for b in range(num_calls) if (b << 7) + 63 in read_words and not unread_outputs[b])] = 1


def call_word(call, i):
    """Word 44 + i of a call: the circuit's definition if the circuit reads it, else the layer's view."""
    word = (call << 7) + 44 + i
    return defs[word] if word in read_words else layer_words[call, VIRTUAL_ROW[i]]


def compresses(call):
    """The circuit reads word 45 (LF) or an output word 62..65 of the call."""
    return any((call << 7) + 44 + i in read_words for i in (1, 18, 19, 20, 21))


for call in range(num_calls):
    real = compresses(call)
    uses_adder = any((call << 7) + 44 + i in read_words for i in (24, 25, 26))
    # Words the layer reads must agree with the circuit: 44 and 46..57 for a compression, 66..70 for the adder.
    for i in ([0] + list(range(2, 14))) * real + [22, 23, 24, 25, 26] * uses_adder:
        faults['read'] += call_word(call, i) != layer_words[call, VIRTUAL_ROW[i]]
    # Outputs 0..3 (words 62..65) that the circuit reads.
    for t in range(4 * real):
        if (call << 7) + 62 + t in read_words:
            definition = defs[(call << 7) + 62 + t]
            # Set if the layout marks output t as unread.
            off = t and unread_outputs[call] >> (t > 1) & 1
            a = glue_forms(call, 36 + t // 3, 0)
            if any(k < 0 for k in definition):
                # A free output must be one free word alone, used by one output, with a in the base field.
                k = min(definition)
                faults['fused'] += definition != {k: 1} or k in fused or bool(a[1] or a[2])
                fused[k] = None if off else ([(a[0], output_coord(call, t, 1))], output_coord(call, t, 2))
            else:
                # A committed output must not be marked unread, must be c's coordinate in its output row, and
                # must not share that coordinate with a product.
                faults['out'] += off or output_coord(call, t, 2) != definition or bool(
                    any(a) and any(glue_forms(call, 36 + t // 3, 1))
                    and (output_coord(call, t, 1) or a[1] or a[2]))


def substitute(form, values):
    """The form with the cells in `values` replaced by those values."""
    result = {}
    for k, c in form.items():
        add_term(result, ONE if k in values else k, gf_mul(c, values[k]) if k in values else c)
    return result


# Bits 57..62 of LF: the selectors.
SELECTOR_BITS = 126 << 56


def selected_word(call, t):
    """Word 58 + t of a call, which the selectors choose."""
    return defs[(call << 7) + 58 + t]


def selector_ok(call, t, j, assignment):
    """Selector j is set: word 58 + t must equal key word 54 + t (j = 0) or word 46 + t or 50 + t (j = 1, 2)."""
    source = call_word(call, (10, 2, 6)[j] + t)
    target = selected_word(call, t)
    free = [k for k in target if k < 0]
    if free:
        # A free selected word is checked through the output row that defines it.
        candidates = [fused.get(free[0])] if target == {free[0]: 1} else []
        target = {}
    else:
        # Glue rows whose c is a source word plus the selected word.
        candidates = []
        for z in (10, 2, 6):
            for products in rows_by_c.get(form_key(xor_forms(call_word(call, z + t), target)), []):
                candidates.append((products, xor_forms(call_word(call, z + t), target)))
    # Directly: some glue coordinate matches source + selected word.
    ok = not free and fingerprint(evaluate(xor_forms(source, target))) in known
    # Otherwise a candidate row must, once the selector values are substituted, have constant a's and equal
    # source + selected word.
    for candidate in candidates:
        if candidate and not ok:
            value = substitute(candidate[1], assignment)
            good = 1
            for a, b in candidate[0]:
                a = substitute(a, assignment)
                good &= not (set(a) - {ONE})
                for k, coeff in substitute(b, assignment).items():
                    add_term(value, k, gf_mul(coeff, a.get(ONE, 0)))
            ok = good and value == substitute(xor_forms(source, target), assignment)
    return ok


for call in range(num_calls):
    if not compresses(call):
        continue
    flags = call_word(call, 1)
    layer_flags = layer_words[call, 57]
    # The layer's view of words 58..61 must be empty.
    faults['cur view'] += any(layer_words[call, 64 + t] for t in range(4))
    # Cells of LF that are not bits, or that reach a selector bit or bit 63.
    cells = set(v for v in flags if v != ONE and (v not in bit_host or flags[v] & SELECTOR_BITS or flags[v] >> 63))
    constraints = []
    if any(v not in bit_host for v in cells):
        # LF must be a constant plus one two-valued cell.
        if len(set(flags) - {ONE}) != 1 or min(cells) not in two_values:
            faults['lf form'] += 1
            continue
        assignments = [{min(cells): value} for value in two_values[min(cells)]]
    else:
        # Only bits: add the bits that define them as products, and keep the values that satisfy those products.
        todo = list(cells)
        while todo:
            for a, b, c in product_defs.get(todo.pop(), [])[:1]:
                constraints.append((a, b, c))
                for v in (set(a) | set(b) | set(c)) - cells - {ONE}:
                    cells.add(v)
                    todo.append(v)
        cells = sorted(cells)
        assert len(cells) < 17
        assignments = [{v: x >> i & 1 for i, v in enumerate(cells)} for x in range(1 << len(cells))]
        assignments = [x for x in assignments if all(
            gf_mul(substitute(a, x).get(ONE, 0), substitute(b, x).get(ONE, 0)) == substitute(c, x).get(ONE, 0)
            for a, b, c in constraints)]
    stats['values %d' % len(set(substitute(flags, x).get(ONE, 0) & SELECTOR_BITS for x in assignments))] += 1
    for x in assignments:
        lf = substitute(flags, x)
        lf_const = lf.get(ONE, 0)
        # The layer's LF is the circuit's LF without the selector bits.
        faults['lf'] += xor_forms(lf, {ONE: lf_const & SELECTOR_BITS}) != substitute(layer_flags, x)
        for t in range(4):
            if lf_const >> 63:
                # Bit 63 set: output 4 + t's coordinate must be word 58 + t in c, with no b, and have a cell.
                faults['hi'] += (output_coord(call, 4 + t, 2) != selected_word(call, t)
                                 or bool(output_coord(call, 4 + t, 1))
                                 or any(k < 0 for k in selected_word(call, t)))
            for j in range(3):
                if (lf_const >> (57 + 2 * j + t // 2)) & 1:
                    faults['mux'] += not selector_ok(call, t, j, x)

# blake3_rows checks the rest of the dump against the layer's words and the cells in use.
import blake3_rows
used_cells = (set(v for forms in glue.values() for form in forms for v in form)
              | set(v for (call, row), form in layer_words.items() if 43 < row < 128 for v in form)
              | set(host for host, position in bit_host.values()))
stats.update(blake3_rows.check(dump, pos, carry_perm, layer_words, num_calls, ONE, used_cells, faults, mutant))
stats['variable flags'] = sum(bool(set(layer_words[call, 57]) - {ONE}) for call in range(num_calls))  # Lemma 7 asks for 0
print(args[0], 'bits', len(bit_host), dict(stats), 'FAULTS', {k: v for k, v in faults.items() if v})
sys.exit(any(faults.values()))
