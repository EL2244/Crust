# replay.py circuit layout shape proofs program : repeats every hash call of the first record with hashlib's SHAKE128, from
# the format digest to the last helper round. It tests the bits ground in each round, and those that the program asks for,
# against the marks on the page. layout is the file that the verifier writes under XDUMP.
import sys
from array import array
from hashlib import shake_128

circuit, layout = (array('Q', open(p, 'rb').read()) for p in sys.argv[1:3])
fields, net = ([int(x) for x in part.split(',')] for part in sys.argv[3].split(':'))
J, q, tx, d, samples, a, gq, ident, log_kappa, gg = fields[:10]
record = open(sys.argv[4], 'rb').read()[48:]
N, data_rows, bits = layout[1], layout[2], bool(layout[11] or fields[14] >> 2)
kappa, trees, log = 1 << log_kappa, tx % 32, lambda x: (x - 1).bit_length()
k, place = 4 * kappa * J + 1, log(2 * kappa * J)
pads = 21 + 4 * (2 * N + 23) + 2 * place + 2 * bits
rows = data_rows - (-pads // (kappa * J)) + 1
calls, wrong = 0, []


def call(data, kind, number, index):
    global calls
    calls += 1
    tag = index | kind + 160 << 32 | number << 40 | net[3] << 52
    return shake_128(data.ljust(160, b'\0') + tag.to_bytes(7, 'little')).digest(168)


def chain(state, data, kind):
    for j in range(0, len(data), 128):
        state = call(state + data[j:j + 128], kind, 0, j // 128)[:32]
    return state


head = ([0x534c46, J, q, d, 0, samples, a, gq, gg - 3, len(circuit), 24, ident, 4, log_kappa, 1, gg] + [0] * 13
        + [fields[14], tx // 32, trees, 0, 0, 4] + net)
state = bytes(32)
for words, kind in ((array('Q', head), 7), (circuit, 8), (layout, 10), (array('Q', [len(layout)]), 0)):
    state = chain(state, words.tobytes(), kind)
at, steps, marks = 64, 0, []


def absorb(message, nonce=0, empty=0):
    global state, steps
    blocks = [message[i:i + 128] for i in range(0, len(message), 128)] or [b'']
    blocks += [b''] * empty
    for i, block in enumerate(blocks):
        out = call(state + block, 1, steps, nonce if i + 1 == len(blocks) else 0)
        state, steps = out[:32], steps + 1
    return out


def step(size, ground, empty=0):
    global at
    out = absorb(record[at:at + size], int.from_bytes(record[at + size:at + size + 4], 'little'), empty)
    at += size + 4
    marks.append(ground)
    if int.from_bytes(out[160:], 'little') % (1 << ground):
        wrong.append('grinding at byte %d' % at)
    return out


mark = lambda j: gg - 3 + log(j)
front = ([(16 * samples, mark(10), 4)] + [(0, mark(10))] * ((N + 7) // 8) + [(32, mark(4))]
         + ([(32, mark(2))] * (N + 10) + [(48, mark(4))]) * 4 + [(32, mark(2))] * (6 + bits + place) + [(16, mark(1))] * 7
         + [(32 * J, mark(8 * J + 3)), (16 * kappa - 16, gg), (4 * k - 4, gq)])
column = 4 * rows + 32 * d
first = 64 + sum(s[0] + 4 for s in front)
roots = record[first + q * column:first + q * column + 32 * trees]
absorb(record[:32] + roots)
if state != record[32:64]:
    wrong.append('sent state')
for s in front:
    out = step(*s)
for s in range(q):
    x = int.from_bytes(out[48 + 4 * s:52 + 4 * s], 'little') % (1 << d + log(trees))
    entries, path = record[at:at + 4 * rows], record[at + 4 * rows:at + column]
    at += column
    planes = b''  # groups of eight rows, as four byte planes
    for g in range(0, rows, 8):
        n = min(8, rows - g)
        planes += b''.join(entries[4 * g + n * u:4 * g + n * u + n].ljust(8, b'\0') for u in range(4))
        if any(entries[4 * g + n * u + i] for u in range(4) for i in range(n) if not 4 <= g + i < data_rows):
            wrong.append('mask or pad in column %d' % s)
    node = call(planes[:160], 2, 0, x)[:32]
    for j, o in enumerate(range(160, len(planes), 128)):
        node = call(node + planes[o:o + 128], 2, j + 1, x)[:32]
    for h in range(d):
        other = path[32 * h:32 * h + 32]
        node = call(other + node if x >> h & 1 else node + other, 3, h + 1, x >> h + 1)[:32]
    if node != roots[32 * (x >> d):32 * (x >> d) + 32]:
        wrong.append('path %d' % s)
at += 32 * trees
step(16 * q, mark(q))
for _ in range(4 + (rows > 256)):
    step(96, mark(6))
decoder = open(sys.argv[5] + '.dec', 'rb').read()[176:]  # a count, then four numbers a step, the last its bits
if [g % 64 for g in array('I', decoder[8:8 + 4 * int.from_bytes(decoder[:8], 'little')])[3::4]] != marks:
    wrong.append('bits in the program')
print('calls %d, steps %d, wrong:' % (calls, steps), ', '.join(wrong) or 'none')
sys.exit(bool(wrong))
