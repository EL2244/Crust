#!/usr/bin/env python3
"""make.py DIR runs: compiles Bs, M2, M3, M4 and the wrap for 1, 2 and 4 runs, then proves a block of eight batches.

DIR holds batch.kf with its program, reg.txt, tag (three tag blocks and the depth of span) and batches b0, b1, ...
(items | proof | for each slot D, anchor, two bytes), which are repeated to make eight. It gets NAME.fm, NAME.pg,
NAME.check and NAME.proof, and for the merged form merged.in, list (D, S for each group), anchor and forgeries.
Times are the medians of the given number of runs of each step, in milliseconds of processor time and of elapsed time.
With 0 runs it stops after compiling. DEL=NUMBER leaves that check out of the programs, for control tests; 96, 97 and 98 add a constraint instead, the last two on a pad.
The formats below the wrap are masked and have salted columns."""
import ctypes, glob, os, statistics, struct, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
BIN = HERE + '/../bin/'
lib = ctypes.CDLL(BIN + 'item_hash.so')
# name: kind, rank, lg runs, child, levels
FORMATS = {a[0]: (a[1], int(a[2]), int(a[3]), a[4], a[5]) for a in map(str.split, open(HERE + '/levels.txt')) if a[0][0] != '#'}
os.chdir(sys.argv[1])
runs = int(sys.argv[2])
HOOKS = '-hooks' * ('DEL' in os.environ)
FREE = {'DEL': '99'} if os.environ.get('DEL') in ('96', '97', '98') else {}   # added after the compiler's own test of the pads


def compress(cv, m, flags):
    o = ctypes.create_string_buffer(32)
    lib.compress(cv, m, flags, o)
    return o.raw


tag = open('tag', 'rb').read()
if len(tag) == 64:   # the item's block alone: the tags span (19) and anchor (17) go in its third limb; epochs of 2^12 blocks
    tag += b''.join(tag[:16] + struct.pack('<Q', t) + tag[24:] for t in (19, 17)) + struct.pack('<I', 14)
    open('tag', 'wb').write(tag)
IT, SP, AN = (compress(None, tag[64 * i:64 * i + 64], 1) for i in range(3))
depth = struct.unpack('<I', tag[192:196])[0]
h_it = lambda a, b: compress(IT, a + b, 10)


def sh(*a, env={}, ok=(0,)):
    r = subprocess.run(a, capture_output=True, text=True, env={**os.environ, **env})
    if r.returncode not in ok:
        raise SystemExit(f'{a}: {r.stdout}{r.stderr}')
    return r.stdout


def formats():
    reg = [l for l in open('reg.txt').read().split('\n') if l.split()[:1] in (['net'], ['branch'])]
    reg.append('leaf ' + sh(BIN + 'prove-ranked', 'f', 'batch.kf').strip())
    table, below = {}, {'batch': []}
    for n, (kind, rank, g, child, shape) in FORMATS.items():
        open('reg.txt', 'w').write('\n'.join(reg) + '\n')
        table[n] = table['W1'] if kind == 'm' and n != 'W1' else 11 + len(table)
        below[n] = below[child] + [child] * (child != 'batch')
        a = [BIN + 'compile-ranked' + HOOKS, kind, child + ('.kf' if child == 'batch' else '.fm'), n + '.pg', 'tag']
        open(n + '.fm', 'w').write(f'{rank} {g} 4 {shape} {16 + 37 * (kind != "m")} {table[n]} {n}.pg\n'
                                   + ''.join(f'tab {table[k]} {k}.pg\n' for k in below[n]))
        r = sh(*a, env=FREE)
        while 'calls' not in (v := sh(BIN + 'compile-ranked' + HOOKS, 'm', n + '.fm', n + '.check', 'tag', env={'DUMP': n + '.pads', 'DEL': '-1'}, ok=(0, 7))):
            r = sh(*a, env={'PADS': n + '.pads', **FREE})   # the pads depend on the verifier, which depends on the program
        if FREE:
            sh(*a, env={'PADS': n + '.pads'} if kind != 'm' else {})
        if HOOKS:   # the loop above tests the pads, which a verifier with a check left out does not do
            sh(BIN + 'compile-ranked' + HOOKS, 'm', n + '.fm', n + '.check', 'tag')
        reg += [f'fmt {n}.fm', 'check ' + sh(BIN + 'prove-ranked', 'd', n + '.check').strip()]
        if HOOKS:
            continue   # the prover refuses such programs
        bits = min(float(x.split()[0]) for x in sh(BIN + 'prove-ranked', 'f', n + '.fm', env={'BITS': '1'}).split('bits ')[1:])
        print(f'{n}: rank {rank}, {1 << g} x {r.split()[2]} calls, {shape}, {bits:.2f} bits, verifier {v.split()[2]} calls', flush=True)
    open('reg.txt', 'w').write('\n'.join(reg) + '\n')


class Anchor:
    """an anchor whose span holds the given older anchors"""
    def __init__(s, epoch, older):
        s.at = {a: i for i, a in enumerate(older)}
        s.levels, row = [], list(older)
        for _ in range(depth):
            row += [bytes(32)] * (len(row) & 1)   # an empty subtree has root 0
            s.levels.append(row)
            row = [compress(SP, row[i] + row[i + 1], 10) for i in range(0, len(row), 2)]
        s.opening = epoch.to_bytes(32, 'little') + os.urandom(64) + row[0]
        s.value = compress(compress(AN, s.opening[:64], 0), s.opening[64:], 10)

    def near(s, a):
        """the bits (path, then p) and the siblings for the anchor a"""
        if a == s.value:
            return 0, bytes(32 * depth)
        i = s.at[a]
        return i | 1 << depth, b''.join(row[i >> j ^ 1] for j, row in enumerate(s.levels))


def chain(words):
    c = [bytes(32)]
    for w in words:
        c.append(h_it(c[-1], w))
    return c


procs = {}


def ask(n, line):
    if n not in procs:  # the first time of each format includes its start
        procs[n] = subprocess.Popen([BIN + 'prove-ranked', n + '.fm', n + '.check', n + '.pads'], stdin=subprocess.PIPE,
                                    stdout=subprocess.PIPE, text=True)
        assert procs[n].stdout.readline() == 'ready\n'
    procs[n].stdin.write(line + '\n')
    procs[n].stdin.flush()
    while (r := procs[n].stdout.readline().split())[0] not in ('ok', 'bad'):
        pass
    return r[0] == 'ok', float(r[1]), int(r[3])


times = {}


def prove(n, x, statement=None):
    open(n + '.in', 'wb').write(x)
    start = time.perf_counter()
    ok, ms, _ = ask(n, f'p {n}.in {n}.proof')
    assert ok, n
    times.setdefault(n, []).append((ms, 1000 * (time.perf_counter() - start)))
    p = open(n + '.proof', 'rb').read()
    assert statement is None or p[:32] == statement
    return p


# A node is (groups in the order pushed, anchor, statement | proof); a group is (key, D, S).
word = lambda g: h_it(g[1], g[2])
statement = lambda groups, an: h_it(chain(map(word, groups))[-1], an.value)


def base(k, b, n, an):
    body, lift = b[:-66 * n], b[-66 * n:]
    x, groups = body + an.opening + b'\xff' * (n // 8), []
    for i in range(0, n, 8):
        s = [lift[66 * j:66 * j + 64] for j in range(i, i + 8)]
        near = [an.near(y[32:]) for y in s]
        x += struct.pack('<8H', *(t for t, _ in near)) + b''.join(y + p for y, (_, p) in zip(s, near))
        groups += [(8 * (i + j) + k, y[:32], b[64 * (i + j) + 32:64 * (i + j) + 64]) for j, y in enumerate(s)]
    return groups, an, prove('Bs', x, statement(groups, an))


def merge_input(kids, an, rising, keep=lambda g: True):
    x, stacks = an.opening, []
    for groups, a, p in kids:
        c = chain(map(word, groups))
        t, path = an.near(a.value)
        x += c[-1] + a.value + t.to_bytes(16, 'little') + path + p[32:]
        stacks.append((list(groups), c))
    out, steps, top = [], [], 0   # top: the stack that the register c holds; the other is in d
    while stacks[0][0] or stacks[1][0]:
        ends = [s[0][-1][0] if s[0] else None for s in stacks]
        k = 1 if ends[0] is None else 0 if ends[1] is None else int((ends[1] > ends[0]) == rising)
        g = stacks[k][0].pop()
        stacks[k][1].pop()
        steps.append((1 + (k != top) | 4 * keep(g), stacks[k][1][-1] + word(g)))
        out += [g] * keep(g)
        top = k
    return x, steps, out


def lay(x, steps, Z):
    steps = steps + [(0, bytes(64))] * (Z - len(steps))
    for i in range(0, Z, 32):
        x += sum(t << 4 * j for j, (t, _) in enumerate(steps[i:i + 32])).to_bytes(16, 'little')
        x += b''.join(y for _, y in steps[i:i + 32])
    return x


def block():
    n = 8 << struct.unpack('<2I', open('batch.kf', 'rb').read(8))[1]
    bs = [open(f, 'rb').read() for f in sorted(glob.glob('b[0-9]*'))]
    first = Anchor(1, sorted({b[-66 * n + 66 * i + 32:][:32] for b in bs for i in range(n)}))
    second = Anchor(2, [first.value])
    level = [base(k, bs[k % len(bs)], n, first) for k in range(8)]
    for r, (name, an) in enumerate((('M2', first), ('M3', second), ('M4', second))):
        nxt = []
        for i in range(0, len(level), 2):
            x, steps, out = merge_input(level[i:i + 2], an, r % 2 == 0)
            x = lay(x, steps, 2 * n << r)
            nxt.append((out, an, prove(name, x, statement(out, an))))
        level = nxt
    groups, an, p = level[0]
    open('merged.in', 'wb').write(x)
    open('list', 'wb').write(b''.join(g[1] + g[2] for g in reversed(groups)))
    open('anchor', 'wb').write(an.value)
    for w in FORMATS:
        if FORMATS[w][0] == 'm':
            prove(w, p)


formats()
if not runs:
    sys.exit()
for _ in range(runs):
    block()
for n in FORMATS:
    c = [ask(n, f'c {n}.proof') for _ in range(5)]
    ok, _, flips = ask(n, f'c {n}.proof 50')
    print(f'{n}: {os.path.getsize(n + ".proof")} bytes with its statement, accepted {ok}, flips accepted {flips} of 50;',
          f'prove {statistics.median(t[0] for t in times[n]):.0f} ms, elapsed {statistics.median(t[1] for t in times[n]):.0f} ms, check {statistics.median(x[1] for x in c):.1f} ms')
groups, end, t = open('list', 'rb').read(), ctypes.create_string_buffer(32), []
for _ in range(21):
    start = time.perf_counter()
    lib.chain(IT, groups, ctypes.c_long(len(groups) // 64), end)
    t.append(time.perf_counter() - start)
print(f'hashing the list of {len(groups) // 64} groups adds {1000 * statistics.median(t):.1f} ms to a check of the wrap')
# cheats on the last merge: the prover refuses the witness, and a proof forced from it is rejected
x, step = open('merged.in', 'rb').read(), 16 + 32 * 64
for name, at, bit in (('a step pushes without a pop', len(x) - step + 15, x[15 - step] & 0x30),
                      ('a step pops after an idle step', len(x) - step, x[-step] & 7), ('a popped word is changed', len(x) - 1, 1),
                      ('a step opens both stacks', len(x) - step, ~x[-step] & 3), ('a child has another anchor', 128 + 32, 1),
                      ('the epoch has more than 64 bits', 8, 1)):
    open('cheat.in', 'wb').write(x[:at] + bytes([x[at] ^ bit]) + x[at + 1:])
    made = ask('M4', 'p cheat.in cheat.proof')[0]
    subprocess.run([BIN + 'prove-ranked-hooks', 'M4.fm', 'M4.check', 'M4.pads'], input='p cheat.in cheat.proof\n', text=True,
                   env={**os.environ, 'FORCE': '1'}, capture_output=True, check=True)
    print(f'{name}: proved {made}, forced proof accepted', ask('M4', 'c cheat.proof')[0])
# forgeries for the merged form: forged-N.in, .list and .anchor break only check N, with a foreign group or anchor
foreign, anchor = os.urandom(64), open('anchor', 'rb').read()
w, rest = h_it(foreign[:32], foreign[32:]), os.urandom(32)
last = lambda bits, *words: x[:15 - step] + bytes([bits]) + x[16 - step:-64 * len(words)] + b''.join(words)
keep, other = x[15 - step] & 15, Anchor(3, [os.urandom(32)]).opening
child = (len(x) - 128 - len(groups) // 64 // 32 * step) // 2
lifted = lambda p: other + b''.join(c[:64] + (p << depth).to_bytes(16, 'little') + c[80:] for c in (
    x[128:128 + child], x[128 + child:128 + 2 * child])) + x[128 + 2 * child:]
moved = compress(compress(AN, other[:64], 0), other[64:], 10)
for n, y, listed, a in ((31, lifted(1), groups, moved), (32, lifted(0), groups, moved),
                        (36, last(keep | 0x50, rest + w), foreign + groups[64:], anchor),
                        (37, last(keep | 0x60, rest + w), foreign + groups[64:], anchor),
                        (38, last(0x50, h_it(rest, w) + rest, rest + w), foreign + groups[128:], anchor),
                        (39, last(keep | 0x40, rest + w), foreign + groups[64:], anchor)):
    for suffix, data in ('in', y), ('list', listed), ('anchor', a):
        open(f'forged-{n}.{suffix}', 'wb').write(data)
for p in procs.values():
    p.communicate()
