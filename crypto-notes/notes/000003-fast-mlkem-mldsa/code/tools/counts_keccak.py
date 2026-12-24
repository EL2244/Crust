"""Prints the counts of writeup/keccak.md and of the Keccak sections of the README, from the assembly, the plans and the
generator: python3 tools/counts_keccak.py."""
import glob
import os
import re
import sys
from collections import Counter
from fractions import Fraction
from math import comb

os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
sys.path.insert(0, 'gen')
from a64 import A64
from core import File
from keccak import LANES, RHO, pi
from keccak_x86 import place
from lone_a64 import Lone
from rounds_a64 import GENERAL, TURN


def loop(file, label):
    """The instructions from the label to the branch back to it."""
    text = open(f'asm/{file}.S').read().split(f'\nL{label}:\n')[1].split(f'L{label}\n')[0]
    return [(l + '.').split(None, 1) for l in text.split('\n') if l.startswith('  ') and not l.strip().startswith(('.', '/*'))]


print('x86-64, per loop: rounds, vector operations (three-input), copies, loads, stores')
for file, name, rounds in ('avx512', 8, 2), ('avx512', 4, 2), ('avx512y', 4, 2), ('zen', 8, 2), ('zen', 4, 2), ('avx512', 1, 3), ('avx2', 4, 2):
    code = [(op, a) for op, a in loop(f'x86_64/keccak_{file}', f'keccak_permute{name}_{file}_round') if op[0] == 'v']
    moves = [a.split(', ') for op, a in code if op.startswith('vmovdq')]
    loads, stores = (sum('(' in m[i] for m in moves) for i in (0, -1))
    print(f'  permute{name}_{file}:', rounds, len(code) - len(moves), f'({sum(op == "vpternlogq" for op, _ in code)})',
          len(moves) - loads - stores, loads, stores)

# Two rounds return every lane to its register, and chi overwrites the registers of its inputs.
for step in 0, 1:
    for y in range(5):
        assert {place(step, *l) for l in LANES if pi(*l)[1] == y} == {place(step + 1, x, y) for x in range(5)}

# pi takes the lines x = r + ay to the lines of slope 1 / (2a + 3), and those with a = 1 to rows.
lines = lambda a: {frozenset(((r + a * y) % 5, y) for y in range(5)) for r in range(5)}
moved = lambda a: {frozenset(pi(*p) for p in line) for line in lines(a)}
assert [moved(a) == lines(b) for a, b in ((2, 3), (3, 4), (4, 1))] == [True] * 3 and all(len({y for _, y in l}) == 1 for l in moved(1))

cost = lambda less: sum(3 if n % 8 else n > 0 for n in ((r - less) % 64 for r in RHO.values()))
print('AVX2, instructions for rho with offsets lowered by 0, 28, 36:', cost(0), cost(28), cost(36),
      '; least sum over two rounds', min(cost(a) + cost(64 - a) for a in range(64)))

print('AArch64, per round: general registers', len(GENERAL), '; lanes of rotation zero', [p for p, t in enumerate(TURN) if not t])
for tag in 'neon', 'sha3', 'v2':
    code = Counter(op for op, _ in loop(f'aarch64/keccak_{tag}', f'fastpq_keccak_absorb_{tag}_first'))
    print(f'  one state, {tag}: {sum(code.values()) / 2} instructions, {sum(code[o] for o in ("eor", "eon", "bic", "orn")) / 2} logical, {code["ror"] / 2} ror')
for tag, rounds in ('neon', 1), ('sha3', 2), ('v2', 2), ('apple', 2):
    code = loop(f'aarch64/keccak_{tag}', f'fastpq_keccak_run3_{tag}_first')
    n = Counter(op for op, _ in code)
    print(f'  three states, {tag}:', *(f'{n[o] / rounds:g} {o},' for o in ('xar', 'rax1', 'bcax', 'eor3', 'ror')),
          sum(a[0] == 'v' for _, a in code) / rounds, 'on vectors')

file = File(A64(False, 'neon'), 'count', '')
f = file.function('count', '')
lone = Lone(file, f, f.args(1)[0])
start = len(f.blocks[-1].code)
lone.rounds(2)
code, alive, most = f.blocks[-1].code[start:], {*lone.c, lone.state, lone.constants}, 0
for ins in reversed(code):
    most = max(most, len(alive | set(ins.writes)))
    alive = alive - set(ins.writes) | set(ins.reads)
print('interleaved permutation:', most, 'registers,', sum(i.op == 'ror' for i in code) / 2, 'ror a round')

plans = open('c/plans.h').read()


def calls(name):
    """The widths of the calls of a plan: 0 for a permutation interleaved with a row."""
    body = re.search(rf'#define {name} \\\n((?:.*\\\n)*.*)', plans)[1].strip()
    if body.startswith('PLAN_'):
        return calls(body)
    found = re.findall(r'\b(RUN\((\d), \d+, (\d+)|CHAIN(\d)\(\d+, (\d+)|LONE\(|\w+_WITH\()', body)
    return [w for m, a, n, b, k in found for w in ([int(a)] * int(n) if a else [int(b)] * int(k) if b else [int(m[0] == 'L')])]


print('ML-KEM-768: blocks of H(ek)', 1184 // 136 + 1, ', of J', (32 + 1088) // 136 + 1, ', of H(ek) after rows 0 and 1:', 384 // 136, 768 // 136)
for target in 'avx2', 'avx512y', 'avx512', 'zen', 'neon', 'sha3', 'apple':
    print(f'  {target}:', *(f'{o} ' + ''.join(map(str, calls(f'PLAN_{target}_kem3_{o}'))) for o in ('keygen', 'encaps', 'decaps')))
p = Fraction(3329, 4096)
short = sum(comb(336, i) * p ** i * (1 - p) ** (336 - i) for i in range(256))
print(f'  an entry of the matrix needs more than three blocks once in {float(1 / short):.0f}')



def steady(l, serial, width, pool, attempts=10000):
    """fill and ride of c/mldsa.inc: blocks of masks made beside the serial calls, and further calls, in a mean attempt."""
    begun = made = beside = more = 0
    blocks = 5
    for _ in range(attempts):
        if made < l and blocks < 5:
            more, made, blocks = more + 5 - blocks, begun, 5
        while made < l:
            made = begun = begun + (pool if l - made > width else width)
            more += 5
        for _ in range(serial):
            if blocks == 5 and begun < 2 * l + width - 2:
                begun, blocks = begun + width - 1, 0
            if blocks < 5:
                beside, blocks = beside + width - 1, blocks + 1
                made = begun if blocks == 5 else made
        begun, made = begun - l, made - l
    return f'{beside / attempts:.1f} blocks beside, {more / attempts:.1f} further calls'


q = 8380417
for name, k, l, tau, eta, bits, m, tilde in (44, 4, 4, 39, 2, 18, 44, 32), (65, 6, 5, 49, 4, 20, 16, 48), (87, 8, 7, 60, 2, 20, 16, 64):
    serial, need = (64 + k * 32 * (m - 1).bit_length()) // 136 + 2, l * -(-32 * bits // 136)
    ok = lambda g: (1 - (2 * tau * eta + 1) / (2 * g)) ** 256
    a = ok(2 ** (bits - 1)) ** l * ok((q - 1) // (2 * m)) ** k
    pairs = 1 / (1 - (1 - a) ** 2)
    print(f'ML-DSA-{name}: {serial} serial calls an attempt; room for {3 * serial} or {2 * serial} of {need} blocks of masks; in pairs '
          f'{6 * serial} of {2 * need}, {pairs * a:.2f} of the serial calls, {2 * pairs - 1 / a:.2f} attempts wasted')
    print('  8, 4 and 3 states:', '; '.join(steady(l, serial, *w) for w in ((4, 8), (4, 4), (3, 3))))

length = lambda names: sum(len(open(n).readlines()) for n in names)
made = ['c/plans.h', 'c/plans_dsa.h', 'c/dsa_tables.h']
print('lines: C', length(set(glob.glob('c/*') + glob.glob('include/*')) - set(made)), 'and', length(made), 'generated; assembly',
      length(glob.glob('asm/*/*.S')), '; generator', length(set(glob.glob('gen/*.py')) - set(glob.glob('gen/*_test.py'))))
for architecture in 'x86_64', 'aarch64':
    text = ''.join(open(n).read() for n in glob.glob(f'asm/{architecture}/*.S'))
    bodies = re.findall(r'^FASTP_(?:LOCAL|STATIC) .*?^FASTP_END', text, re.M | re.S)
    sizes = sorted(len(re.findall(r'^  (?:[a-zF]|\.inst)', body, re.M)) for body in bodies)
    print(f'functions on {architecture}: {len(sizes)} with {sum(sizes)} instructions, {sum(n <= 75 for n in sizes)} of at most 75, '
          f'median {sizes[len(sizes) // 2]}, largest {sizes[-1]}')
