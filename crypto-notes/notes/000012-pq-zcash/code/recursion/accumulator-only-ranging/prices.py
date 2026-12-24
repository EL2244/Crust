#!/usr/bin/env python3
"""The prices of Sections G.2 and G.4: the counts of the page, times the rates in kernel_times.out.

A step's time is the sum over its phases of the least time in any repeat. Other times are medians over the repeats.
Output in prices.out."""
import os, re
from math import ceil, log2
from statistics import median

runs = {}
for block in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kernel_times.out')).read().split('== ')[1:]:
    runs.setdefault(block.split('\n')[0], []).append(block)
number = lambda run, pattern: median(float(re.search(pattern + r' ?([\d.]+)', text).group(1)) for text in runs[run])
phases = lambda text: [float(x) for x in re.search(r'phase minima [\d.]+:(.*)', text).group(1).split()[1::2]]
step = lambda shape: sum(map(min, zip(*map(phases, runs['fold ' + shape]))))
UNIT = 14000                       # bits in a unit
RATES = 0.030, 0.065               # ms to prove one unit, low and high, from code/short-proofs/blake3-leaf-proof/rates/rates.out
calls = lambda size: ceil(size / 64)
span = lambda pair, digits=1: f'{pair[0]:.{digits}f}-{pair[1]:.{digits}f}'

print('G.2, the fold')
COLUMN, D = 162 * 2048, 162
bare, union = step('MODE=0,NSET=0'), step('MODE=2,NSET=3')
binary = (bare - step('MODE=0,NSET=0,NKB=9')) / 8
ranged = (step('MODE=0,NSET=0,NKB=9,NFQ=11') - step('MODE=0,NSET=0,NKB=9')) / 8
print(f'  step: {bare:.0f} ms without sets, {union:.0f} with a named union, {step("MODE=0,NSET=3"):.0f} with three named'
      f' evaluations, {step("MODE=1,NSET=2"):.0f} with a pending output')
print(f'  two limbs: {step("MODE=0,NSET=0,LIMB=2") - bare:.0f} and {step("MODE=2,NSET=3,LIMB=2") - union:.0f} ms more;'
      f' decider {number("fold MODE=2,NSET=3", "decide"):.0f} ms, or {number("fold MODE=2,NSET=3,LIMB=2", "decide"):.0f};'
      f' a pending commitment {number("fold MODE=1,NSET=2", "handle"):.1f} ms more,'
      f' or {number("fold MODE=1,NSET=2,LIMB=2", "handle"):.1f}')
print(f'  one more column: {ranged:.2f} ms range-checked, {binary:.2f} ms binary')
room = 17 * COLUMN / UNIT
print(f'  the 17 binary columns hold {room:.0f} units, {span([room * r for r in RATES], 0)} ms at those rates')
K, F = 18, 21                      # bytes of an element of K and of F
child = {'names of the pages, two chains': 2 * calls(32 + 67 * 36 / 8),
         'instance': calls(2 * 32 + 42 * 41 + (11 + 14 + 1 + 10 + 4) * K + 12 * F + 6 * 40),   # ten challenges alpha
         'sumcheck rounds': 11 * calls(5 * K + 2 * F) + 14 * calls(5 * K), 'values y': calls(42 * F),
         'challenges over K': calls((1 + 10 + 2 + 24 + 2 + 25) * K), 'folding challenges': calls(30 * 35 + 12 * 32)}
print(f'  calls to verify one child: {sum(child.values())}', child)
digits, bits = (16 + 1) * 18 * D, 36 * D + 67 * 36
pages = 2 * (8 + 4) * D * 36
hashes = calls(32 + 67 * 36 / 8) + calls(2 * 41 + 8 + 40) + calls(40 + 36 + 2 * F) + 2
units = (2 * digits + bits + pages) / UNIT + hashes
time = [(union - bare) / 3 + (digits + bits) / COLUMN * ranged + hashes * (UNIT / COLUMN * binary + r) for r in RATES]
print(f'  a name: {digits + bits} range-checked cells, {(2 * digits + bits) / 1000:.0f} kbit; pages {pages / 1000:.0f} kbit;'
      f' {hashes} calls; {units:.0f} units; slots {(union - bare) / 3:.1f} ms; in all {span(time)} ms')
print(f'  three names in a step of their own: {span([(union + room * r) / 3 for r in RATES], 0)} ms each')
make = [number(run, 'digits') + number(run, r'\+ commit') + number(run, 'name stages')
        for run in ('fold MODE=2,NSET=3', 'fold MODE=2,NSET=3,LIMB=2')]
tree = number('product_tree', 'roots')
print(f'  digits, commitment and name of a set: {make[0]:.1f} ms, or {make[1]:.1f} with two limbs;'
      f' multiplying out a list {tree:.0f} ms')
for limbs, cost in zip(('one limb', 'two limbs'), make):
    print(f'  between strangers, {limbs}: {span([t + cost for t in time])} ms, from the list {time[1] + cost + tree:.0f}')
new = 8192 * 8 * 36 / UNIT
print(f'  a new set: {new:.0f} units; a union {3 * units + new:.0f}, or {units + new / 3:.0f} per name')

print('G.4, the seal')
b, ring = 332, 64
cell = lambda bound: ceil(log2(bound)) + 1                      # bits of a signed cell
product = 32 * (9 + cell((32 * 166 ** 2 + 166) / (b - 1)))      # a product mod p: its digits, and H
row = ring * (9 + cell(64 * 32 * 166 * 2 ** 16 / (b - 1)))      # a row sum of the evaluation, and H
per_seal = {'z': 4096 * ring * 17, 't': 230 * ring * 13,
            'quotients by q': 23 * ring * cell(4096 * ring * 2 ** 16) + 18 * ring * cell(230 * ring * 2 ** 12),
            'evaluation': 128 * product + 65 * row}
per_column = {"C'": 18 * ring * 32, 'stages': ring * (4 * 27 + 2 * 20 + 2 * 16),
              'their quotients': ring * (4 * cell(9216 * 15) + 2 * cell(6912) + 2 * cell(2560)),
              'y and c': ring * (9 + 3), 'products': 2.5 * product}
print('  bits per seal', per_seal, '\n  bits per column', per_column)


def seal(names):
    """Bits in the lattice equations and hash calls of one seal: half the names are imports, half outputs of unions."""
    k = names + 1
    count = {'names': k * calls(32 + 256), 'u2': calls(k * (32 + 72) + 32), 'challenges': calls(72 + 24 * k),
             'nodes': names // 2 * (2 * calls(8 + 5 * 32) + 3 * calls(8 + 3 * 32)), 'traversal': calls(5 * names),
             'u0, u1, receipt': 3 + 2 + calls(8 + 6 * 32)}
    return sum(per_seal.values()) + k * sum(per_column.values()), count


def record(run):
    """Units and bits to run a verifier record, from the counts of the kernel's verifier. The weights of the rows go
    into a second product tree, which we count like the first."""
    parts = [tuple(map(int, m)) for m in re.findall(r'calls (\d+) bytes \d+ GF (\d+) FP (\d+)', runs[run][0])]
    hashed, binary, prime = (sum(p[i] for p in parts) + parts[-1][i] for i in range(3))
    return hashed + (192 * binary + 152 * prime) / UNIT, 2 * 152 * prime


native = lambda what: number('seal', what + ':')
bits, count = seal(56)
print(f'  a full seal: {bits / 1e6:.2f} Mbit = {bits / UNIT:.0f} units, and {sum(count.values())} calls', count)
VERIFY = 1466                      # calls to verify our BLAKE3 wallet proof
result = {}
for label, seals, names, run, own in (('four full seals', 4, 56, '10 4 5 236 3', 0), ('four half-full', 4, 28, '10 4 5 124 3', 0),
                                      ('one full seal', 1, 56, '9 1 5 65 3', 0), ('four full, own step', 4, 56, '10 4 5 236 3', 1),
                                      ('one full, own step', 1, 56, '9 1 5 65 3', 1)):
    run = 'discharge ' + run
    bits, count = seal(names)
    extra, bridged = record(run)
    units = seals * (bits / UNIT + sum(count.values())) + extra + own * VERIFY
    rate = number(run, r'=GKR [\d.]+ \(') / 1e6
    sealer = seals * (native('powers of zeta, per seal') + native('combination, per seal')
                      + (names + 1) * (native('zeta, per column') + native('t, per column')))
    prime = number(run, '=FP') + number(run, 'alpha,gam,s')
    trees = seals * bits * rate, number(run, '=GKR')            # for the bits counted, and as the kernel pads them
    time = [(sealer + prime + tree + bridged * rate + units * r) / (seals * names) for tree, r in zip(trees, RATES)]
    result[label] = time
    print(f'  {label}: record {extra:.0f} units; per name {units / seals / names:.0f} units, {span(time)} ms'
          f' (sealer {sealer / seals / names:.2f}, prime field {prime / seals / names:.2f},'
          f' trees {span([(t + bridged * rate) / seals / names for t in trees], 2)})')
make = native('digits of one set') + native('one pass over A') + native('name stages')
ev = 2 * calls(8 + 32 + 72 + 2 * 32) + 3 * product / UNIT       # its node, logged and listed, and three products
print(f'  creating a name {make:.1f} ms; an Ev record {ev:.1f} units, {span([ev * r for r in RATES])} ms,'
      f' and {native("term of Qt"):.1f} ms for its term of Qt;'
      f' a List record in the circuit {calls(8192 * 32) + 8192 * product / UNIT:.0f} units')
check = native('received set')
print(f'  a set travels as {4096 * ring * 9 / 8000:.0f} kB, with {(23 * 40 + 18 * 32) * ring / 8000:.0f} kB for C and C\';'
      f' a check {check:.2f} ms, 6 of them {6 * check:.1f}, 28 of them {28 * check:.1f}')
for label in 'four full seals', 'four half-full':
    print(f'  between strangers, {label}: {span([t + 6 * check for t in result[label]])} ms in a tree,'
          f' {span([t + 28 * check for t in result[label]])} in a chain')
print(f'  A takes {23 * 4096 * ring * 5 / 1e6:.0f} MB, one pass {native("one pass over A"):.1f} ms')
