#!/usr/bin/env python3
"""Computes the sizes and times of Appendix E from the design's constants and the measured times of single steps."""
import os, re, sys
from math import ceil, log2
from statistics import median
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'times'))
from measured import Times

# Measured inputs, in seconds, from the default build.
year, steps, trees, slow_trees = (Times(x) for x in ('year_cap', 'steps_cap', 'trees_cap', 'trees_noifma'))
per_value = lambda t, word: 1e-6 * median(t.find(word + r' ([\d.]+)'))
m = dict(seg_pair=year['W: local Seg, 2 indices'] / 1e3, seg_one=year['W: local Seg, 1 index'] / 1e3,
         bind=year['Bind, new segment'] / 1e3, file_test=1e-6 * median(year.find(r'test ([\d.]+) us a value')),
         name=sum(steps['chunk of 3,600: ' + k] for k in ('coefficients', 'test CI', 'name')) / 3600e3,
         ext2=trees['wallet: Ext2'] / 1e3, seg3=trees['service: Seg3'] / 1e3, seg2=trees['service: Seg2'] / 1e3,
         ext3_year=median(trees.find(r'mode W: \d+ nodes ([\d.]+) s')),
         sort=per_value(trees, 'sort'), list_hash=per_value(trees, 'list hash'), tree=per_value(trees, ' tree'),
         tree_batched=per_value(trees, 'batched'),
         tree_no_ifma=per_value(slow_trees, ' tree'))
with open(os.path.join(HERE, 'models', 'builder_network.out')) as f:
    m['builder'] = [float(x) / 1e3 for x in re.findall(r'time per payment ([\d.]+) ms', f.read())[-2:]]
BLOCK, E, G, WORD = 75, 4096, 128, 32
YEAR = 365.25 * 86400
EPOCHS = round(YEAR / (E * BLOCK))
LOADS = (100, 50000)                                   # transactions per second
pay = [r * E * BLOCK for r in LOADS]                   # payments per epoch
n = [4 * x for x in pay]                               # recorded values per epoch
HASH = m['tree'] / (4 / 9)                             # a tree has 1/3 leaf and 1/9 node per value
STREAM, BUCKET, COMMITMENT = 1805, 3712, 256 * WORD


def size(b):
    unit = min(int(log2(max(b, 1)) / log2(1000)), 5)
    return f'{b / 1000**unit:.3g} ' + ['B', 'kB', 'MB', 'GB', 'TB', 'PB'][unit]


def time(s):
    for limit, div, unit in [(1e-3, 1e-6, 'us'), (1, 1e-3, 'ms'), (3600, 1, 's'), (8 * 86400, 3600, 'h'), (YEAR / 2, 86400, 'days')]:
        if s < limit:
            return f'{s / div:.3g} {unit}'
    return f'{s / YEAR:.3g} years'


def row(name, values, show):
    print(f'  {name}: ' + ' / '.join(show(v) for v in values))


plain = lambda x: f'{x:.4g}'
print(year.machine)
print(f'Pairs are for {LOADS[0]} / {LOADS[1]:,} transactions per second. A year has {EPOCHS} epochs.')
row('values per epoch', n, plain)

print('Rule FX: the window holds one word per recorded value for E + l blocks')
for e, lag in [(E, E), (E, E // 4), (2 * E, E)]:
    row(f'E = {e}, l = {lag}, {int(YEAR / (e * BLOCK) + .5)} reads a year', [x * WORD * (e + lag) / E for x in n], size)

print('Residue evidence')
row('stream', [x * STREAM for x in pay], size)
files = [x * WORD + x / BUCKET * COMMITMENT for x in n]
depth = [round(log2(x / BUCKET)) for x in n]
labels = [x * d / 8 for x, d in zip(n, depth)]
row('evidence file', files, size)
row('checking it', [x * m['file_test'] for x in n], time)
row('class labels', labels, size)
row('rebuilding the buckets from labels', [x * m['name'] for x in n], time)
# A mean of 3,780 values leaves five standard deviations below the 4,095 that a column holds.
row('names only, if validators cut the buckets', [2**ceil(log2(x / 3780)) * WORD for x in n], size)
row('buffer of values', [x * WORD for x in n], size)
row('labels and files, as a share of the stream', [labels[0] / pay[0] / STREAM, files[0] / pay[0] / STREAM], lambda x: f'{x:.1%}')
row('bucket and path', [BUCKET * WORD + ceil(d / 2) * 3 * WORD for d in depth], size)
row('service per note and epoch, long runs', [m['seg_pair'] / 2], time)
row('restoring a year: files', [EPOCHS * x for x in files], size)
row('restoring a year: stream', [EPOCHS * x * STREAM for x in pay], size)
row('10,000 dust notes per epoch', [1e4 * (BUCKET * WORD + 8 * 3 * WORD)], size)
row('the same, time', [1e4 * (m['seg_one'] + m['bind'])], time)
row('mode H in the tenth year: reads, and the time of the service', [3 * 10 * EPOCHS, 3 * 10 * EPOCHS * m['seg_pair'] / 2], plain)
row('proving a year of history again, core-seconds', [EPOCHS * x * b for x, b in zip(pay, m['builder'])], lambda x: f'{x:.2g}')

print('Profile N')
levels = lambda values: ceil(log2(ceil((values + 3) / 3)) / 2)
D, t, w = [levels(x) for x in n], (4, 5), (3, 2)
print(f'  depth {D[0]} / {D[1]}; depth 14 holds {3 * 4**14:.2g} values, or {3 * 4**14 // (4 * E * BLOCK)} transactions per second')
row('leaf and path', [(4 + 3 * d) * WORD for d in D], size)
fast, slow, worst = (m['sort'] + m['list_hash'] + m[k] for k in ('tree_batched', 'tree', 'tree_no_ifma'))
row('validator per payment: batched, plain, without IFMA', [4 * fast, 4 * slow, 4 * worst], time)
for name, c in [('batched', fast), ('plain', slow), ('without IFMA', worst)]:
    row(f'tree per epoch, {name}', [x * c for x in n], time)
    row(f'replay per year, {name}', [EPOCHS * x * c for x in n], time)
row('extra state', [1.25 * x * WORD for x in n], size)
top = [x / 3 / 4**k for x, k in zip(n, t)]
row('top', [x * WORD for x in top], size)
row('tops per year', [EPOCHS * x * WORD for x in top], size)
row('checking the top', [x / 3 * HASH for x in top], time)
row('buffer', [x * WORD * (1.5 * E + G) / E for x in n], size)
row('hashing the values', [x * m['list_hash'] for x in n], time)
row('sorting and hashing them', [x * (m['sort'] + m['list_hash']) for x in n], time)
path = [(4**(k + 1) - 1) / 3 * HASH for k in t]
row('bottom of a path', path, time)
row('values near a nullifier', [(3 * 4**k + 1) * WORD for k in t], size)
count = [ceil(EPOCHS / x) for x in w]
row('steps in a year', count, plain)
row('local work per note and year', [y + EPOCHS * x for y, x in zip([m['ext3_year'], count[1] * m['ext2']], path)], time)
row('service per note and epoch', [m['seg3'] / 3, m['seg2'] / 2], time)
row('archive per year', [EPOCHS * x * WORD for x in n], size)
one = 4 * E * BLOCK
print(f'  one transaction per second: {size(one * WORD)} of values, sorted and hashed in {time(one * slow)}')
full = min(8192, int(5.5e7 / (E + 192))) * (E + G) * BUCKET
print(f"  an epoch at K0's limit: {full:.3g} values, depth {levels(full)}, {size(full * WORD)}, {time(full * fast)} to {time(full * worst)}")

NU, RHO, M = .055, (.008, .032), 1000                  # allowances for a step and for two paths, above the measured times
assert NU > max(trees['wallet: Ext3'], trees['wallet: Ext2']) / 1e3 and all(r > 2 * x for r, x in zip(RHO, path))
print(f'The fixed schedule, with nu = {time(NU)} and rho = {time(RHO[0])} / {time(RHO[1])}')
row('wait at Build and Prove, one cell', [3 * NU], time)
row('staying current, per note and year', [EPOCHS / x * 2 * NU + EPOCHS * r for x, r in zip(w, RHO)], time)
row('five years under a new key, M = 1,000', [M * NU * ceil((5 * EPOCHS + 1) / x) for x in w], time)
row('a restore of five years', [M * (NU * ceil((5 * EPOCHS + 1) / x) + 5 * EPOCHS * r) for x, r in zip(w, RHO)], time)

print('Profile N+')
chunk = (4**5 - 1) // 3
row('naming per value', [m['name']], time)
row('hashing chunks per value; per payment, beyond naming', [HASH * chunk / 1024, 4 * (HASH * chunk / 1024 - m['name'])], time)
per_block = 4 * LOADS[0] * BLOCK
row('chunk roots and names per epoch', [E * WORD * ceil(per_block / k) for k in (1024, BUCKET)], size)
print(f'  path {16 * 3 * WORD} B')
for d in (11, 13):
    chunks = 4**d // (E + 192)
    print(f'  depth {5 + d}: {chunks} chunks per block, {chunks * 1024 // (4 * BLOCK)} transactions per second')
