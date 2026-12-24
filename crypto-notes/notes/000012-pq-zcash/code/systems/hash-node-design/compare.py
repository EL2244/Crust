#!/usr/bin/env python3
# The tables of Appendix C of notes/systems/hash-node-design.md, and the bar charts of its main text.
# Times and sizes are read from the outputs of the three prototypes, which must come from one kind of machine.
import re
import sys
from math import ceil
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
LATTICE = HERE / '../lattice-node-design/times'
sys.path.insert(0, str(LATTICE))
from measured import Times, slim


def keyed(*files):
    "Lines of the form key, tab, value. Where two programs time the same thing under one key, the first value counts."
    out, machines = {}, set()
    for f in files:
        for line in (HERE / 'prototype' / f).read_text().splitlines():
            key, _, value = line.partition('\t')
            if key == 'machine':
                machines.add(value)
            elif re.fullmatch(r'[\d.]+', value):
                out.setdefault(key, float(value))
    return out, machines


h, machines = keyed(*('times/%s.out' % p for p in 'wallet tower blocks mldsa sync cell untuned no_gfni'.split()), 'sizes.out')
h['pay_bytes'], h['seal_bytes'] = h['version_object_bytes'], h['block_1_stamp_bytes']
l, stock, chain, year = Times('scenario_cap'), Times('scenario_stock'), Times('chain_cap'), Times('year_cap')
assert len(machines) == 1 and all(min(machines) in t.machine for t in (l, stock, chain, year)), 'one machine'
counts = (HERE / '../../shared/cell-prototype/counts.out').read_text()
cell_proof = int(re.search(r'896 blocks, (\d+) B', counts)[1])
cell_seal = int(re.search(r'seal (\d+) B', counts)[1])
CELL_BODY = 2250                       # Section A.6 of cell-design.md, with the KEM set L34
s = slim(l)                            # the step that shrinks a lattice proof for sending


def n(x):
    "Two decimals below 10, one below 100, a whole number from 100."
    return '{:,.0f}'.format(x) if x >= 99.95 else '%.1f' % x if x >= 9.995 else '%.2f' % x


def table(head, rows):
    print('| ' + ' | '.join(head) + ' |\n|' + ' --- |' * len(head))
    for row in rows:
        print('| ' + ' | '.join(c if isinstance(c, str) else '; '.join(map(n, c)) if isinstance(c, tuple) else n(c)
                                for c in row) + ' |')
    print()


def before(t): return t['WALLET c=1 new notes, before the signature']
def pay(t): return t['WALLET c=1 new notes, total with slim']
def old(t): return t['WALLET c=1 old notes, synced, total'] + slim(t)
def two_of_three(t): return before(t) + t['WALLET 2-of-3, after the signatures'] + slim(t)


l_seal = max(l.find(r'miner: seal +n .* (\d+) B'))
l_body = int(re.search(r'body (\d+) B stripped', l.text)[1])
l_bytes = median(chain.find(r'slim \(node \+ pack\).* (\d+) B'))   # lengths vary a little with the masks
l_check = chain['unslim'] + chain['decide'] + chain['admit']
l_each = chain['aggregator: pool test + Merge, a payment']
l_last = l['aggregator: last Merge + release, 7,685 roots'] + l['miner: seal 7,685 roots']
l_one = l['miner: release before the seal'] + l['miner: seal']
l_block = (l['validator: the same, batched'] + l['validator: roots to coefficients 7,685']
           + l['validator: seal check 7,685 roots'])
h_old = h['pay_old_before'] + h['pay_old_after']

print('machine:', min(machines), '\n')
table(['Wallet', 'Hash-node', 'Lattice-node', 'Cell'], [
    ['The reference payment, from new notes', h['pay_new'], pay(l), h['cell_pay_new']],
    ['The part of it after the approval', h['pay_new'], pay(l) - before(l), h['cell_pay_new']],
    ['From old notes: before the approval; after', (h['pay_old_before'], h['pay_old_after']), old(l), h['cell_pay_new']],
    ['Two cells; 60 cells', (h['two_cells'], h['cells60']), l['WALLET c=2 old notes, total'] + s, '–'],
    ['The bundle fact alone; the other facts alone', (h['b_alone'], h['facts_alone']),
     (l['host: Sig+Join (authority only) + release'] + s, before(l) + l['prover: Flush + release'] + s), '–'],
    ['A stranger checks and joins those two', h['join_stranger'], l['STRANGER joins proof and authority'] + s, '–'],
    ['2-of-3; 7-of-15', (h['t2of3'], h['t7of15']), two_of_three(l), '–'],
    ['ML-DSA-87, standard keys: new notes; 2-of-3', (h['mldsa_f_pay_new'], h['mldsa_f_2of3']), '–', '–'],
    ['ML-DSA-87, shared matrix seed: new notes; 2-of-3', (h['mldsa_s_pay_new'], h['mldsa_s_2of3']),
     (pay(stock), two_of_three(stock)), '–'],
    ['A change of fee; a renewal from old notes', (h['fee_change'], h['renewal']),
     (l['HOST fee change'] + s, l['HOST re-prove, old notes'] + s), '–'],
    ['Two co-payers: one who sends; one who joins', (h['copay2_each'], h['copay2_join']),
     (l['CO-PAYER, own half'] + 2 * s, l['CO-PAYER, own half'] + l['JOINER of two co-payers'] + s), '–'],
    ['A stranger joins two co-payers; three', (h['copay2_stranger'], h['copay3_stranger']),
     l['JOINER of two co-payers'] + s, '–'],
    ['Rerandomizing a version; an aggregate of 6', (h['rerandomize'], h['rerandomize_aggregate6']),
      l['anyone: rerandomise'] + s, '–'],
    ['A year of sync in mode W, at once', n(h['small.catch_up.year.8notes.ms']) + ' for 8 notes',
     n(1e3 * median(year.find(r'W, a year at once +\d+ steps +([\d.]+)'))) + ' per note', 'None'],
    ['The same, epoch by epoch', n(103 * h['small.online.9notes.ms_per_epoch']) + ' for 9 notes',
     n(1e3 * median(year.find(r'W, epoch by epoch +\d+ steps +([\d.]+)'))) + ' per note', 'None'],
    ['A restore of 13 notes over 21–24 epochs', h['small.restore.13notes.ms'], '–', 'None'],
    ['Signing, on this core', h['device_sign'], l['device: sign'], h['device_sign']],
    ["Setting up the wallet's circuits", h['setup_wallet'], median(l.find(r'setup (\d+) ms')), '–'],
    ['Wallet proof, kB', h['pay_bytes'] / 1e3, l_bytes / 1e3, cell_proof / 1e3],
    ['Checking it', h['check_one'], l_check, h['cell_check_one']],
])

sizes = (64, 512, 1536)
whole = {k: (h['each%d' % k] + h['last%d' % k] / k, l_each + l_last / k,
             h['cell_each%d' % k] + h['cell_last%d' % k] / k) for k in sizes}
table(['Aggregator and validator', 'Hash-node', 'Lattice-node', 'Cell'],
      [['A block of one payment, after its check', h['block1'], l_one, h['cell_block1']]]
      + [['{:,} payments: each; last steps'.format(k), (h['each%d' % k], h['last%d' % k]), (l_each, l_last),
          (h['cell_each%d' % k], h['cell_last%d' % k])] for k in sizes]
      + [['In all, per payment, at {:,}'.format(k), *whole[k]] for k in sizes]
      + [['Releasing an aggregate of 3; checking an aggregate', (h['release3'], h['check_aggregate']),
          (l['aggregator: Merge'] * 2 + l['aggregator: release'] + s, l['mempool: check an aggregate']), '–'],
         ['Merging and lifting two small aggregates', h['merge_lift_two'],
          l['aggregator: Merge'] + l['aggregator: Lift'] + l['aggregator: release'] + s, '–'],
         ['A hidden unmerge from a large aggregate', h['unmerge512'],
          l['aggregator: Unmerge 5 of 7,685'] + l['aggregator: release'] + s, '–'],
         ['A lift of a large aggregate', h['lift512'], l['aggregator: Lift'] + l['aggregator: release'] + s, '–'],
         ['The seal alone', h['seal'], l['miner: seal'], '–'],
         ['Block proof, kB', h['seal_bytes'] / 1e3, l_seal / 1e3, cell_seal / 1e3],
         ['Checking a block of 1; 64; 512', tuple(h['block_%d_check' % k] for k in (1, 64, 512)),
          l['validator: block check (no append)'], tuple(h['cell_check_block%d' % k] for k in (1, 64, 512))],
         ['Checking a block of 1,536', h['block_1536_check'], l_block, h['cell_check_block1536']],
         ['Body, bytes', h['body_bytes'], l_body, CELL_BODY]])

table(['Variant', 'Payment', 'Check', 'Check and first merge, per payment of 64', 'Last steps'], [
    ['Default', h['pay_new'], h['check_one'], h['each64'], h['last64']],
    ['Large parameter set', h['large_pay'], h['large_check'], h['large_each64'], h['large_last64']],
    ['ML-DSA circuits of class F listed but not used', h['mldsa_f_pay_ap'], h['mldsa_f_check_one'],
     h['mldsa_f_each64'], h['mldsa_f_last64']],
    ['The same, class S', h['mldsa_s_pay_ap'], h['mldsa_s_check_one'], h['mldsa_s_each64'], h['mldsa_s_last64']],
    ['Without the tuned kernels', h['untuned_pay_new'], h['untuned_check_one'],
     h['untuned_each64'], h['untuned_last64']],
    ['Without GFNI and wide carry-less multiplication', h['no_gfni_pay_new'], h['no_gfni_check_one'], '–', '–'],
])

print('Ratios of times')
for name, a, b in (
        ('payment from new notes, hash-node / lattice-node', h['pay_new'], pay(l)),
        ('payment from old notes, hash-node / lattice-node', h_old, old(l)),
        ('ML-DSA-87 with standard keys / lattice-node standard variant', h['mldsa_f_pay_new'], pay(stock)),
        ('ML-DSA-87 with a shared seed / lattice-node standard variant', h['mldsa_s_pay_new'], pay(stock)),
        ('block of 512, lattice-node / hash-node', whole[512][1], whole[512][0]),
        ('block of 64, lattice-node / hash-node', whole[64][1], whole[64][0]),
        ('block of one, hash-node / lattice-node', h['block1'], l_one),
        ('payment from new notes, hash-node / cell', h['pay_new'], h['cell_pay_new']),
        ('payment from old notes, hash-node / cell', h_old, h['cell_pay_new']),
        ('check of one proof, hash-node / cell', h['check_one'], h['cell_check_one']),
        ('blocks of 64, 512 and 1,536, hash-node / cell', *zip(*((whole[k][0], whole[k][2]) for k in sizes))),
        ('block of one, hash-node / cell', h['block1'], h['cell_block1'])):
    print('  %s: %s' % (name, ', '.join('%.2f' % (x / y) for x, y in zip(*((v if isinstance(v, tuple) else (v,)) for v in (a, b))))))

# ---- a whole chain ----
SPACING, EPOCH, YEAR, DAY, STAMP, SLICE = 75, 4096, 365.25 * 86400, 86400, 2 ** 18, 2048


def merges(k):
    "Steps that merge k wide objects eight at a time until at most eight, and until one, are left."
    to_eight = to_one = 0
    while k > 1:
        more = ceil(k / 8)
        to_eight += more if k > 8 else 0
        to_one += more
        k = more
    return to_eight, to_one


def reseal(k):
    "Sorting k versions in slices, merging the slices, and the last three steps (Section BA.2), in ms."
    slices = ceil(k / SLICE)
    return (slices * h['wc_step'] + merges(slices)[1] * h['wm_step'] + h['dn_step'] + h['top_step'] + h['seal_step'])


def aggregate(k):
    "One candidate stamp over k versions, from their receipt."
    wide = ceil(k / 64)
    return wide * 64 * h['each512'] + merges(wide)[0] * h['wm_step'] + reseal(k)


print('\nComputed from the steps, in core-seconds')
print('  last steps at 512 and 1,536: %.2f and %.2f (measured %.2f and %.2f)' % (
    reseal(512) / 1e3, (reseal(1536) + 3 * h['wm_step']) / 1e3, h['last512'] / 1e3, h['last1536'] / 1e3))
print('  sealing again with the wide objects kept, 2,048 and 7,500 versions: %.1f and %.1f'
      % (reseal(2048) / 1e3, reseal(7500) / 1e3))
print('  a block of 3,750,000 versions: first merges %.0f, sorting in %d slices %.0f' % (
    3750000 * h['each512'] / 1e3, ceil(3750000 / SLICE), ceil(3750000 / SLICE) * h['wc_step'] / 1e3))
sort = h['small.epoch_tree.us_per_value'] * 1e-3      # ms a value
print('  sorting an epoch at 100 per second: %.1f' % (100 * SPACING * EPOCH * 4 * sort / 1e3))

lattice = {}
for line in (LATTICE / 'totals.out').read_text().splitlines():
    cells = re.split(r'  +', line.strip())
    if len(cells) == 4:
        lattice[cells[0]] = cells[1:]
UNIT = {'MB': 1e6, 'GB': 1e9, 'TB': 1e12, 'PB': 1e15}


def quoted(row, unit=1):
    "A row of the lattice-node design's own totals."
    return [float(c.split()[0].replace(',', '')) * (UNIT[c.split()[1]] if ' ' in c else 1) / unit for c in lattice[row]]


def g(x):
    x = float('%.2g' % x) if x < 10 else float('%.3g' % x)
    return '{:,.0f}'.format(x) if x >= 100 else ('%.5f' % x).rstrip('0').rstrip('.')


def loads(f): return [f(rate, rate * SPACING) for rate in (1, 100, 50000)]
def row(name, *cols): return [name] + [' / '.join(map(g, c)) for c in cols]
def stamps(k): return ceil(k / STAMP)
def h_block(k): return k * h['body_bytes'] + stamps(k) * h['seal_bytes']
def c_block(k): return k * CELL_BODY + stamps(k) * cell_seal
def slope(p): return (h[p % 1536] - h[p % 1]) / 1535


print()
table(['At 1 / 100 / 50,000 per second', 'Hash-node', 'Lattice-node', 'Cell'], [
    row('Block, MB', loads(lambda r, k: h_block(k) / 1e6), quoted('A block', 1e6), loads(lambda r, k: c_block(k) / 1e6)),
    row('Chain, TB per year', loads(lambda r, k: h_block(k) * YEAR / SPACING / 1e12), quoted('The chain, per year', 1e12),
        loads(lambda r, k: c_block(k) * YEAR / SPACING / 1e12)),
    row("A wallet's reading, GB per day", loads(lambda r, k: r * h['body_bytes'] * DAY / 1e9),
        quoted('Wallet: bodies and evidence files, per day', 1e9), loads(lambda r, k: r * CELL_BODY * DAY / 1e9)),
    row("A relay's intake, MB per second", loads(lambda r, k: r * (h['body_bytes'] + (h['pay_bytes'] if r < 1000 else h['large.step.pay.bytes'])) / 1e6),
        quoted('Relay: input per second', 1e6), loads(lambda r, k: r * (CELL_BODY + cell_proof) / 1e6)),
    row("A relay's work, cores", loads(lambda r, k: r * h['check_one'] / 1e3), quoted('Relay: cores'),
        loads(lambda r, k: r * h['cell_check_one'] / 1e3)),
    row('Aggregating one candidate for each block, cores',
        loads(lambda r, k: stamps(k) * aggregate(ceil(k / stamps(k))) / 1e3 / SPACING),
        quoted('Merging every payment once: cores'),
        loads(lambda r, k: (k * h['cell_each64'] + h['cell_last64'] if k < 512 else k * whole[1536][2]) / 1e3 / SPACING)),
    row("A validator's work, cores",
        loads(lambda r, k: (k * (slope('block_%d_check') + 4 * sort) + stamps(k) * h['block_1_check']) / 1e3 / SPACING),
        quoted('Validator: cores'),
        loads(lambda r, k: (k * slope('cell_check_block%d') + stamps(k) * h['cell_check_block1']) / 1e3 / SPACING)),
])

# ---- the figure ----
charts = [('Wallet proving, new notes (ms)', h['pay_new'], pay(l), h['cell_pay_new']),
          ('Wallet proving, old notes (ms)', h_old, old(l), h['cell_pay_new']),
          ('Proof sent to the mempool (kB)', h['pay_bytes'] / 1e3, l_bytes / 1e3, cell_proof / 1e3),
          ("Check of one payment's proof (ms)", h['check_one'], l_check, h['cell_check_one']),
          ('Receipt to block proof, per payment of 512 (ms)', *whole[512]),
          ('Block proof for a lone payment (ms)', h['block1'], l_one, h['cell_block1'])]
text = '<text fill="#111" font-size="%s"%s text-anchor="%s" x="%.1f" y="%.1f">%s</text>'
svg = ['<svg font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="12.5" viewBox="0 0 860 378" '
       'xmlns="http://www.w3.org/2000/svg"><rect fill="#fff" height="378" width="860"></rect>',
       text % (14, ' font-weight="700"', 'start', 8, 18, 'Cost of the reference payment on one core')]
for i, (title, *values) in enumerate(charts):
    x, y = 430 * (i % 2), 118 * (i // 2)
    svg.append(text % (13, ' font-weight="700"', 'start', x + 8, y + 48, title))
    for j, (name, color, v) in enumerate(zip(('Hash-node', 'Lattice-node', 'Cell'), ('#0072B2', '#E69F00', '#009E73'), values)):
        width, label = 190 * v / max(values), '%.0f' % v if v >= 9.95 else '%.2g' % v
        svg += [text % (12, '', 'end', x + 108, y + 72 + 26 * j, name),
                '<rect fill="%s" height="18" width="%.1f" x="%d" y="%d"></rect>' % (color, width, x + 116, y + 58 + 26 * j),
                text % (12, '', 'start', x + 122 + width, y + 72 + 26 * j, label)]
    svg.append('<path d="M%d %dV%d" stroke="#5b6573"></path>' % (x + 116, y + 54, y + 132))
(HERE / '../../../notes/systems/figures/hash-node-design-2.svg').write_text(''.join(svg) + '</svg>\n')
