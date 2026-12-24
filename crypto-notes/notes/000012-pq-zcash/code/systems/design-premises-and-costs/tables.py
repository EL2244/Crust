#!/usr/bin/env python3
"""The cost tables of design-premises-and-costs.md and of chapter 11.

An input is read from the saved output of a design's own program, is a constant of a format, or is one of the parameters below.
The reference payment has two inputs and two outputs, a payee and change. A kB is 1,000 bytes.
"""
import re
import sys
from math import exp
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE / 'shared/tachyon-sizes'))
import tachyon_sizes as tachyon  # noqa: E402

LOADS = (1, 16, 75, 910)        # payments in a block
RELAY_CAP = 500                 # the recursive design's relay rule
CLOCK, MARGIN, SLOW_FLASH = 64e6, 1.12, 1.6   # the last, where a firmware's own factor is not measured
KEM = {1024: 1568, 768: 1088, 512: 768}   # ciphertext bytes, FIPS 203


def read(path, pattern, which=0):
    """The numbers that the groups of pattern match in a saved output; one number if there is one group."""
    found = re.findall(pattern, (CODE / path).read_text(), re.M)
    if not found:
        raise SystemExit(f'{path}: no match for {pattern}')
    match = found[which]
    return tuple(map(float, match)) if isinstance(match, tuple) else float(match)


# ---------------------------------------------------------------- inputs

SEARCH = 'short-proofs/self-verifying-proof-coding/search.out'
LEVELS = 'recursion/self-verifying-proof-format/levels.out'
LATTICE = 'systems/lattice-folding-build/block_sizes.out'
TIMES = 'systems/lattice-node-design/times/tables.out'
LOGGED = 'systems/logged-design/bytes/tables.out'
BLOCKS = 'systems/logged-design/chain/run_times.out'
WALLET = 'systems/logged-design/chain/times.out'
PRIME = 'systems/prime-design-rules/real.out'
LOADS_OUT = 'systems/prime-measured-costs/loads.out'
FLAT = 'short-proofs/shorter-proofs-priced/'

# Recursive: 64 fixed bytes, a word for the group and two words for each of four actions;
# the memo has three words and one entry of six words, two words of text and the ciphertext.
rec_body, rec_memo = 64 + 32 + 4 * 64, 32 * (3 + 6 + 2) + KEM[1024]
rec = {128: (read(SEARCH, r'^cube root 13.* (\d+)$'), read(SEARCH, r'^cube root 12.* (\d+)$')),
       81: (read(LEVELS, r'^Pool m .* acc 55 (\d+)'), read(LEVELS, r'^Seal m .* acc 55 (\d+)'))}
hash_signature = read('signing/recursive-hash-signer/signer.out', r'^wire (\d+)')

# Prime: a merged payment adds its 32-byte identifier, and a block proof its anchor and name.
prime_body = read('systems/prime-measured-costs/bytes.out', r'bare body (\d+)')
prime_memo = read('systems/prime-measured-costs/bytes.out', r'^ML-KEM-1024 payment (\d+)') - prime_body
prime_block, prime_upload = read(PRIME, r'^block proof (\d+) bytes, mergeable proof (\d+)')
prime_stamp = read('systems/prime-measured-costs/bytes.out', r'^stamp (\d+)')

lattice_upload = read('systems/lattice-node-design/times/chain_cap_times.out', r'slim \(node \+ pack\).* (\d+) B')
lattice = {n: read(LATTICE, rf'^BLOCK n={n}:.* memo (\d+); without ([\d.]+)\); seal (\d+)') for n in LOADS}
lattice_memo = lattice[910][0]
lattice_body = lattice[910][1] - lattice[910][2] / 910   # with its entry in the merged stamp
lattice_block = sum(row[2] for row in lattice.values()) / len(LOADS)   # it does not depend on the load

# Flat, parameter set A with SLH-DSA-128f, at 256 epochs: payment and stub, memo entry, and the block proof on one row per level.
flat_body = int(read('systems/flat-ledger-theorems/payment-proof/test-sha.out', r'^flips of body, stub: \d+ taken of (\d+)'))
flat_memo = 80 + KEM[1024]
MEANS = 'shared/keccak-block-proof/means.out'
flat_block = {n: read(MEANS, rf'^a, keyed, K = 256, {max(n, 16)} payments.* mean (\d+)') for n in LOADS}   # the smallest has 16 slots
flat_long_block = read(MEANS, r'^base, keyed, K = 256, 910 payments, entry base.* mean (\d+)')
flat_vary = read(FLAT + 'flat-bytes/kept_bytes.out', r'^A \|.* one row \d+; (\d+)')
flat_upload = read(FLAT + 'payment-build/size.out', r'^== size A stock 8\n(?:.*\n)*?K 256(?:.*\n)*?wire (\d+)')
flat_half_distance = read(FLAT + 'flat-bytes/six_rounds.out', r'^U 128f \[\(.*?\), \((\d+)')
flat_long_upload = read('systems/flat-ledger-theorems/payment-proof/test-sizes.out', r'K 256 .*?body (\d+)')

# Logged: the byte model, which is fitted to the measured block proofs. Q is the first stage, N the second.
COLUMN = {1: 0, 16: 3, 75: 4, 910: 6}   # the model's columns are 1, 2, 5, 16, 75, 300, 910 and 4,096 payments
def logged_row(name):
    row = read(LOGGED, '^' + name + r' +' + r'(\d+) +' * 8 + r'\| vary [\d., ]+910 \d+ \d+ (\d+)')
    return {n: row[i] for n, i in COLUMN.items()}, row[8]
first, first_vary = logged_row('Q direct')
one_merger, small_mergers = logged_row('N all')[0], logged_row('N 4')[0]
first_proof = {n: read(LOGGED, rf'^parts {n} Q (\d+)') for n in LOADS}
tops = {n: read(LOGGED, rf"^parts {n} .*?'four', 0, \[(\d+), (\d+)\].*?'one', 0, \[(\d+), (\d+)\]") for n in LOADS}
logs, second_proof = ({n: min(t[:2], t[2:], key=sum)[i] for n, t in tops.items()} for i in (0, 1))   # under the shorter last merge
logged_body = read(LOGGED, r'actions \[(\d+)')
logged_memo = read('systems/approval-count-bounds/lengths.out', r'^1024 16 .* adds (\d+)')
log_small = 910 * (small_mergers[910] - logged_body) - second_proof[910]
handed_one = read(WALLET, r'910 payments: .* merged ([\d.]+)') * 1e6
handed_small = 910 * read(LOGGED, r'^hand-off .* 4 \[([\d.]+)') * 1e3
third = [x for n in (910, 75) for x in read(LOGGED, rf'^third input.* {n} \[(\d+), \d+, (\d+), \d+, \d+, (\d+)\]')]
logged_upload = {(s, k): read(WALLET, rf'^stage {s}, K {k}: bytes.* less memos (\d+)') for s in (1, 2) for k in (128, 256, 512)}
approval = read(WALLET, r'approval proof with rk (\d+)')
block_seconds, check_ms = read(BLOCKS, r'^TIME Q +910 payments: proving ([\d.]+) core-s.* validation ([\d.]+)')

# Seconds to prove a payment from new notes: in all, and after the approval.
column = lambda row: read(TIMES, row + r' +\d+ +\d+ +\d+ +(\d+)') / 1e3
flat_seconds = read('quantum-proofs/chained-blake2b-oracles/bench.out', r'^A-256 +gfni +chain +\d+ +(\d+)') / 1e3
def recursive_time(variant, row):
    """The mean of the medians of two series."""
    path = 'systems/build-timings/' + {128: 'cube-root', 81: 'seeded'}[variant] + '.out'
    return sum(read(path, rf'^{row}:? ([\d.]+)', i) for i in (0, 1)) / 2
steps = lambda v: (recursive_time(v, 'before approval') + recursive_time(v, 'after approval'), recursive_time(v, 'after approval'))
prove = dict(prime=read('systems/prime-measured-costs/rows/times.out', r'^pay: new \(2 in.*: ([\d.]+) s, ([\d.]+) s after'), rec128=steps(128), rec81=steps(81), flat=(flat_seconds, flat_seconds), lattice=(column('New notes: in all'), column('New notes: after approval') + column('New notes: the slim form')),
             logged=tuple(read(WALLET, rf'^stage {s}, K 256: least.* group proof s [\d.]+ / ([\d.]+)') for s in (1, 2)))

# Millions of cycles on the emulated device, and the factor for slow flash.
tree = read('signing/recursive-hash-signer/device_wallet.out', r'^2 passes.* mean ([\d.]+) .* slow flash times [\d.]+ or ([\d.]+)')
slh_sha2 = read('shared/slh-signer/wallet_run.out', r'^SHA2-128f .*\| ([\d.]+), before.* slow flash x([\d.]+)')
slh_shake = read('shared/slh-signer/run.out', r'^SHAKE-128f .* two passes ([\d.]+)')
logged_device = read('systems/logged-design/chain/run_device.out', r'^M4 reply \d+ B (\d+) cycles') / 1e6
estimate = lambda row: read('systems/lattice-node-design/signature_bounds.out', row + r'.* in all (\d+) to (\d+)')
lattice_device = [2 * a + b for a, b in zip(estimate('approval, Poseidon'), estimate('self-test'))]   # two passes and the self-test

# The other designs of chapter 11: upload and block proof.
other = {
    'Tower': read('systems/tower-specification/blocks.out', r'^910 payments: wallet proofs (\d+) bytes each, salt and block proof (\d+)'),
    'Hash-node': read('systems/hash-node-design/prototype/times/blocks.out', r'version_object_bytes\s(\d+)[\s\S]*block_512_stamp_bytes\s(\d+)'),
    'Cell': read('shared/cell-prototype/counts.out', r'896 blocks, (\d+) B[\s\S]*^seal (\d+) B'),
    'Registry': (read('systems/registry-specification/leaf_bench.out', r'proof \d+ to (\d+) B'), read('systems/registry-specification/block_bench.out', r'^block proof by 2 wraps: (\d+)')),
    'Sealed-cell': (read('systems/sealed-cell-design/wallet-proofs/counts.out', r'^one payment: (\d+)'), read('systems/sealed-cell-design/tower/counts.out', r'seal: .* object (\d+)')),
    'Standard-parts': (read('systems/standard-parts-design/shapes.out', r'^P +(\d+)') + read('systems/standard-parts-design/shapes.out', r'^A, r=3 +(\d+)'),
                       read('systems/standard-parts-design/tower/counts.out', r'seal: .* object (\d+)')),
    'One-proof': (read('systems/one-proof-design/cell/proofs.out', r'^record (\d+)'), read('systems/one-proof-design/steps/options.out', r'^as chosen: block proof (\d+)')),
}


# ---------------------------------------------------------------- printing


def kb(x, digits=None):
    """Bytes as kB: whole above 20, one decimal above 2, else two."""
    x /= 1e3
    return f'{x:.{digits if digits is not None else 0 if x >= 20 else 1 if x >= 2 else 2}f}'


def span(a, b, show=kb):
    a, b = show(min(a, b)), show(max(a, b))
    return a if a == b else f'{a}–{b}'


def table(title, head, rows):
    print(f'\n{title}\n')
    for row in (head, ['-'] * len(head), *rows):
        print('|' + '|'.join(c if c == '-' else f' {c} ' for c in row) + '|')


def wait(low, high, after, slow=SLOW_FLASH):
    """Seconds from approval until the proof is ready: the device on fast and on slow flash, then the host."""
    return span(low * 1e6 * MARGIN / CLOCK + after, high * 1e6 * MARGIN * slow / CLOCK + after, lambda s: f'{s:.0f}')


# ---------------------------------------------------------------- on chain

chain = {}   # design: bytes a payment at each load, without memo
for v in rec:
    chain['rec', v] = {n: rec_body + rec[v][1] / min(n, RELAY_CAP) for n in LOADS}
chain['prime'] = {n: prime_body + 32 * (n > 1) + prime_stamp / n for n in LOADS}
chain['lattice'] = {n: lattice[n][1] for n in LOADS}
chain['flat'] = {n: flat_body + flat_block[n] / n for n in LOADS}
chain['tachyon'] = {n: tachyon.block(n, 3) / n for n in LOADS}   # two new notes, as in the last three designs

rows = []
for v in rec:
    c = chain['rec', v]
    rows.append([f'Recursive, {v} kB', kb(rec[v][1]), *(kb(c[n]) for n in LOADS[:3]), kb(c[910]) + '†', kb(c[910] + rec_memo) + '†'])
rows.append(['Prime', kb(prime_block), *(kb(chain['prime'][n]) for n in LOADS), kb(chain['prime'][910] + prime_memo)])
rows.append(['Lattice-node', kb(lattice_block), *(kb(chain['lattice'][n]) for n in LOADS), kb(chain['lattice'][910] + lattice_memo)])
rows.append(['Flat', span(flat_block[16], flat_block[910]), *(kb(chain['flat'][n]) for n in LOADS), kb(chain['flat'][910] + flat_memo)])
rows.append(['Logged, first stage', span(first_proof[1], first_proof[910]), *(kb(first[n]) for n in LOADS), kb(first[910] + logged_memo)])
rows.append(['Logged, second stage', span(second_proof[1], second_proof[910]), *(span(one_merger[n], small_mergers[n]) for n in LOADS),
             span(one_merger[910] + logged_memo, small_mergers[910] + logged_memo)])
table('On chain, kB', ['Design', 'Block proof', 'Alone', '16', '75', '910', '910, with memo'], rows)

full = [chain['rec', 128][910], chain['rec', 81][910], chain['prime'][910], chain['lattice'][910], chain['flat'][910],
        first[910], one_merger[910], small_mergers[910]]
memos = [rec_memo, rec_memo, prime_memo, lattice_memo, flat_memo, logged_memo, logged_memo, logged_memo]
with_memo = [a + b for a, b in zip(full, memos)]
print(f'\nfull block, all designs: {span(min(full), max(full))} kB, with memo {span(min(with_memo), max(with_memo))} kB')
print('Tachyon, full block: ' + span(chain['tachyon'][910], tachyon.block(910, 4) / 910) + ' kB')
print(f'bodies: recursive {rec_body}, prime {prime_body:.0f}, flat {flat_body}, logged {logged_body:.0f}; '
      f'memos: recursive {rec_memo}, prime {prime_memo:.0f}, lattice-node {lattice_memo:.0f}, flat {flat_memo}, logged {logged_memo:.0f}')
print(f'log of merges at 910: {span(logs[910], log_small)} kB')
print(f'load varying around 910: flat {kb(flat_vary)}, logged first stage {kb(first_vary)}')
print(f'ML-KEM-768 saves {kb(KEM[1024] - KEM[768])}, ML-KEM-512 {kb(KEM[1024] - KEM[512])}; '
      f'lattice-node with 64 bytes of text in place of 512: {kb(chain["lattice"][910] + lattice_memo - 512 + 64, 2)}')
print('first stage less flat, bytes at 75 and 910:', *(round(first[n] - chain['flat'][n]) for n in (75, 910)))
print(f'a third input, logged: {min(third):.0f}–{max(third):.0f} bytes, with a second memo {span(min(third) + logged_memo, max(third) + logged_memo)} kB')

# ---------------------------------------------------------------- at the wallet

t = prove
sec = lambda s: f'{s:.2g}'
signed = lambda after: wait(tree[0], tree[0], after, tree[1])
table('At the wallet', ['Design', 'Upload, kB', 'Wallet proving, s', "Device's reply, kB", 'From approval until ready, s'], [
    ['Recursive, 128 kB', kb(rec[128][0]), sec(t['rec128'][0]), kb(hash_signature), signed(t['rec128'][1])],
    ['Recursive, 81 kB', kb(rec[81][0]), sec(t['rec81'][0]), kb(hash_signature), signed(t['rec81'][1])],
    ['Prime', kb(prime_upload), sec(t['prime'][0]), kb(hash_signature), signed(t['prime'][1])],
    ['Lattice-node', kb(lattice_upload), sec(t['lattice'][0]), f'{kb(4627)}, or {kb(4627 + 2592)} with the public key', wait(*lattice_device, t['lattice'][1])],
    ['Flat', kb(flat_upload), sec(t['flat'][0]), kb(17088, 0),
     f"{wait(slh_sha2[0], slh_sha2[0], t['flat'][1], slh_sha2[1])} with SHA-2, {wait(slh_shake, slh_shake, t['flat'][1])} with SHAKE"],
    ['Logged', f'{kb(logged_upload[1, 256])}, or {kb(logged_upload[2, 256])} in the second stage', span(*t['logged'], sec), kb(approval),
     wait(logged_device, logged_device, 0)],
])
print(f'\nflat upload at half the distance: {kb(flat_half_distance)} kB')
capped = lambda row: read(TIMES, rf'^  {row} +[\d.]+ +([\d.]+)$')   # the prototype's default build
built = lambda v, row: read('systems/build-timings/' + {128: 'cube-root', 81: 'seeded'}[v] + '.out', row)
old = [built(v, r'^2054 lookups: before approval ([\d.]+)') + recursive_time(v, 'after approval') for v in rec]
print(f'seconds to prove a payment from two ten-year-old notes: recursive {old[0]:.1f} [{old[1]:.1f}], '
      f'prime {read(LOADS_OUT, r"proving two ten-year-old notes.*: ([0-9]+)"):.0f}')
print(f'lattice-node, catching up a year in one batch: {capped(r"mode W, a year at once .s."):.1f} s a note, '
      f'{capped(r"mode W, the Pair steps that all notes share .s."):.1f} s shared; then {capped("The same, from old notes") / 1e3:.2f} s to pay')
print(f'minutes to sort ten years of values: recursive {read(LOADS_OUT, r"trees, recursive design: .* ten years ([0-9]+)"):.0f}, '
      f'prime {read(LOADS_OUT, r"trees: .* ten years ([0-9]+)"):.0f}')

# ---------------------------------------------------------------- miners and validators

mb = lambda x: f'{x / 1e6:.0f}' if x >= 1e7 else f'{x / 1e6:.1f}'
print('\nMB that the block prover receives')
print(f'  every upload: recursive {mb(RELAY_CAP * rec[128][0])} [{mb(RELAY_CAP * rec[81][0])}] at {RELAY_CAP}; at 910, lattice-node {mb(910 * lattice_upload)}, '
      f'flat {mb(910 * flat_upload)}, logged {mb(910 * logged_upload[1, 256])} (second stage {mb(910 * logged_upload[2, 256])})')
print(f'  a finished merge: recursive {mb(RELAY_CAP * rec_body + rec[128][0])}; logged second stage {mb(handed_one)} from one merger, '
      f'{mb(handed_small)} from mergers of four')
flat_seconds, flat_ms = read('shared/keccak-block-proof/times-chain.out', r'^a, K = 256, 910 .* prover ([\d.]+) s.* together ([\d.]+) ms')
print(f'core-seconds to prove a block of 910: logged first stage {block_seconds:.0f}, flat {flat_seconds:.0f}; flat validator {flat_ms:.2f} ms a payment')
merged = [built(v, rf'^{RELAY_CAP} payments: ([\d.]+) s') for v in rec]
prime_merged = read('systems/prime-measured-costs/rows/times.out', r'^wide: 910 payments.*: ([\d.]+) s')
lattice_merged = 910 * capped('Checking, merging and the block proof, per payment of 910') / 1e3
print(f'core-seconds for a miner that does all the merging: recursive {merged[0]:.0f} [{merged[1]:.0f}] at {RELAY_CAP}; '
      f'at 910, prime {prime_merged:.0f}, lattice-node {lattice_merged:.0f} as a sum of steps, with its checks')
blocks, mean = 4096, 750
rules = read('systems/build-timings/cube-root.out', r'without its proof: ([\d.]+) ms') / 1e3
# Gaps between blocks are exponential, so under a cap on payments a block holds a geometric number of proofs.
recursive_load = lambda proofs: proofs * recursive_time(128, 'verify block') + blocks * mean * rules
prime_load = read(LOADS_OUT, r'validating blocks: (\d+)')
print(f'core-seconds to validate {blocks} blocks at ten payments per second: logged first stage {blocks * mean * check_ms / 1e3:.0f} '
      f'({check_ms} ms a payment), prime {prime_load:.0f}, '
      f'recursive {recursive_load(blocks):.0f}, or {recursive_load(blocks / (1 - exp(-RELAY_CAP / mean))):.0f} at {RELAY_CAP} to a proof')
print(f'  of the recursive figures, parsing and consensus rules: {blocks * mean * rules:.0f}')
relay = lambda row: read('quantum-proofs/chained-blake2b-oracles/bench.out', rf'^{row} +gfni +chain +\d+ +\d+ +\d+ +\d+ +\S+ +\d+ +[\d.]+ +[\d.]+ +([\d.]+)')
admit = {   # ms to check one upload
    'logged first stage': read(WALLET, r'^stage 1, K 256: ms.* admission .*\) [\d.]+ / ([\d.]+)'),
    'flat': relay('A-256'), 'flat with full epoch trees': relay('A-full-tables-256'),
    'recursive, 128 kB': 1e3 * recursive_time(128, 'verify mergeable'), 'recursive, 81 kB': 1e3 * recursive_time(81, 'verify mergeable'),
    'prime': read('systems/prime-measured-costs/rows/times.out', r'^check r, .* median ([\d.]+)'),
    'lattice-node': read(TIMES, r"^  A relay's check +\d+ +(\d+)"),
}
print(f'checking uploads: ms each, and core-seconds over the {blocks} blocks')
for name, ms in admit.items():
    print(f'  {name}: {ms:.1f}, {round(blocks * mean * ms / 1e3, -2):,.0f}')
print(f'  logged first stage, with validation: {round(blocks * mean * (admit["logged first stage"] + check_ms) / 1e3, -2):,.0f}')
scan = lambda memo: 86400 * 10 * (lattice_body + memo + lattice_block / mean) / 1e9
print(f'lattice-node wallet that scans at ten payments per second, GB a day: {scan(lattice_memo):.1f}, '
      f'or {scan(lattice_memo - 512 + 64):.1f} with 64 bytes of text')
print('seconds to merge two proofs: recursive', *(f'{recursive_time(v, "merge"):.2g}' for v in rec))
print(f'recent values held, GB: prime {2 * blocks * mean * 9 * 32 / 1e9:.2f}, recursive {2 * blocks * mean * 4 * 32 / 1e9:.2f}')

# ---------------------------------------------------------------- chapter 11

ages = span(logged_upload[2, 128], logged_upload[1, 512])
first_ages = span(logged_upload[1, 128], logged_upload[1, 512])
table('Chapter 11, three designs', ['', 'Recursive', 'Lattice-node', 'Logged, first stage', 'Tachyon'], [
    ['Proof that the wallet uploads', kb(rec[81][0]), kb(lattice_upload), first_ages, kb(tachyon.WALLET_PROOF)],
    ['Block proof', kb(rec[81][1]), kb(lattice_block), span(first_proof[1], first_proof[910]), kb(tachyon.BLOCK_PROOF)],
    ['On chain, in a block of 16', kb(chain['rec', 81][16]), kb(chain['lattice'][16]), kb(first[16]), kb(chain['tachyon'][16], 1)],
    ['On chain, in a full block', kb(chain['rec', 81][910]), kb(chain['lattice'][910]), kb(first[910]), kb(chain['tachyon'][910])],
])
three = [chain['rec', 81][910] + rec_memo, chain['lattice'][910] + lattice_memo, first[910] + logged_memo]
print(f'\nwith memos, full block: {span(min(three), max(three))} kB')
row = lambda name: [name, *map(kb, other[name])]
table('Chapter 11, twelve designs', ['Design', 'Upload, kB', 'Block proof, kB'], [
    ['Recursive', kb(rec[81][0]), kb(rec[81][1])], ['Prime', kb(prime_upload), kb(prime_block)], row('Tower'),
    ['Lattice-node', kb(lattice_upload), kb(lattice_block)], row('Hash-node'),
    ['Logged', ages, span(second_proof[1], first_proof[910])], ['Flat', kb(flat_long_upload), kb(flat_long_block)],
    row('Cell'), row('Registry'), row('Sealed-cell'), row('Standard-parts'), row('One-proof')])
print(f'\nflat on its shorter proofs: {kb(flat_upload)} and {kb(flat_block[910])} kB')
