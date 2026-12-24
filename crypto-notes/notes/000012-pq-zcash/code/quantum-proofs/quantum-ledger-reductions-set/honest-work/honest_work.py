#!/usr/bin/env python3
# The honest work that the quantum reductions rerun (Sections S3 and S20), counted for the base, middle and W sets, for two inputs.
# A step is one call of the 12-round permutation. Other work is turned into steps in three ways:
#   words  64-bit word operations and memory accesses, as counted in count.out and count_block.out, over those of one call
#   gates  two-input bit operations, likewise
#   time   one core's measured time, at the measured speed of the permutation
# All printed figures are base-2 logarithms. bounds.py evaluates Theorem E on these counts.
import os, re, sys
from math import ceil, log2 as lg
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(here, p) for p in ('../toy-build', '../../../shared/ledger-readings', '../../../shared/flat-oracles',
                                                '../../../systems/flat-ledger-theorems-details/sizing')]
import block_levels, classical, figures, flat_bound, formats

N, BLOCK_CAP, BLOCKS = 2.0**38, 2**13, 2.0**25      # the fullest chain: transactions, transactions a block, blocks
FORTY_YEARS = 40 * 365.25 * 86400
N40 = 910 * FORTY_YEARS / 75
K_TOP = 1022                                        # the largest capacity
CAPACITIES = {128: 128, 256: 128, 512: 256, 1022: 511}     # capacity: the epochs that use it, if it doubles as the chain ages
RATE = figures.WALLET['permutations_per_second']
MEASURES = ('words', 'gates', 'time')

# ---- counted operations
def read_counts():
    counts, at = {}, None
    for line in open(os.path.join(here, 'count.out')):
        if line[0] != ' ':
            m = re.match(r'(.*), K (\d+)', line); at = counts.setdefault((m[1], int(m[2])) if m else 'kem', {})
        else:
            m = re.match(r' (.*) instructions (\d+) words (\d+) gates (\d+)', line); at[m[1]] = dict(words=int(m[3]), gates=int(m[4]))
    return counts
COUNT = read_counts()
CALL = COUNT['W', 256]['permutation call']
def line(a, b, K): return b + (b - a) * (K - 512) / 256      # through the values at K = 256 and 512
def steps(name, part, K, measure):
    f = lambda k: COUNT[name, k][part][measure] / CALL[measure]
    return f(K) if (name, K) in COUNT else line(f(256), f(512), K)
# One BLAKE2b call is what a grinding try on the chain costs beyond its call of the permutation.
BLAKE2B = {m: COUNT['W on the BLAKE2b chain', 512]['grinding try'][m] / CALL[m] - 1 for m in ('words', 'gates')}
BLAKE2B['time'] = BLAKE2B['words']
# ML-KEM is counted in words for every measure. The gate count of count.out takes each product as one of 64-bit numbers;
# the 22,000 products modulo 3,329 of a decapsulation, at 2,500 gates each, come to about as many steps as the words do.
KEM = {k: v['words'] / CALL['words'] for k, v in COUNT['kem'].items()}
# A product in GF(2^32): three carry-less products, two additions, a load and a store; or 32 x 32 ANDs and XORs and a reduction.
PRODUCT = dict(words=12 / CALL['words'], gates=2250 / CALL['gates']); PRODUCT['time'] = PRODUCT['gates']

# ---- the signer, SLH-DSA-SHAKE-128f, in calls of Keccak-f; each has 24 rounds and counts as two steps
def slh_dsa(n=16, d=22, hp=3, a=6, k=33, w=16, length=35):
    blocks = lambda x: x // 136 + 1
    leaf = length * w + blocks(n + 32 + length * n)
    fors = k * (1 + 2 * (2**a - 1) + 2**a - 1 - a) + k * (1 + a) + blocks(n + 32 + k * n)
    layer = (2**hp - 1) * leaf + 2**hp - 1 - hp + leaf + hp      # the path's subtrees, then the signed leaf and its climb
    depth = 2 + (2 + a + blocks(n + 32 + k * n)) + (w + blocks(n + 32 + length * n) + hp) + w   # all trees side by side
    return dict(sign=4 + fors + d * layer, gen=2**hp * leaf + 2**hp - 1, depth=depth)
SIGNER = slh_dsa()

# ---- wallet proofs
SET = {'base': flat_bound.SETS['base'], 'middle': flat_bound.SETS['middle'], 'W': flat_bound.SETS['W134']}
tries = lambda name: sum(2**b for b in SET[name]['b'])
rows = lambda K: 13 + 2 * K // 64
def lanes(name, K):
    S = SET[name]
    return flat_bound.size(S, rows(K))[2] if name == 'W' else classical.leaf(S['t'], 7 if name == 'base' else 8, rows(K))['lanes']
def timed(name, K, field):
    "Measured time; the middle set takes the base set's, scaled by the counted words, where it has none of its own."
    part = dict(prover_s='prover less grinding', check_ms='Check and Tie', validator_ms='Derive, weights and fold')[field]
    def f(k):
        v = figures.wallet(name, k)[field]
        return v if v else figures.wallet('base', k)[field] * steps(name, part, k, 'words') / steps('base', part, k, 'words')
    return f(K) if K <= 512 else line(f(256), f(512), K)
def wallet(name, K, m):
    sign = 2 * 2 * SIGNER['sign'] + 2 * SIGNER['gen']            # the device signs twice; one new key a transaction
    memo = 2 * KEM['encapsulation'] + KEM['key generation'] + 128   # host and device; a filler's key; plans, notes and the validator's trees
    if m == 'time':
        return dict(sign=sign + memo, prove=timed(name, K, 'prover_s') * RATE,
                    check=(timed(name, K, 'check_ms') + timed(name, K, 'validator_ms')) / 1e3 * RATE)
    s = lambda part: steps(name, part, K, m)
    return dict(sign=sign + memo, prove=s('prover less grinding') + s('tables of a type') + tries(name) * steps(name, 'grinding try', 256, m),
                check=s('Check and Tie') + s('Derive, weights and fold'))
def wallet_queries(name, K):
    "Queries to G, by the block of 64 bytes: grinding, the tape's input (the witness) and its output (salts and masks)."
    S = SET[name]; polynomials = 64 * (rows(K) + 1)
    witness = 22912 + 2 * K * 1936
    return tries(name) + (witness + 32 * S['l'] + polynomials * 2 * 8 * 19 + 32 * 13312) / 64
def wallet_depth(name, K):
    "Layers of calls: the witness's longest chains, a column, a stratum's tree, and the sponges over the messages."
    S = SET[name]; body = figures.wallet(name, 512)['body'] * lanes(name, K) / lanes(name, 512)
    column = 128 * rows(K) + 90 + 64 * (S['lb'] - 1)
    return 2 * 22 * (15 + 5 + 3) + rows(K) + 1 + S['lb'] + (body - S['t'] * column + 64 * S['t']) / 136 + 3 * len(S['b'])

# ---- block proofs. A format is a list of levels (R, k, l, tries at folds, tries at points), tries in the front, and words of GF(2^32) in a challenge.
FRONT_ROUNDS = 550
def format_of(name, slots, K):
    if name == 'W':
        have = min(s for s in formats.F if s >= min(slots, 1024)); X, lv = formats.levels(have)
        lv, front, s = [(R, k, n, R * 16, 2**g) for R, k, n, A, L, t, g, m in lv], FRONT_ROUNDS * 2**X, 8
    else:   # the middle set takes the base set's rates, and grinds 14 bits more at each fold
        have = max(s for s in block_levels.LEVELS if s <= slots); more = 14 * (name == 'middle')
        lv, front, s = [(R, k, n, R * 2**(gf + more), 2**g) for R, k, n, t, gf, g in block_levels.LEVELS[have]], FRONT_ROUNDS * 2**6, 4
    grow = lanes(name, K) / lanes('W' if name == 'W' else 'base', 256) * max(slots / have, 1)
    return [(R, k * grow, n * grow, f * (grow if name != 'W' else 1), g) for R, k, n, f, g in lv], front, s
SLOTS = (16, 32, 64, 128, 256, 512, 1024, 8192)
def column_calls(R, level, s): return ceil((4 << R) * (s if level else 1) / 88)
def lookups(name, slots, K):
    "Pf's lookups at places of their own: each column's chain, and the nodes of its tree."
    lv, front, s = format_of(name, slots, K)
    return sum(n * (column_calls(R, i, s) + 1) for i, (R, k, n, f, g) in enumerate(lv))
def block_queries(name, slots, K):
    lv, front, s = format_of(name, slots, K)
    return lookups(name, slots, K) + front + sum(f + g for R, k, n, f, g in lv) + 32 * slots
def reader(name, slots, K, m):
    "Per level: evaluate g, fold every column, build the locator of the missing columns, and interpolate each row with two transforms."
    lv, front, s = format_of(name, slots, K); products = 0
    for i, (R, k, n, f, g) in enumerate(lv):
        D = 2**ceil(lg(n)); width = s if i else 1
        products += s * D * lg(D) / 2 + 2**R * width * s * n + D * lg(D)**2 + 2**R * width * D * lg(D)
    return products * PRODUCT[m] + lookups(name, slots, K), products
def read_block_counts():
    counts, at = {}, None
    for line in open(os.path.join(here, 'count_block.out')):
        m = re.match(r'(\w+), entry \S+, (\d+) rows of blocks, (\d+) payments; calls (\d+), views (\d+), products (\d+)', line)
        if m: at = counts[{'w': 'W'}.get(m[1], m[1]), int(m[2]), int(m[3])] = dict(calls=int(m[4]), views=int(m[5]), products=int(m[6]))
        else:
            measure, parts = line.split(' in 10^9: ')
            at[measure.strip()] = {k.strip(): float(v) * 1e9 for k, v in (p.rsplit(' ', 1) for p in parts.strip(' ;\n').split(';'))}
    return counts
BLOCK_COUNT = read_block_counts()
def block_prover(name, slots, K, m):
    "From the nearest format, not larger, that was counted or timed. The middle set adds its further grinding to the base set's work."
    grow = lambda source: lanes(name, K) / lanes(source, 256)
    more = lambda source: (block_queries(name, slots, K) - block_queries(source, slots, K)) * BLAKE2B[m] * (source != name)
    if m == 'time':
        source = name if any(v['prover_ms'] for v in figures.blocks(name).values()) else 'base'
        have = {v['slots']: v['prover_ms'] * p / 1e3 for p, v in figures.blocks(source).items() if v['prover_ms']}
        near = max(s for s in have if s <= slots)
        return have[near] * slots / near * grow(source) * RATE + more(source)
    source = 'W' if name == 'W' else 'base'; near = 128 if slots >= 128 else 16
    c = BLOCK_COUNT[source, 21, near][m]; coding = c['0: commit'] + c['7, 8: open']      # coding goes with the oracle queries, the rest with the slots
    return ((c['prover'] - coding) * slots / near * grow(source) + coding * block_queries(source, slots, K) / block_queries(source, near, 256) * lanes(name, K) / lanes(source, K)) / CALL[m] + more(source)
def block_depth(name, K):
    lv, front, s = format_of(name, 8192, K)
    return figures.wallet(name, 512)['body'] / 136 / 4 + 13 + 32 + 2 * FRONT_ROUNDS + sum(column_calls(R, i, s) + lg(n) + 2 * R + 2 for i, (R, k, n, f, g) in enumerate(lv))
def worst_share(cost, least, types=1):
    "The largest cost a transaction, over lists of at least this many. A list takes the first format that holds it, and each type fills its slots up to a multiple of 16."
    out = 0
    for below, slots in zip((0,) + SLOTS, SLOTS):
        units = below // 16 + 1; M = min(types, units); fewest = M - 1 + 16 * (units - M) + 1
        steps_up = 1 if slots < 8192 else 2 * 1024 / 8192       # formats above 1,024 slots double, and cost in proportion
        out = max(out, cost(slots) * steps_up / max(fewest, least))
    return out

def transaction(name, K, m, least=8, types=1):
    w = wallet(name, K, m)
    return sum(w.values()) + worst_share(lambda s: block_prover(name, s, K, m), least, types)
def mean(f): return sum(n * f(K) for K, n in CAPACITIES.items()) / sum(CAPACITIES.values())      # over the life of the fullest chain
def reading(name, K, m, least=1, types=1):
    "T' - T a transaction: its share of the readers, Check and Tie on the body read, and 32 steps for the history and its trees."
    return worst_share(lambda s: reader(name, s, K, m)[0], least, types) + wallet(name, K, m)['check'] + 32

def queries(name): return mean(lambda k: wallet_queries(name, k) + worst_share(lambda s: block_queries(name, s, k), 8))

# ---- work outside the tables
def scan(addresses): return addresses * (KEM['decapsulation'] + 9) + 8     # a wallet's steps for one transaction
def solution(m):
    "Equihash (200, 9): 2^20 calls of BLAKE2b and nine rounds on 2^21 strings at 16 words each, for 1.88 solutions."
    sorting = 9 * 2**21 * (16 / CALL['words'] if m != 'gates' else 200 / CALL['gates'])
    return (2**20 * BLAKE2B[m] + sorting) / 1.88

def show(label, *values): print(' %-62s' % label, ' '.join('%6.1f' % lg(v) for v in values))
if __name__ == '__main__':
    print('Units: a step is %d words or %d gates, and a core makes 2^%.1f a second. In steps (words, gates):' % (CALL['words'], CALL['gates'], lg(RATE)))
    print(' BLAKE2b call %.2f %.2f; product in GF(2^32) 1/%d 1/%d; ML-KEM-768 key %d, encapsulation %d, decapsulation %d' %
          (BLAKE2B['words'], BLAKE2B['gates'], 1 / PRODUCT['words'], 1 / PRODUCT['gates'], KEM['key generation'], KEM['encapsulation'], KEM['decapsulation']))
    print(' SLH-DSA-SHAKE-128f: %d calls to sign, %d to make a key, %d layers if its trees are built side by side' % (SIGNER['sign'], SIGNER['gen'], SIGNER['depth']))
    for name in SET:
        print('\n%s: steps a transaction, in words, gates and time' % name)
        for K in (128, 256, 512, K_TOP): show('sign and prove, K = %d' % K, *(wallet(name, K, m)['sign'] + wallet(name, K, m)['prove'] for m in MEASURES))
        K = K_TOP; each = lambda f: [f(m) for m in MEASURES]
        show('from here K = %d: sign, memos and plans' % K, *each(lambda m: wallet(name, K, m)['sign']))
        show('relay and validate', *each(lambda m: wallet(name, K, m)['check']))
        show('block prover: 910 to a proof', *each(lambda m: block_prover(name, 1024, K, m) / 910))
        for least in (8, 1): show('block prover: %d or more to a proof' % least, *each(lambda m: worst_share(lambda s: block_prover(name, s, K, m), least)))
        show('all, 8 or more to a proof', *each(lambda m: transaction(name, K, m)))
        show('ALL, mean over the chain, 8 or more to a proof (allowed: 26)', *each(lambda m: mean(lambda k: transaction(name, k, m))))
        show('the same, 1 or more to a proof (allowed: 28)', *each(lambda m: mean(lambda k: transaction(name, k, m, 1))))
        show('the same, 8 or more, in lists of up to 8 types', *each(lambda m: mean(lambda k: transaction(name, k, m, 8, 8))))
        show('reader: 910 to a proof', *each(lambda m: reader(name, 1024, K, m)[0] / 910))
        show('reader: alone in a proof', *each(lambda m: reader(name, 16, K, m)[0]))
        print(' whole chain')
        show("T' - T on the fullest chain (allowed: 70)", *each(lambda m: N * mean(lambda k: reading(name, k, m))))
        show('the same, in lists of up to 8 types', *each(lambda m: N * mean(lambda k: reading(name, k, m, 1, 8))))
        show("T' - T over forty years at 910 to a proof (allowed: 57.3)", *each(lambda m: 2.0**34 * (reader(name, 1024, 512, m)[0] / 910 + wallet(name, 512, m)['check'] + 32)))
        show('one reader of 8,192 slots, Check and Tie (allowed: 37)', *each(lambda m: reader(name, 8192, K, m)[0] + wallet(name, K, m)['check']))
        show("a joiner's readers, of N full lists", *each(lambda m: N * reader(name, 8192, K, m)[0]))
        show("qubits, at 1,600 a step: T, T', and the allowances", *(1600 * v for v in (N * mean(lambda k: transaction(name, k, 'gates')), N * mean(lambda k: transaction(name, k, 'gates') + reading(name, k, 'gates')), N * 2**26, 2.0**70)))
        print(' counts')
        show("reader's products: 16 slots; a slot at 1,024", reader(name, 16, K, 'gates')[1], reader(name, 1024, K, 'gates')[1] / 1024)
        q = lambda least: worst_share(lambda s: block_queries(name, s, K), least)
        show("queries a transaction: to G; to G' at 8 or more; sum", wallet_queries(name, K), q(8), wallet_queries(name, K) + q(8))
        show("the same alone in a proof: to G'; sum", q(1), wallet_queries(name, K) + q(1))
        show('queries, mean over the chain (22.5); in all (60.5)', queries(name), N * queries(name))
        L, L2 = lookups(name, 8192, K), BLOCK_CAP + 8 + 2 * FRONT_ROUNDS
        show("Pf: L (31), L2 (14), L' / N1 (18.65)", L, L2, (L**.5 + (L2 * BLOCK_CAP)**.5)**2 / BLOCK_CAP)
        show('Rd with pins: lookups a transaction (allowed: 23)', worst_share(lambda s: lookups(name, s, K), 1) + 16)
        rest = wallet_depth(name, K) + block_depth(name, K)
        show('layers: wallet proof; block proof', wallet_depth(name, K), block_depth(name, K))
        show('depth, transactions one by one on a serial signer (55)', N * (SIGNER['sign'] + rest))
        show("depth, a block's transactions side by side (39)", BLOCKS * (SIGNER['depth'] + rest))
    print('\nVal, computed and erased: at most %d layers (allowed: 327)' % (2 * (5 + 10 + 6)))   # the key stream, the chain kd to nm, and the plan's digest
    print('\nScans: steps for one wallet, with 1, 4 and 64 addresses')
    show('one transaction', *map(scan, (1, 4, 64)))
    show('forty years at 910 a block (N = 2^%.1f)' % lg(N40), *(N40 * scan(j) for j in (1, 4, 64)))
    show('the fullest chain', *(N * scan(j) for j in (1, 4, 64)))
    print('Mining: steps, in words and gates')
    show('one solution of Equihash (200, 9)', solution('words'), solution('gates'))
    for rate in (6, 8, 10): show('forty years at 10^%d solutions a second' % rate, *(FORTY_YEARS * 10**rate * solution(m) for m in ('words', 'gates')))
