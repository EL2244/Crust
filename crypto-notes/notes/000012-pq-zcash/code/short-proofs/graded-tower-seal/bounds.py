# Figures of Appendix A that the scripts of graded-proof-towers do not print.
# "Bits" is log2 of the budget at which an ideal-model bound reaches 1, rounded down.
import os, sys
from math import ceil, floor, log, log2, sqrt
sys.dont_write_bytecode = True
for folder in ('graded-proof-towers', 'graded-proof-towers-proofs'):
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../recursion', folder))
import ladder, load_counts
from gates import Prices
from loads import A, CT, F, L, S

def down(x): return 'vacuous' if x is None else '%.1f' % (floor(10 * x) / 10)
def up(x): return '%.2f' % (ceil(100 * x) / 100)

# Quantum bounds, at 32 attempts of 500 payments per block.
LOAD = dict(L(32), t2=1)
SEAL = dict(top=0)
QUARTER, DEAR = 2, -log2(.9)   # a Keccak call at g0/4 or 0.9 g0

def low(keccak=QUARTER, **k):
    """Callers of the cipher, counted circuits, BLAKE calls at g0/4."""
    return ladder.bits(1, keccak, 0, **{**LOAD, 'ar2': 2, **k})

def high(**k):
    """Callers of the hash, at the better of the prices g0/2 and g0/4."""
    return max((x for s in (1, 2) if (x := ladder.bits(0, s, 1, **{**LOAD, **k}))), default=None)

print('log2 of the queries that each level faces when the bound reaches 1 (g0/4, counted circuits)')
NAME = dict(G='block proof', B='batch', K='wallet proofs', H='history proof', sig='signer')
for name, k in (('tower, supply', S()), ('tower, theft', A()), ('seal, supply', {**S(), **SEAL}), ('seal, theft', {**A(), **SEAL})):
    trace = []
    b = low(info=trace, **k)
    idle = ladder.flo(QUARTER, em=0, **LOAD, **k)
    print('  %s: %s bits, idle bound 2^%.2f;' % (name, down(b), idle), ', '.join('%s %.1f' % (NAME[x[0]], x[1]) for x in trace if x[0] in NAME))

print('four levels at other round errors: least and greatest bits')
for name, e in (('short tower', (132, 132, 132, 140)), ('graded, but history at 140', (132, 136, 136, 140))):
    print('  %s, supply: %s to %s' % (name, down(low(e=e)), down(high(e=e))))
for name, e in (('short tower', (132, 132, 132, 127)), ('graded, but signer at 127', (132, 136, 136, 127))):
    print('  %s, theft: %s to %s' % (name, down(low(ev='A', e=e)), down(high(ev='A', e=e))))

print("the seal's low end for supply, with charges added one after another")
k = {**S(), **SEAL}
r = 2 ** (3 * (15.85 - 16.22))   # TurboSHAKE128's collision term over BLAKE3's
for name, more in (('as tabulated', {}), ("SHA-256 at BLAKE3's price", dict(col=3.6 * (2 + r) / (1 + r))),
                   ('2^11 proofs per second', dict(rp=307))):
    k.update(more)
    print('  %s: %s' % (name, down(low(DEAR, **k))))

print('low ends at 2^11 proofs per second (tower supply, theft; seal supply, theft):',
      *(down(min(low(s, rp=307, **e, **t) for s in (QUARTER, DEAR))) for t in ({}, SEAL) for e in (S(), A())))
print('seal, supply, at 2^41 and 2^42 headers:', *(down(low(W=w, **S(), **SEAL)) for w in (41, 42)))
print('seal, supply, negligible round errors, without and with tickets on wallet proofs')
for name, s in (('Keccak at g0/4', QUARTER), ('Keccak at 0.9 g0', DEAR)):
    print('  %s:' % name, *(down(low(s, e=(200, 200, 200, 220), **SEAL, **x)) for x in ({}, CT)))

# Blocks of 6,000 payments. The loads take a block's limits from 2^21 bytes of bodies, which hold 13,443 of the least
# payments (156 bytes). An ordinary payment with the default memo has 2,272 bytes, so 6,000 of them need more room.
def heavy(**k):
    """Supply integrity with counted circuits at g0/4: bits at 8, 32, 48 and 64 attempts, and the idle bound at 32."""
    bits = [down(ladder.bits(1, QUARTER, 0, **S(), **F(n), **k)) for n in (8, 32, 48, 64)]
    return '%s; idle bound 2^%.2f' % (' '.join(bits), ladder.flo(QUARTER, em=0, **S(), **F(32), **k))

def recount(room, batches):
    """The loads counted again for room bytes of bodies, plus 0.3 and rounded up."""
    load_counts.PAYMENTS = room // 156
    count, tops = load_counts.counts(Prices(), True)[:2]
    digest = 2 ** 21 / 64 * load_counts.G0['B']
    more, largest = (room / 2 ** 21 - 1) * digest, tops[6]   # the largest top now fits in a block
    calls, gates = count['test_top']
    count['test_top'] = (max(calls, largest['test_calls'] + load_counts.list_calls(room // 156)),
                         max(gates, largest['test'] + digest) + more)
    count['test_header'] = (count['test_header'][0], count['test_header'][1] + more)
    count['dec_one'] = (None, max(count['dec_one'][1], largest['decode']))
    charge = {k: tuple(x and ceil(10 * (log2(x) + .3)) / 10 for x in v) for k, v in count.items()}
    charge['dec_tops'] = (None, charge['dec_tops'][1] - log2(batches / 96))   # the ladder scales it by batches / 96
    return charge

ROOM = 6000 * 2272
BATCHES = ceil(96 * ROOM / 2 ** 21)
print('supply on 6,000 payments, counted circuits at g0/4: bits at 8, 32, 48 and 64 attempts; idle bound at 32')
print('  2^21 bytes of bodies: tower %s | seal %s' % (heavy(), heavy(**SEAL)))
charge, full = dict(ladder.CHARGE), ladder.FULL
ladder.CHARGE.update(recount(ROOM, BATCHES))
ladder.FULL = log2(ROOM // 156)
print('  %.1f times the room, %d batches: tower %s | seal %s' % (ROOM / 2 ** 21, BATCHES, heavy(bat=BATCHES), heavy(**SEAL)))
ladder.CHARGE.update(charge)
ladder.FULL = full

# Classical sums, at c calls of all parties to each hash.
p = 2.0 ** -256
def solve(f, y):
    lo, hi = 0, 140
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2 ** mid) <= y else (lo, mid)
    return lo

def total(errors, hashes, grow=1):
    """Each hand-off multiplies the calls by grow."""
    return lambda c: (sum(grow ** i * c * 2.0 ** -e + (grow ** i * c) ** 2 * p / 2 for i, e in enumerate(errors, 1))
                      + hashes * (grow ** len(errors) * c) ** 2 * p / 2)

TOWER, THREE = (132, 136, 136, 160), (132, 136, 160)
print('classical bits: supply, supply with SHA-256, theft, supply if each hand-off doubles the calls')
for name, e in (('wallet proofs alone', (136, 160)), ('seal', THREE), ('tower', TOWER)):
    print('  %s:' % name, *(down(solve(f, 1)) for f in (total(e, 2), total(e, 3), total(e[:-1], 1), total(e, 2, 2))))

print('log2 alpha at P = 1/2, the same with SHA-256, and at P = 2^-20 (rounded up)')
def alpha(e, P, hashes=2): return log2(sqrt(-2 * log(1 - P) / (.999 * p))) - solve(total(e, hashes), P)
for name, e in (('seal', THREE), ('tower', TOWER), ('short tower', (132, 132, 132, 140)),
                ('short tower, wallet error doubled', (132, 132, 131, 140))):
    print('  %s:' % name, up(alpha(e, .5)), up(alpha(e, .5, 3)), up(alpha(e, 2 ** -20)))

# Classical supply integrity of the tower with the reductions' time charged (Theorem 5 of the page on graded towers), in
# BLAKE3 calls at the share g of the textbook price, when honest work has no cap: each bit sent is charged its share of a payment's test.
def uncapped(g, e_blake, e_keccak):
    calls_per_bit, gates_per_bit = (2 ** (x - 20.2) for x in ladder.CHARGE['test_payment'])   # two wallet proofs have 2^20.2 bits
    levels = ((17.65, 132, 2048, e_blake), (15.85, 136, 1024, e_blake), (17.22, 136, 1600, e_keccak), (15.85, 160, 1024, e_blake))
    def bound(c):
        gates, junk, loss = c * g * 2 ** 15.85, c * g * 2 ** 15.85, 0
        for g0, error, width, e in levels:
            calls = gates / (g * 2 ** g0) + (junk * calls_per_bit if g0 == 17.22 else 0)
            loss += calls * (2.0 ** -error + 2.0 ** -141) + calls ** 2 * p / 2
            gates *= (max(.28, e + (2363 + 4 * (width - 148)) / 2 ** g0) + .001) / g
            if g0 == 17.22:
                gates += junk * (gates_per_bit + calls_per_bit * .29 * 2 ** g0)
        return loss + sum((gates / (g * 2 ** g0)) ** 2 for g0 in (15.85, 16.22)) * p / 2
    return solve(bound, 1)

print('classical supply integrity of the tower, time charged, no cap on honest work (g0/2, g0/4)')
print('  background at the price g:', *(down(uncapped(g, g, g)) for g in (.5, .25)))
print('  background by in-place circuits:', *(down(uncapped(g, .84, 1.37)) for g in (.5, .25)))
