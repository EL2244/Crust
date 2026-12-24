#!/usr/bin/env python3
"""How much precomputation each bound of proofs/aggregate-precomputation.md bears.

Command: python3 recursion-advice.py
The first part of the target is an allowance for honest work. It and 2^85 honest calls lie above the counts of
aggregate/reduction-costs.py for the forms there, up to 2^51 aggregates. FIXED is that of two layers as a circuit.
Logarithms are to base 2. The target at g gates and U keys is max(2^-50, U 2^-c) + g 2^-145, with c = 67, or 61 where
the reduction guesses a position. The terms that precomputation adds must stay under an eighth of it for all g up to
2^143. A call of an oracle costs 2^17.2 gates and a call of the inner hash 2^16.2. Honest parties make 2^85 calls
and draw 2^54 salts. A forgery is priced at 2^203.8 gates and the digest's lattice problem at 2^310.8. A planted
matrix of the module digest costs what aggregate/reduction-costs.py counts for the first read of an address, and in
superposition what aggregate/quantum-terms.py counts for a planted read, in passes of 2^20 gates."""
import re
from math import ceil, e, exp, log, log2, sqrt
from pathlib import Path

CALL, CALL_IN, HONEST, DRAWN, FIXED = 17.2, 16.2, 85.0, 54.0, 109.3
stored = lambda name, line: float(re.search(line, (Path(__file__).resolve().parents[1] / 'aggregate' / name).read_text())[1])
MATRIX = stored('reduction-costs.out', r'a first read of an address.*? ([\d.]+) ')
MATRIX_Q = 20 + stored('quantum-terms.out', r'module +planted read: ([\d.]+) passes')
FORGE, LATTICE, LATTICE_Q = 203.8, 310.8, 289.4
US = (12, 20, 28)
GRID = [x / 4 for x in range(4 * 40, 4 * 143 + 1)]


def add(*xs):
    top = max(xs)
    return top + log2(sum(2 ** (x - top) for x in xs))


def line(g, U, c):
    return add(max(-50.0, U - c), g - 145)


def calls(g, price=CALL):
    return add(HONEST, g - price)


def largest(ok):
    if not ok(0.0):
        return None
    lo, hi = 0.0, 500.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def bears(terms, U, c=67):
    """The largest x at which the sum of the terms (x, g, U) stays under an eighth of the target."""
    return largest(lambda x: all(add(*[t(x, g, U) for t in terms]) <= line(g, U, c) - 3 for g in GRID))


def row(name, terms, c=67):
    out = [bears(terms, U, c) for U in US]
    every = [bears(terms, U, c) for U in (1, 11, 12, 17, 28)]  # the least lies at an end or where a term turns
    least = None if None in every else min(every)
    print('  %-74s %s' % (name, ' '.join('%6s' % ('none' if x is None else '%.2f' % x) for x in out + [least])))
    return out


def pair(t, theta):
    return (exp(t) - 1) / (t * (1 - theta)), log(2) / (t * theta * (1 - theta))


print('A. Constants of the lemma on fresh cells')
(F1, C1), (F2, C2) = pair(log(2), 1 / 4), pair(1 / 64, 1 / 64)
assert F1 < 1.924 and C1 < 5.34 and F2 < 1.024 and C2 < 2885
print('  t = ln 2, theta = 1/4: factor %.4f, constant %.3f; t = theta = 1/64: factor %.5f, constant %.1f' % (F1, C1, F2, C2))
print('  chains: 1.924 * 1.024^k = %s for k = 1, 2, 3; 1.024^3 = %.3f' % (', '.join('%.3f' % (1.924 * 1.024 ** k) for k in (1, 2, 3)), 1.024 ** 3))
print('  constant of a name: at most 1.924 * 1.024^2 * 2885 + 2.07 = 2^%.2f' % log2(1.924 * 1.024 ** 2 * 2885 + 2.07))
NAME, PHI = 12.6, log2(2.02)

key = lambda per=1.0, ent=256: lambda m, g, U: log2(5.34) + m + U + per + calls(g) - ent
name = lambda bits, n=0.0: lambda m, g, U: NAME + m + n + 2 * calls(g) - bits
drawn = lambda bits: lambda m, g, U: NAME + m + DRAWN + calls(g) - bits
old = lambda m, g, U: 2.05 + m + 2 * calls(g) - 512
seeds = lambda phi, W=0.0, ent=256: lambda m, g, U: phi + W + U + 1 + add(m, 0) + calls(g) - ent
inner = lambda bits, W=None: lambda m, g, U: PHI + (U if W is None else W) + log2(2 * e) + m + add(1 + 2 * calls(g, CALL_IN) - 507, calls(g) - bits)
plain = lambda bits: lambda m, g, U: PHI + U + log2(5.34) + m + calls(g) + calls(g, CALL_IN) - bits
W = log2(1008)
NC = log2(2**24 + 3)  # inputs of three trees in the shape of specs/aggregate-inner-proof.md at the caps of specs/unregistered-keys.md, with their descriptors

print('B. Largest advice m, log2 bits, at U = 2^12, 2^20, 2^28, and the least over U up to 2^28')
print(' extraction alone')
row('unregistered keys', [key(), name(443, 2), name(512, 1)], 61)
row('the same if a list of 4,032 counts as one call', [key(log2(4032)), name(443, 2), name(512, 1)], 61)
row('registered keys, drawn salt of 443 bits', [drawn(443), name(512, 1), old])
row('registered keys, hashed salt of 443 bits', [key(), name(443), name(512, 1), old])
row('flat, one key per call at most', [key(0.0), name(512, 1)])
print(' whole bounds')
lst = row('plain list, the generic term for seeds', [seeds(0.0)])
nam = row('name, salt and table from the list', [key(), name(512, 1), seeds(PHI), inner(443)])
row('the same if a list of 3,840 counts as one call', [key(log2(3840)), name(512, 1), seeds(PHI), inner(443)])
batches = lambda ns, g: add(0, calls(g) + log2(2 * 960) - ns)  # trapdoors at W = 960, if MLWE shows 2^ns samples for one secret
sampled = lambda ns: lambda m, g, U: PHI + U + 1 + batches(ns, g) + add(FIXED, g + add(0, MATRIX - CALL)) - LATTICE
few = [row('the same with the hop in the sum, W = 960, 2^%d samples per trapdoor' % ns, [key(), name(512, 1), seeds(PHI), inner(443), sampled(ns)]) for ns in (17, 18, 19)]
assert [[int(x) for x in r] == [int(x) for x in nam] for r in few] == [False, False, True]
planted = lambda m, g, U: PHI + add(U, min(U, log2(4 * 960)) + MATRIX - CALL) + 1 + add(m, 0) + calls(g) - 256
row('the same if the gates of planted matrices count as trials of seeds', [key(), name(512, 1), planted, inner(443)])
row('the same with a salt of 320 bits', [key(), name(512, 1), seeds(PHI), inner(320)])
row('the same with seeds of 192 bits', [key(1.0, 192), name(512, 1), seeds(PHI, 0.0, 192), inner(443)])
row('plain list with seeds of 192 bits', [seeds(0.0, 0.0, 192)])
row('entropy of keys read from unforgeability alone (2^25 gates over the price)', [key(1.0, FORGE - 25)])
row('flat', [key(0.0), name(512, 1), seeds(PHI)])
row('the same if a list of 1,024 counts as one call', [key(10.0), name(512, 1), seeds(PHI)])
row('registered flat', [key(), name(512, log2(3)), old, seeds(PHI)])
chained = lambda m, g, U: 56 + m + 2 * calls(g) - 512
row('flat, keys hashed again under a name from their tr, with chained states', [key(), chained, seeds(1.05)])
tree = lambda m, g, U: 1.05 + W + add(log2(324) + NC, log2(2 * e * 16)) + m + calls(g, CALL_IN) - 448
by_position = [key(), name(443, 2), name(512, 1), seeds(1.05, W), inner(443, W), tree]
row('table drawn after the advice, by position', by_position, 61)
row('the same on the target of a list', by_position)
row('table drawn after the advice, by address, hashed salt', [key(), name(443), name(512, 1), old, seeds(1.05), inner(443)])
row('table drawn after the advice, by address, drawn salt', [drawn(443), name(512, 1), old, seeds(0.11), inner(443)])
for bits in (256, 192, 128):
    period = lambda m, g, U, bits=bits: log2(7.5) + m + 32 + calls(g) - bits
    row('a salt for each of 2^32 periods, %d bits, its own term' % bits, [period, name(512, 1)], 61)
    if bits == 256:
        row('the same with the seeds of 1,008 U forgers', [period, name(512, 1), seeds(PHI, W), inner(443, W)], 61)
        row('the same on the target of a list', [period, name(512, 1), seeds(PHI, W), inner(443, W)])
print(' single terms and other routes')
row('two names of 512 bits', [name(512, 1)])
row('chained states, 2^56 m Q^2 2^-512', [chained])
row('inner game by the direct count, salt of 443 bits', [inner(443)])
row('inner game by the direct count, salt of 320 bits', [inner(320)])
row('inner game by the lemma on fresh cells, salt of 443 bits', [plain(443)])
row('inner game by the lemma on fresh cells, salt of 320 bits', [plain(320)])
row('presampling, reductions hold m Q cells at 2^19 gates each', [lambda m, g, U: 1 + U + m + calls(g) + 19 - FORGE])
row('presampling in additive form, used twice', [lambda m, g, U: 1 + (1 + m + U + 1 + calls(g) - 256) / 2])
none = row('control: keys with no entropy', [key(1.0, 0)])
assert none == [None] * 3 and all(2 < a - b < 4 for a, b in zip(lst, nam))

print('C. Largest count of offline calls Q0, log2, at U = 2^12, 2^20, 2^28, and the least over U up to 2^28')
lin = lambda k, ent: lambda x, g, U: k + x + U - ent
flat = lambda k, p=1: lambda x, g, U: k + p * x
off = lambda bits, n=0.0: lambda x, g, U: n + x + calls(g) - bits
table = [flat(W + NC - 448), lambda x, g, U: W + x + add(calls(g) - 443, 1 + calls(g, CALL_IN) - 507)]
hop = lambda k: lambda x, g, U: k(U) + x + CALL - LATTICE
row('plain list, the generic term for seeds', [lin(0, 256)])
row('no name, the plain bound: Q0 2^-142 + Q0^2 2^-257', [flat(-142), flat(-257, 2)], 61)
row('no name, uniform inner hash: Q0^2 2^-257', [flat(-257, 2)], 61)
row('outer calls named, constant inner salt', [lin(1, 256), off(512, 1), lin(W, 256), lin(W, 256), flat(W + log2(161) - 449, 2), hop(lambda U: W)], 61)
std = row('unregistered keys as specified', [lin(1, 256), off(443, 2), off(512, 1), lin(W, 256), hop(lambda U: W)] + table, 61)
row('  the same on the target of a list', [lin(1, 256), off(443, 2), off(512, 1), lin(W, 256), hop(lambda U: W)] + table)
row('  the same if a list of 4,032 counts as one call', [lin(log2(4032), 256), lin(W, 256)], 61)
row('  its hop alone', [hop(lambda U: W)], 61)
row('  its inner game alone, on a function', table, 61)
row('  chaining values on a permutation, Q0^2 2^-507', [flat(W - 507, 2)], 61)
row('  if offline gates count against the forger in full', [lin(W + CALL, FORGE)], 61)
row('  if offline calls counted toward the inner round error', [flat(W - 218)], 61)
row('registered keys, hashed salt', [lin(1, 256), off(443), off(512, log2(3)), lin(0, 256), hop(lambda U: U + 1)])
row('  the same by the second form of Theorem 3, at the rate 1/(16 W)', [lin(1, 256), off(443), off(512, log2(3)), lin(0.09, 256), hop(lambda U: 17.1)])
row('registered keys, drawn salt', [flat(DRAWN - 443), off(512, log2(3)), lin(0, 256), hop(lambda U: U + 1)])
row('  if offline gates count against the forger in full', [lin(CALL, FORGE)])
few = [row('name, salt and table from the list, W = 960, 2^%d samples per trapdoor' % ns,
           [lin(1, 256), off(512, 1), lin(0, 256), lambda x, g, U: U + 1 + batches(ns, g) + x + CALL - LATTICE]) for ns in (65, 62, 61)]
assert [min(r) >= 184 for r in few] == [True, True, False]
row('flat', [lin(0, 256), off(512, 1), lin(0, 256)])
row('registered flat', [lin(1, 256), off(512, 2), lin(0, 256)])
row('registered flat with an unnamed tree of keys, if its rows are new', [flat(DRAWN - 256)])
print('  offline gates at Q0 = 2^%.0f: 2^%.1f' % (min(std), min(std) + CALL))
print('  calls at which a collision term reaches 1/2: outer 2^128.0; inner 2^%.1f, or 2^%.1f in the sum over 1,008 positions'
      % ((448 - log2(161)) / 2, (448 - log2(161) - W) / 2))
ctl = row('control: seeds of 64 bits', [lin(W, 64)], 61)
assert ctl[2] is None and 181.5 < min(std) < 182.5

print('D. The table from the list')
for U in US:
    ok = lambda ns: all(sampled(ns)(0, g, U) <= line(g, U, 67) - 3 for g in GRID)
    print('  U = 2^%d: least count of MLWE samples for one secret, for the hop alone at W = 960, 2^%.1f' % (U, next(x / 10 for x in range(110, 1400) if ok(x / 10))))
print('  a planted matrix costs 2^%.1f calls; the forger keeps the target up to U = 2^%.1f' % (MATRIX - CALL, FORGE - (MATRIX - CALL) - 148 - PHI))
print('  against W U forgers: gains %.1f bits, pays %.1f and %.1f, net %.1f' % (log2(960), PHI, MATRIX - CALL, log2(960) - PHI - (MATRIX - CALL)))
q, q2 = 8380417, 8257537
P = q * q2
step = P // 1655
noise = lambda n: n * 256 * 6 * 1338 + 4097 * 4195894 // 2
ring = lambda n: 6 * 256 * (5 * 1654 + 5 * 1022 + 255) * n + 4096 * 25590 + 67084670
assert noise(4096) == 17013256987 and noise(6000) > step // 2
print('  noise stays under its limit up to %d positions (module) and %d (ring); control: 6,000 positions pass it'
      % (max(n for n in range(1, 9000) if noise(n) < step // 2), max(n for n in range(1, 5000) if ring(n) < step)))
for n in (1, 960):
    print('  share of tables of %d uniform matrices that have a trapdoor: under 2^%d'
          % (n, ceil(log2(n) + 8192 * log2(3) + 1024 * n * (log2(13) - log2(P)))))
print('  hash output for 683 positions: %.1f MB (ring), %.1f MB (module); 683 key hashes fill %d blocks of 128 bytes; 683 key digests take %d calls'
      % (51600 * 683 / 1e6, 57936 * 683 / 1e6, ceil((8 + 64 * 683 + 17) / 128), 16 * 683))

print('E. Quantum calls, classical advice; the classical target and caps on depth of 2^40, 2^64 and 2^96; U = 2^12, 2^20, 2^28')
c = sqrt(1 / log(2))
k1, k2 = (8 / 3) * (2 * sqrt(2 * (1 + c))) ** 2, (16 / 3) * 4
print('  constants: factor %.3f, root term %.1f, linear term %.1f' % ((8 / 3) * c * c, k1, k2))
assert (8 / 3) * c * c < 3.85 and k1 < 47 and k2 < 22
LINES = [(40, 40), (64, 64), (96, 73)]


def qbears(term, U, cc=67):
    def ok(m):
        if any(term(m, -999, -999, calls(g), U) > line(g, U, cc) - 3 for g in GRID):
            return False
        for cap, d0 in LINES:
            for g in [x / 4 for x in range(4 * 30, 4 * (157 - d0) + 1)]:
                qq = g - 18.02
                if term(m, qq, min(cap - log2(126), qq), calls(g), U) > add(max(-50.0, U - cc), g + d0 - 159) - 3:
                    return False
        return True
    return largest(ok)


show = lambda xs: ' '.join('%6s' % ('none' if x is None else '%.1f' % x) for x in xs)
root = lambda m, qq, d, qc, U: add(log2(47) + (m + d + 1 + qq + U - 256) / 2, log2(22) + m + 1 + qc + U - 256)
print('  fresh cells, root term, key hashes as the source:', show([qbears(root, U) for U in US]))
swap = lambda m, qq, d, qc, U: 4 + m + 1 + add(qq, qc) + U - 256
print('  steps that count calls alone, 16 m Q mu:', show([qbears(swap, U) for U in US]))
for n, what in ((32, 'all values drawn ahead, one swap'), (64, 'a swap at each draw')):
    term = lambda m, qq, d, qc, U: 4 + n + m + add(qq, qc) - 256  # the target stands lowest up to U = 2^11
    print('  2^32 periods, 256 bits, %s, and the least over U: %s' % (what, show([qbears(term, U, 61) for U in US + (11,)])))
print('  control, keys with 128 bits:', show([qbears(lambda m, qq, d, qc, U: root(m, qq, d, qc, U + 128), U) for U in US]))
assert qbears(lambda m, qq, d, qc, U: root(m, qq, d, qc, U + 128), 20) is None
for honest in (False, True):
    n1 = n2 = 0
    need = {12: 0, 28: 0}
    for cap, d0 in LINES:
        for g in [x / 4 for x in range(160, 4 * (157 - d0) + 1)]:
            qq = add(HONEST, g - 18.02) if honest else g - 18.02
            t = add(-47, g + d0 - 159) - 4
            n1, n2 = max(n1, 2 + 20 + log2(27) + 3 * qq - t), max(n2, 4 + 20 + qq + log2(960) - t)
            for U in need:
                tt = add(max(-50.0, U - 67), g + d0 - 159) - 3
                need[U] = max(need[U], log2(54) + 3 * qq + add(FIXED, g + MATRIX_Q - 18.02) - (65 - log2(1920)) + 2 * (3 + U - tt))
    what = 'counted' if honest else 'left out'
    print('  hidden marks at U = 2^20, honest calls %s: random part %d bits, mark %d + log2 m bits, so log2 m <= %d in 512 bits' % (what, ceil(n1), ceil(n2), 512 - ceil(n1) - ceil(n2)))
    print('  small-range tables, honest calls %s: MLWE must cost 2^%d (U = 2^12) and 2^%d (2^28) gates, against 2^%.0f' % (what, ceil(need[12]), ceil(need[28]), LATTICE_Q))

print('F. What names and salts cost')
blocks = lambda words: ceil((8 + 8 * words + 17) / 128)
for what, words in (('unregistered keys, one inner proof', 36 + 4 * 46 + 23), ('unregistered keys, four', 36 + 4 * 49 + 4 * 23),
                    ('registered keys, four inner proofs of 4,096 slots', 36 + 4 * 49 + 4 * (2 + 64 + 7))):
    print('  blocks of 128 bytes in the hash of the statement, %s: %d' % (what, blocks(words + 8)))
print('  key digests under a new salt at 683 entries: %d calls, %.2f ms at 26.6 ns a call' % (16 * 683, 16 * 683 * 26.6e-6))
print('  salt: 5 lanes, a lane less its 5 counter bits, and a lane: %d bits' % (5 * 64 + 59 + 64))

print('G. A digest in two levels (ring form)')
for rows in (8, 16):
    b = 13
    second = ceil(2928 * 64 / (4096 * b))
    room = P // 2 ** b - 6 * 4096 * (2 ** b - 1) * rows
    drop = max(r1 + r2 for r1 in range(30) for r2 in range(40) if 4096 * 2 ** r1 + 2 ** r2 < room)
    spare = 16 * rows + 16 * second
    per = (1024 - spare) // rows
    print('  %d rows of %d: %d entries, %d pairs (%.1f times fewer), %d spare slots, %d words against 2928'
          % (rows, per, per * rows, per + rows, per * rows / (per + rows), spare, second * 4096 * (92 - drop) // 64))
over = P // 2 ** 14 - 6 * 4096 * (2 ** 14 - 1) * 16
print('  control: digits of 14 bits at 16 rows leave room %d, which is negative' % over)
assert over < 0
