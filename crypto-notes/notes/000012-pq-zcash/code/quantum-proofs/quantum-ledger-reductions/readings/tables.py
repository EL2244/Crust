#!/usr/bin/env python3
# The figures of Tables 1, 3 and 5 of the page, and of the key search in Section 6.
# Sizes follow from the formats. Times are in units, eight to a call of the permutation, on the full chain of Section S3.
import os, sys
from math import ceil, log2, pi, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
import classical
import flat_bound as fb
from flat_bound import LOADS, SETS

n = 2                                    # inputs, and outputs
calls = lambda length: (length + 8 + 135) // 136          # calls of the permutation for an input, with its padding lane

print('Table 1: what each change adds to the base set, at 910 payments a block')
base = classical.leaf(128, 7)            # the six-round body at year 20
def extra_on_chain(body_calls, column_lanes=0, stub=0):
    block = lambda lanes: classical.seal('U', lanes, 1024, 116, 32)[0]
    return stub + (block(base['lanes'] + 25 * body_calls + 128 * column_lanes) - block(base['lanes'])) / 910
first = 32 + 64 * (2 * n + 1) + 32 * (n + 1) + 17088 + 128 * 64      # bytes of the first message: key, ports, top nodes
plan, outputs = 72 + 24 + 64 * n, n * (208 + 72 + 8)                # pins: B, and ow, tv, vx for each output
pin_ports = plan + outputs - 64                                      # B was a 64-byte digest
pin_tie = n * calls(208 + 72 + 64) + calls(plan + 208 + 72 + 64) - 1
key_ports = 64 + 184 + 240 * n                                       # tg, and the short witness
tag_column, tag_stub = 20, 16 * 7                                    # Section S5: bytes added to a column, and to the stub
grow = lambda ports: calls(first + ports) - calls(first)
lanes = lambda extra: ceil((90 + extra) / 8) - ceil(90 / 8)          # a column has 90 bytes beside its rows and its path
for name, ports, more_calls, column, stub, header in (('pins', pin_ports, pin_tie, 0, 0, 32), ('key', key_ports, 0, 0, 0, 32), ('tags', key_ports, 0, tag_column, tag_stub, 0)):
    print('  %-4s on chain %.1f, header %d, body %d' % (name, extra_on_chain(grow(ports) + more_calls, lanes(column), stub), header, ports + 128 * column))
print('  address: %d bytes, with pins %d' % (64 + 1184, 64 + 72 + 1184))       # pk, or ak and the pin of nk; then the ML-KEM-768 key

print('Table 3: the sets')
W = SETS['W134']
for name, S in (('base', SETS['base']), ('middle', SETS['middle']), ('W', W)):
    error = max(e * 2.0 ** -b for e, b in zip(S['ep'], S['b']))
    if name == 'W': body = [fb.size(S, rows)[0] + 8 for rows in (17, 21, 29)]            # 8 bytes of framing
    else: body = [classical.leaf(S['t'], 7 + (name == 'middle'), rows)['body'] for rows in (17, 21, 29)]
    stub = len(S['b']) * S['d'] // 8
    print('  %-6s columns %d, digests %d x %d, cm %d, round error 2^%.2f, transaction and stub %d' % (name, S['t'], len(S['b']), S['d'] // 8, S['om'] // 8, log2(error), round(classical.form(S)) + stub))
    print('         body at years 10, 20, 40:', *(['without the key', *body, '; with it', *[b + key_ports for b in body]] if name != 'W' else ['with the key', *body]))
print("  W's widths add %d bytes on chain to a six-round payment" % (6 * (59 - 52) + n * (60 - 57)))
k, l, t = 13312, W['l'], W['t']
print('  62 columns of W before grinding: 2^%.0f; at half the distance 2^%.0f; at the Johnson radius 2^%.0f' % (log2(W['ep'][-1]), t * log2((l + k) / 2 / l), t / 2 * log2(k / l)))

print('Section 6: the search, in calls')
N, search = 2.0 ** 38, pi / 2 * 2.0 ** 128
collision = lambda time, bits: log2(4 / 3) + 3 * log2(time) - bits                       # Lemma Y(a)
print('  one search 2^%.2f, %.1f deep; two searches 2^%.2f; a guess among 2N\' = 4N inputs and outputs is right with 2^%.0f' % (log2(search), int(10 * log2(search)) / 10, log2(2 * search), -log2(4 * N)))
for bits in (456, 480, 512):
    print('  collision on %d bits: 2^%.1f in calls, 2^%.1f at eight units a call' % (bits, collision(2 * search, bits), collision(16 * search, bits)))

print('Table 5: set W at q = 2^63, the parameters of Section S13, key searched')
S, load, share = W, LOADS['caps'], 2.0 ** -8
choice = lambda x, e, gap, zeta, C, delta: (2.0 ** x * S['ep'][-1], e, gap, zeta, C, .25, .5, 15, delta, 4)
def programs(variant, parameters):
    log = {}
    fb.eng(S, 63, load, 'Y', parameters, variant, 'KL', log_=log)
    return log
log = programs('key', choice(116, .7, .005, .2, 4, 80))
N, Q, T, T1, _, _, _, tK = fb.run(S, 63, load, None)
print("  T 2^%.1f, T' 2^%.1f, t_K 2^%.1f; for an idle attacker T 2^%.1f" % (log2(T[0]), log2(T1[0]), log2(tK[0]), log2(fb.run(S, 20, load, None)[2][0])))
_, _, _, _, qc, queries, _, _ = fb.run(S, 20, load, None)
names = 64 * queries ** 3 * 2.0 ** -256
print('  an idle attacker: q_c 2^%.1f, Q 2^%.1f, epsilon_Z 2^%.1f with the key and 2^%.1f with pins, kappa 2^%.1f'
      % (log2(qc), log2(queries), log2(names), log2(N * names), log2(fb.rest(S, 20, load, 'Y', 'key')[0])))
digests = 7 * max(fb.col(T1, S['d'], bound) for bound in 'YMD')
print("  of epsilon_u: collisions of digests 2^%.0f, T^2 2^-251 = 2^%.1f" % (log2(digests), 2 * log2(T[0]) - 251))
def row(name, weight, t1, t2, used):
    success = lambda bits, bound: fb.clp(t1, t2, bits, bound) if t2 else fb.col(t1, bits, bound)
    least = [next(b for b in range(64, 999) if weight * success(b, bound) <= share) for bound in 'RYMD']
    print('  %-26s times %s; weight 2^%.2f, threshold 2^%.2f; bits on R, Y, M, M2: %d %d %d %d; in W %d'
          % (name, ', '.join('%.1f' % log2(x[0]) for x in (t1, t2) if x), log2(weight), log2(share / weight), *least, used))
_, t1, t2, on_digest, on_h = log['rows'][0]
row("entry game, stub's digest", 1.002 / .7 * on_digest, t1, t2, S['d'])
row('entry game, h', 1.002 / .7 * on_h, t1, t2, 512)
t1, t2, fill, find = log['fill']
row('Fill', fill, t1, t2, 512)
print('  Fill on M2 needs a capacity of', ceil(fb.CAP + log2(fill * fb.clp(t1, t2, 999, 'D') / share)))
row('Find', find, fb.ad(t1, tK), None, 512)
t1, t2, fill, find = log['charge fill']
tries = (1 - .81875 ** 4) / (1 - .82 ** 4)                           # Theorem E rounds 1 - b' up to 0.82 for the charge
row('Fill for a charge', fill * tries, t1, t2, 512)
row('Find for a charge', find * tries, fb.ad(t1, T1), None, S['om'])
row('one run, 254 bits', 1, T1, None, S['nm'])
row('two keys', 16 * N, fb.mul(2, tK), None, 512)
row('(X2)', 4 * N, fb.mul(2, tK), None, S['om'])
row('(X1)', N * N / 2, fb.mul(2, tK), None, 512)
print('  with the read, at its parameters in Section S13, Fill takes 2^%.1f' % log2(programs('read', choice(117, .75, .05, .1, 2, 52))['fill'][0][0]))
