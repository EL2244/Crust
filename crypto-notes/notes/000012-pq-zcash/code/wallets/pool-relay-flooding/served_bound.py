# served_bound.py: weights, fees, the times of the theorem Served, and the page's other small counts.
# Fees are in bytes (price = 1). Sizes on chain come from the logged design's byte model.
import os, sys
from math import ceil, exp
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../shared/logged-design')
import block_bytes as chain

W, U, TICK, DUE, GAP = 4_000_000 - 3 * 2**17, 2560, 10, 4, 75
WMAX = W / 24                                # heaviest item
DELAY = 0.2                                  # round trip to the peer, in seconds
MEMO = 1730                                  # memos of a default payment, with 30-byte random values
BARE = round(chain.form(2, p=0))             # bundle and stubs, with one nullifier per input


def body(K): return 128_000 + 240 * K        # bytes relayed per group, as in pool.py
def rate(b): return 1 + 4**b / 10            # least fee per byte of weight in band b
def F(j): return (W - WMAX) * rate(j)        # least fees of a template filled from bands >= j
def a(j): return sum(1 / rate(i) for i in range(j, 40))
def largest_ask(K): return WMAX + 16 * body(K)


def byte_term(j=0, K=256, liars=0):
    return a(j) * F(j) * (body(K) + U) / U + 3 * largest_ask(K) * (1 + liars)


def t_b(grant, t_c, K=256, liars=0, check=1):    # grant in Mbit/s, times in seconds
    t_f = check + TICK + (DUE + DELAY) * (1 + liars) + byte_term(0, K, liars) / (grant * 125_000)
    return t_f + TICK + 2 * t_c


def cell(t): return '%.1f s (%.0f%% of gaps are longer)' % (t, 100 * exp(-t / GAP))


for j in range(3):
    print('band %d: F %.2f MB, a %.2f, byte term %.0f MB' % (j, F(j) / 1e6, a(j), byte_term(j) / 1e6))
print('largest ask %.2f MB, least grant for Served %.1f Mbit/s (%.1f at K = 512)' % (largest_ask(256) / 1e6, *(3 / (2 - DELAY) * largest_ask(K) / 125_000 for K in (256, 512))))
print('pooled fee per entered body %.0f, groups backed by F_0 %.0f' % (U / a(0), a(0) * F(0) / U))
lone = W / 60 * rate(0)
print('least fee of a lone block proof %.0f, in band 1 %.0f' % (lone, W / 60 * rate(1)))
for name, size in ('with memos', BARE + MEMO), ('without memos', BARE):
    w = max(size + 128, U)
    fit = max(n for n in range(1, 6000) if n * size + chain.direct(n, chain.S['Q']) <= 4e6)
    print('%s: minimum fee %d, weight %d, least fee %.0f (%.1f times), lone block proof %.0f times; per second by bytes %.1f, by weight %.1f; miner keeps %.2f per byte of weight'
          % (name, size, w, w * rate(0), w * rate(0) / size, lone / size, fit / GAP, W / w / GAP, rate(0) - size / w))
print('16 groups without memos: miner keeps %.2f per byte of weight' % (rate(0) - chain.form(32, p=0) / (16 * U)))
for t_c in 15, 25:
    print('template in %d s' % t_c)
    print('  already pooled:', cell(1 + 1.5 * t_c))
    for g in 750, 125, 75:
        t = t_b(g, t_c)
        print('  grant %d Mbit/s: %s; a liar adds %.1f s, K = 512 adds %.1f s' % (g, cell(t), t_b(g, t_c, liars=1) - t, t_b(g, t_c, K=512) - t))
fixed = 2 * TICK + DUE + DELAY               # the part of t_b that does not depend on the size of a block
shares = (100 * exp(-t / 25) for t in (t_b(125, 15), t_b(75, 25), fixed))
print('gaps of mean 25 s longer than 96 s: %.1f%%, than 143 s: %.2f%%, than the fixed part: %.1f%%' % tuple(shares))
print('fixed part: %.1f s' % fixed)
print('block proof of the longest list (capacity, groups, kB):',
      [(K, n, round(chain.direct(n, chain.S[s]) / 1e3)) for K, s in ((128, 'Q128'), (256, 'Q'), (512, 'Q512')) for n in [ceil(2**21 / (1536 + 2 * K)) - 1]])
built = {tuple(r[:3]): float(r[3]) for r in map(str.split, open(os.path.dirname(os.path.abspath(__file__)) + '/build_times.out')) if len(r) == 4}
for cores in '6', '3':                       # 1,330 groups, tested at 0.8 ms each
    print('a full template on %s cores, with its test: two lists %.1f s; merged from nothing %.1f s'
          % (cores, 2 * built['unmerged', cores, '665'] + 1330 * 8e-4, built['merge', cores, '1330'] + built['merged', cores, '1330'] + 1330 * 8e-4))
subroots = 512 * 342                         # rule 8's charges in microseconds, at K = 512 on full epochs: two epochs and four types in a list
block_proof = 5000 + 4 * 8000 + 2 * (500 + subroots / 32) + 4 * subroots / 40
slow = 8500 + subroots / 17
print("seconds charged: the miner's own cover %.2f, the lane %.2f; merge proofs of a tree %.0f microseconds a group"
      % ((2 * block_proof + 16 * slow) / 1e6, (block_proof + 8 * slow + 48 * 800) / 1e6, (2 * 300 + 2 * subroots / 110) / 4 + 400 / 3))
print('cores to admit payments at 2.5 ms each, on an intake of 1 Gbit/s: %.1f' % (125e6 / body(256) * 2.5e-3))
print('offers of full pools: %.2f MB, at 8 counts a unit of weight and 12 bytes a count' % ((7 * W + 3 * U + WMAX) / U * 8 * 12 / 1e6))
least = 8 * (body(256) + U)
print('least grant %.1f Mbit/s (%.1f at K = 512); grants on 1 Gbit/s: %d of 100 Mbit/s, %d of the least' % (least / 125e3, 8 * (body(512) + U) / 125e3, 10, 125e6 // least))
print('offers before a ban %.1f MB per tick; a stranger offers %d default payments per tick' % (3 * 2**18 * 12 / 1e6, 2**9 // (4 + 2)))
print('a pull: %.1f MB (template, 16 tops of 232 kB, heads of up to 612 bytes)' % ((W + 100e3 + 16 * 232e3 + W / U * 612) / 1e6))
turn = 3 * (body(256) + U)
print("a turn among 128 strangers: %.2f GB of intake, %d turns for the largest ask" % (4 * 128 * turn / 1e9, ceil(largest_ask(256) / turn)))
print('walls: W / a_0 = %.2f MB; rivals of 25 heavy items %.0f kB' % (W / a(0) / 1e6, 13 * U * rate(0) / 1e3))
fill, big = 2819, int(W // (16 * U))         # pool case 29: fillers; rivals with 31 of their inputs, then with 5, and one more input each
small = ceil((fill - 31 * big) / 5)
print('a wall two nodes out: %d groups of rivals, %d groups of their rivals' % (16 * big + 3 * small, ceil((big + small) / 2)))
print('lane: units in a full light pool %d; blocks to wait by number of peers' % (6 * W / U + 3), {c: round((6 * W / U + 3) / max(24 / c - 3, 1)) for c in range(1, 9)})
print('a block of 4 MB on 136 links at 1 Gbit/s: %.1f s' % (136 * 4e6 / 125e6))
