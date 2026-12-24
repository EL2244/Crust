#!/usr/bin/env python3
# Chooses the shapes in shapes.txt and evaluates their round errors exactly.
# A rule fixes (k, d, g) for each level. Each shape gets the least final length that holds its blocks,
# and each level the least number t of openings for which all round errors are at most 2^-bits, with 128 bits unless stated.
import os
from fractions import Fraction as Fr
from math import ceil
here = os.path.dirname(os.path.abspath(__file__))
src = open(here + '/../../../short-proofs/blake3-leaf-proof/shapes.py').read()
exec(src[:src.index("S='''")] + src[src.index('def pick'):src.index('E={}')])  # lg, table, pick: errors from integer certificates

def calls(s, rounds=0):
    """Hash calls of the verifier, with the given number of rounds in steps 4b and 4c."""
    a = list(map(int, s.split(','))); nb, rows, zk, nf = a[0], a[1], a[3], a[6]; lv = [a[i:i + 4] for i in range(7, len(a), 4)]
    w, ns, m = rows + 3 * zk, 8 * zk, nb + 8
    c = 1 + ceil((3 + w + ns if zk else 4) / 8) + 24 + m + 3 + 14 + 25 + lv[0][0] + 3 * zk + rounds
    for l, (k, d, t, g) in enumerate(lv):
        m -= k; last = l + 1 == len(lv); leaf = w + ns if l == 0 else 3 << k
        c += (3 * nf // 8 + 1 + m if last else 2 + lv[l + 1][0]) + ceil(((g + t * d + 63) // 64 - 1) / 4)
        c += t * ((leaf + 3) // 8 + 2 * (d // 3) + d % 3) + t // 2
    return c

def errors(s): return table(s, pick(s))

def choose(nb, rows, zk, blocks, rule, bits=128):
    nf = ceil(4 * blocks / 2 ** sum(k for k, d, g in rule[1:])); t = [64] * len(rule)
    text = lambda t: ','.join(map(str, [nb, rows, 1, zk, 8 * zk, 0, nf] + [x for (k, d, g), u in zip(rule, t) for x in (k, d, u, g)]))
    if not zk: t = [128] * len(rule)
    for l in range(len(rule)):
        lo, hi = 8, t[l]
        while lo + 1 < hi:
            u = (lo + hi) // 2; s = text(t[:l] + [u] + t[l + 1:])
            try: ok = all(lg(e) >= bits for a, e in errors(s)[0] if a[-1] == str(l))
            except (AssertionError, ZeroDivisionError): ok = False
            lo, hi = (lo, u) if ok else (u, hi)
        t[l] = hi
    return text(t)

MAIN, FAST = [(6, 12, 18), (4, 12, 19)], [(6, 11, 18), (4, 11, 18)]
LONG, MERGE = [(6, 13, 19), (4, 13, 19), (3, 12, 13)], [(6, 12, 18), (4, 11, 18), (4, 10, 15)]
S, R = {}, {}  # shapes; rounds of steps 4b and 4c
APPROVAL, WRAP = [(6, 15, 20), (5, 13, 18)], [(6, 16, 20), (4, 15, 22)]
S['approval'] = choose(13, 52, 0, 80 + 16 * 271, APPROVAL)
S['approval2'] = choose(13, 51, 0, 80 + 16 * 445, APPROVAL)
for x in ('', '2'): S['wrap' + x] = choose(11, 50, 0, 1 + 64 + calls(S['approval' + x]), WRAP)
# 65 blocks hold masks and public words; the member with a child makes 158 calls besides verifying the wrap
cells = [('one', 10, 634, 0), ('both', 11, 982, 0), ('two', 10, 634, 2), ('four', 11, 1176, 0), ('child', 11, 158 + calls(S['wrap']), 44), ('all', 11, 158 + calls(S['wrap2']), 46)]
for x, rule in (('', MAIN), ('-fast', FAST)):
    for n, nb, c, r in cells: S[n + x], R[n + x] = choose(nb, 51, 1, 65 + c, rule), r
S['sixteen'], R['sixteen'] = choose(13, 52, 1, 192 + 16 * 271, LONG), 0
# sixteen verifiers of the cell 'sixteen' have more products than a shape with 2^15 blocks has rows
for n in list(R): S['merge-' + n] = choose(16 if n == 'sixteen' else 15, 52, 0, 144 + 16 * calls(S[n], R[n]), MERGE)
S['pair'] = choose(12, 52, 0, 4096, [(6, 11, 19), (5, 11, 17)])
with open(here + '/shapes.txt', 'w') as f:
    for i, (n, s) in enumerate(S.items()): f.write('%s %s@%d\n' % (n, s, i + 1))
print('name, shape, verifier calls, bits of the weakest round, of alpha with degree e + 3 = 11, and of an added round; (n, D, A, L, (B, m, b, h)) per level')
for n, s in S.items():
    r, P, lv = errors(s); L0 = P[0][3]
    print(n, s, calls(s, R.get(n, 0)), '%.2f %.2f %.2f' % (lg(max(e for a, e in r)), lg(Fr(11 * L0, q)), lg(Fr(L0, q))), P)
print('privacy bound sqrt(2 N n0 2^(256 - 512)), bits at N = 1 and 2^40')
for n, s in [('main', '11,49,1,1,8,0,512,6,12,48,18,4,12,28,19')] + [(n, S[n]) for n in R]:
    a = list(map(int, s.split(','))); print(n, '%.1f %.1f' % tuple(lg(Fr(2 * N * (a[9] << a[8]), 2 ** 256)) / 2 for N in (1, 2 ** 40)))
weakest = lambda s: max(e for a, e in errors(s)[0])
print('shapes that are not built: name, shape, verifier calls, bits of the weakest round')
X = {'six': choose(11, 51, 1, 65 + 92 + 6 * 271, MAIN)}
X['approval-148'] = choose(13, 52, 0, 80 + 16 * 271, APPROVAL, 148)
X['wrap-148'] = choose(11, 50, 0, 1 + 64 + calls(X['approval-148']), WRAP, 148)
for n, s in X.items(): print(n, s, calls(s), '%.2f' % lg(weakest(s)))
print('approval and wrap, bits of the sum of round errors over 2^19 cells, at 128 and 148')
for a, w in ((S['approval'], S['wrap']), (X['approval-148'], X['wrap-148'])): print('%.1f' % lg(2 ** 19 * (weakest(a) + weakest(w))))
