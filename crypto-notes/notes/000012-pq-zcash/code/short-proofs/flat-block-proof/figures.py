#!/usr/bin/env python3
# The page's smaller figures: where the bytes go, bytes per payment on chain, and numbers of rounds.
import re
import rounds as C
from levels import shapes, bud
from list_groups import path

W = {r[2]: r for r in shapes() if r[:2] == (134, 72411) and r[3] == bud(r[2])}
front = lambda slots: 13021 + 485 * (C.cl(slots) - 4)
size = lambda slots: C.tower(134, W[slots][4], W[slots][5], None, 0)[0] + front(slots)
J = {}   # slots: bytes with the front, levels (l, grinding, m, t), at the longest coding time listed
for line in open('list_groups.out'):
    m = re.match(r'(\d+) [\d.]+ levels B (\d+) .* front ([\d.]+) KB (.*)', line)
    if m: J.setdefault(int(m[1]), (float(m[3]) * 1e3, eval(m[4])))

lv = J[912][1]
cols = sum(u * (256 if i else 512) + 32 * s for i, (n, _, _, t) in enumerate(lv) for s, u in [path(t, n)])
print('J, 912 slots: %d levels, %d columns, columns and paths %.1f of %.1f kB' % (len(lv), sum(x[3] for x in lv), cols / 1e3, J[912][0] / 1e3))
print('R, 912 slots: levels', *('%.1f' % (C.tower(134, W[912][4], W[912][5], None, 0, only=i)[0] / 1e3) for i in range(3)), 'kB, front %.1f kB' % (front(912) / 1e3))

OWN, MEMO = 673, 1168
def spread(f):   # blocks of 257 to 1,024 payments, equally often, each on the first entry that holds it
    L = [256, 384, 512, 640, 768, 912, 1024]
    return sum((b - a) * f(b) for a, b in zip(L, L[1:])) / sum(range(257, 1025))
mean = lambda e: int(re.search(r'^w, keyed.*entry %s: mean (\d+)' % e, open('../../shared/keccak-block-proof/means.out').read(), re.M)[1])
print('bytes per payment, J and R')
for name, j, r in (('910', J[912][0] / 910, size(912) / 910), ('257 to 1,024', spread(lambda n: J[n][0]), spread(size)),
                   ('75', J[80][0] / 75, size(80) / 75), ('910 in 1,024 slots, means of the prover', mean('w-1024') / 910, mean('R-72411-1024') / 910)):
    print('  %s: %.0f %.0f; saving with the memo %.1f%%' % (name, OWN + j, OWN + r, 100 * (j - r) / (OWN + MEMO + j)))

def rounds_R(S):   # samples, switch, folds, then merging, sums, hand-down and points; or zeta, gamma and points
    return sum(1 + (2 if i else 7) + C.cl(s[0]) + s[1] + 3 for i, s in enumerate(S))
rounds_J = lambda n: 1 + 7 + 3 * (n - 1) + (n - 1) + n   # switch, folds, a value at each later level, points
for slots, n in (1024, 5), (128, 4):   # the 3 + 12 closings of the front each lose two rounds
    print('rounds at %d slots: opening %d for R, %d for J; R less J, with the closings: %d' % (slots, rounds_R(W[slots][5]), rounds_J(n), rounds_R(W[slots][5]) - rounds_J(n) - 30))
