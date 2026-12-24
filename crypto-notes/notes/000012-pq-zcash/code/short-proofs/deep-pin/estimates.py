# The page's estimates that follow from sizes.out: savings, crossovers, wraps and the cost of the verifier in a circuit.
import ast, os, sys
from math import ceil, log2

here = os.path.dirname(os.path.abspath(__file__))
other = os.path.join(here, '../ligero-polynomial-challenges')
os.chdir(other)
sys.path[:0] = [other, '../../shared/polynomial-test']
import estimates as E
from cost_model import nodes

os.chdir(here)
S = {}
for l in open('sizes.out'):
    m, B, lam, p = l.split(' ', 3)
    p = ast.literal_eval(p)
    S[m, int(B), int(lam), p['w']] = p
for l in open('folding_baseline.out'):
    w = l.split(' ', 4)
    if w[0].isdigit():
        E.F.setdefault(tuple(map(int, w[:3])), (int(w[3]), None))
print('saving over the polynomial test (this grid where sized, else its own page), and over its block-fold variant')
for (m, B, lam, nu), p in sorted(S.items()):
    if m == 'dp':
        t = S.get(('rt', B, lam, nu)) or E.S.get((B, lam, nu))
        f = S.get(('rf', B, lam, nu))
        print(
            B,
            lam,
            nu,
            p['tot'],
            t['tot'],
            '%.1f%%' % (100 - 100 * p['tot'] / t['tot']),
            '%.1f%%' % (100 - 100 * p['tot'] / f['tot']) if f else 'unsized',
            'challenge bits per W: first %.2f all %.2f'
            % (
                (p['r'] + 1) * p['t'] * p['L'] / 2**nu,
                ((p['r'] + 1) * p['t'] + p['eta'] * (p['t'] + p['D2'] * p['k2'])) * p['L'] / 2**nu,
            ),
        )
E.wraps(lambda B, lam: {nu: p['tot'] for (m, b, l, nu), p in S.items() if (m, b, l) == ('dp', B, lam)}, E.fold, 'pin')
p = S['dp', 32, 128, 20]
L, t, r, q, k, D = [p[x] for x in ('L', 't', 'r', 'q', 'k', 'D')]
n1 = D * p['k2']
W = 2**20
print(
    'fold: symbols sent',
    2 * p['k1'] - 1 - D + D * (p['k2'] - 1),
    'without it',
    k - D,
    'estimate %.0f' % (2 * (2 * D * k) ** 0.5 - 2 * D - 1),
)
ch = ceil(((r + 1) * t + 2 * (t + n1)) * L / 256)
pw = ceil((2 * t + 2 * (t + n1)) * L / 256)
col = q * ceil((r * L + 72) / 512) + nodes(p['h'], q) + q - 1
R = 20 + 3 + 6
msg = lambda bits: max(2, 2 ** ceil(log2(bits / (r * L)))) * (ceil((r * L + 72) / 512) + 1) - 1
tr = msg(t * L) + (R - 5) * msg(1) + msg((2 * p['k1'] - 1) * L) + msg(n1 * L) + msg(2 * (k - 1) * L) + R * 2
print(
    'nu 20 verifier calls: challenges',
    ch,
    '(powers: %d)' % pw,
    'columns and paths %d' % col,
    'messages and rounds',
    tr,
    'gates per W %.0f' % ((ch + col + tr) * 10416 / W),
)
print(
    'powers: gates per W of r products in K0 %.0f' % (r * E.kara(t * L) / W),
    '| column products',
    q * r * (t + n1),
    'gates per W %.0f' % (q * r * (t + n1) * (2 * L - 1) / W),
    '| index %d' % (2 * D * L - 1),
)
p = S['dp', 32, 128, 25]
n = 2 ** p['h']
bf = n * p['r'] * (ceil(log2(p['k'])) / 2 + 1)
m = p['t'] + p['D2'] * p['k2']
print(
    'nu 25: compressions %.3g butterflies %.3g'
    % (n * (ceil((p['r'] * p['L'] + 72) / 512) + 1) + 2 ** p['gq'] + 25 * 2 ** p['galg'], bf),
    'pin products as share of budget %.3f' % (p['r'] * p['k'] * m / 32 / 2**32),
    'verifier column products %.3g' % (p['q'] * 2 * (p['t'] ** 2 + p['r'] * m)),
)
print('extractor: log2 of eta r n m + eta r (a + m)^3')
for (mode, B, lam, nu), p in sorted(S.items()):
    if mode == 'dp':
        m = p['t'] + p['D2'] * p['k2']
        print(B, lam, nu, '%.1f' % log2(p['eta'] * p['r'] * (2 ** p['h'] * m + (p['a'] + m) ** 3)))
