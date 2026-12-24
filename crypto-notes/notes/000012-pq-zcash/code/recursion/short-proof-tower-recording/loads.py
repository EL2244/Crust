# Section 4: the loads that the short tower's bound charges, from the counts of
# ../graded-proof-towers-proofs/load_counts.py.
# A block at 100 payments a second has 7,500 payments (15,000 items): one seal of 8,192 slots, or one top of format 4
# over 16 batches.
# The load for each block is that of the smallest block we tabulate (75 payments). Calls are means, raised by 5/4. All
# values are log2, rounded up.
import os, sys
from math import ceil, floor, log2

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '../graded-proof-towers-proofs'), os.path.join(HERE, '../../shared/tower-ladder')]
import load_counts as C, levels as LV, tower_ladder as T
from gates import Prices, lg_up

P, ITEMS, M = Prices(), 15000, 5 / 4
up = lambda x: ceil(10 * log2(x) - 1e-9) / 10
down = lambda x: floor(10 * log2(x)) / 10
# the blocks of unopened columns, which a simulator does not call
unhashed = lambda L, first: L[0]['n'] * first - L[0]['t'] * first


def loads(graded):
    top = lambda g: C.top(P, g, graded)
    S, B, H, W = (
        {n: C.seal(P, n) for n in (128, 8192)},
        C.batch(P, graded),
        C.history(P, graded),
        [C.wallet(P, x, graded) for x in LV.WALLET[graded]],
    )
    three = lambda big, small, n=1: dict(
        c=(up(M * n * big['calls'] / ITEMS), up(M * small['calls'])),
        t1=(up(n * (big['gates'] + big['test']) / ITEMS), up(small['gates'] + small['test'])),
        t2=(up(n * big['decode'] / ITEMS), up(small['decode'])),
    )
    R = dict(
        seal=three(S[8192], S[128]),
        top=three(top(4), top(0)),
        batch=three(B, B, 16),
        leaf=dict(
            c=(up(M * max(x['calls'] for x in W)), None),
            t1=(up(max(x['gates'] + x['test'] for x in W)), None),
            t2=(up(max(x['decode'] for x in W)), None),
        ),
        # one history proof a payment
        history=dict(c=(up(M * H['calls'] / 2), None), t1=(up(H['gates'] / 2), None), t2=(up(H['decode'] / 2), None)),
    )

    # simulation: no mask calls and no blocks of unopened columns; the later levels in full; sampling the messages
    # charged as a second verification
    def sc(n):
        L = LV.seals()[n]
        return C.trees(L, 6) - unhashed(L, 6) + C.ground(L, 1015 * 2**5) + C.list_calls(n) + 2**11 + S[n]['test_calls']

    def st(g):
        L = LV.tops(graded)[g]
        return (
            top(g)['calls'] - unhashed(L, 7) + top(g)['test_calls'],
            64 * L[0]['k'] * P.F + C.levels_above(P, L) + 2 * top(g)['test'],
        )

    R['seal'].update(
        cs=(up(M * sc(8192) / ITEMS), up(M * sc(128))),
        ts=(up((S[8192]['simulate'] + 2 * S[8192]['test']) / ITEMS), up(S[128]['simulate'] + 2 * S[128]['test'])),
    )
    if not graded:
        R['top'].update(cs=(up(M * st(4)[0] / ITEMS), up(M * st(0)[0])), ts=(up(st(4)[1] / ITEMS), up(st(0)[1])))
        R['leaf'].update(
            cs=(up(M * max(x['calls'] - (s[2] - s[3]) * s[6] for x, s in zip(W, LV.WALLET[False]))), None),
            ts=(up(2 * max(x['test'] for x in W)), None),
        )
    return R


def sent(L, first):
    """Bits of the opened columns and of the digests on their paths, below the depth at which paths meet."""
    return sum(
        x['t'] * (8 * (first if i == 0 else 16 * 2 ** x['R']) + 256 * (lg_up(x['n']) - lg_up(x['t']) - 1))
        for i, x in enumerate(L)
    )


def checks():
    tops, seals, B, W = (
        [C.top(P, g, False) for g in range(7)],
        {n: C.seal(P, n) for n in LV.seals()},
        C.batch(P, False),
        [C.wallet(P, x, False) for x in LV.WALLET[False]],
    )
    lists, digest = C.list_calls(C.PAYMENTS), 2**21 / 64 * C.G0['B']
    leaf = min(
        t * (128 * words + 3 * 256 * ((lg_up(n) - lg_up(t)) // 2 - 1))
        for _, _, n, t, _, _, _, words, _, _ in LV.WALLET[False]
    )
    R = dict(
        seal=(
            down(min(sent(L, 512) for L in LV.seals().values())),
            up(max(x['test_calls'] for x in seals.values()) + lists),
            up(max(x['test'] for x in seals.values()) + digest),
        ),
        top=(
            down(min(sent(L, 512) for L in LV.tops(False))),
            up(max(x['test_calls'] for x in tops) + lists),
            up(max(x['test'] for x in tops) + digest),
        ),
        batch=(down(sent(LV.batch(False), 512)), up(B['test_calls']), up(B['test'])),
        leaf=(down(leaf), up(max(x['test_calls'] for x in W)), up(max(x['test'] for x in W))),
    )
    return R, dict(batch=up(B['test'] / B['test_calls']), leaf=up(max(x['test'] / x['test_calls'] for x in W)))


for name, graded, charged in (('short tower', False, T.LOAD), ('graded errors', True, T.GRADED)):
    R = loads(graded)
    print(name + ': for each item (for each block)')
    for level, row in R.items():
        print(
            '  %-8s' % level,
            '  '.join('%s %s' % (k, '%.1f (%.1f)' % v if v[1] else '%.1f' % v[0]) for k, v in row.items()),
        )
    print('  the ladder charges these values:', R == charged)
R, per = checks()
print('one check: bits sent, calls, gates', R)
print('gates for each call', per)
print('  the ladder charges these values:', (R, per) == (T.CHECK, T.PER_CALL))
S = C.seal(P, 8192)
print(
    'a seal of 8,192 slots, Keccak calls of arithmetic a slot: proving 2^%.1f, simulating 2^%.1f'
    % (log2(S['gates'] / 8192) - 17.22, log2((S['simulate'] + 2 * S['test']) / 8192) - 17.22)
)
g = 2**17.65 / 4
r = [C.top(P, j, False)['decode'] / (L[0]['A'] * 7 * g) for j, L in enumerate(LV.tops(False))] + [
    C.seal(P, n)['decode'] / (L[0]['A'] * 6 * g) for n, L in LV.seals().items()
]
print(
    'decoding under G over the price, at g0/4, of the fewest columns that can be decoded: at most 2^%.1f' % up(max(r))
)
print(
    'checks of wallet proofs a second under a cap of 2^50 calls in 50 years: %.0f'
    % (2**50 / max(x[-1] for x in LV.WALLET[False]) / (50 * 365.25 * 86400))
)
print(
    'calls if 2^65 textbook Keccak-f circuits are spent on checks of wallet proofs: 2^%.1f'
    % (65 + 17.22 - T.CHECK['leaf'][0] + T.CHECK['leaf'][1])
)
