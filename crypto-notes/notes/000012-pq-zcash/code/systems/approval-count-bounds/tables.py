# tables.py: the two tables of the page's classical section and the figures around them, for ideal oracles and
# collisions at 2^240.
# An entry is bits at 1/2, bits at 2^-20 in parentheses, and the log2 of the floor. A dash means that the floor is above
# that probability.
import classical
from classical import C, err, lg, mf, mp, os
from honest_work import WORK as W

U, p0 = 2.0**30, 2.0**-256
# SEALS: block provers' share of Q', times their error
CHAIN, QUERIES, SEALS = 2.0 ** W['chain'], 2.0 ** W['queries'], 2.0**-133 * 2.0 ** W['chain']


def setting(stage, theft=True):
    k = dict(C[240], ct=1, nonode=stage == 1, **({} if theft else {'ap': 0}))
    mf.W = mf.wf(k.pop('Wb'))
    P = mf.mk(**k)
    P['lo'], P['sg'] = 1, 60
    return P, [
        mf.prep(P, a, io)
        for io in (3, 4, 5)
        for a in ([8.0] if stage == 1 else [2.0 ** (-i / 4) for i in range(-4, 30)])
    ]


def entry(f, free):
    floor = min(f(1.0, x) for x in free)
    bits = [
        '%.2f' % (int(100 * b) / 100) if floor < g else '-'
        for b, g in zip(classical.cells(f, free, 22, 0.0005), (0.5, 2.0**-20))
    ]
    return '%s (%s) %.1f' % (*bits, lg(floor))


def bound(P, guess=1, keys=U, theft=1):
    """The bound at own work A, honest work H, honest sampled queries Q (None: all work counts), and real honest work."""

    def f(A, x, H, Q=None, real=0):
        e = err(A, H, Q or 0, P, x, guess, keys(A + H) if callable(keys) else keys, theft, Q is not None)
        # Lemma 1 pays the block proofs apart. Lemma 2 has eight PRF terms, which keep the real time.
        return e + guess * (SEALS * (Q is not None) + 8 * (A + real) ** 2 * p0 * (real > 0))

    return f


def supply_first(A, H):  # Lemma S9.2, with the round errors and grinding bits of S10
    T, e, b = A + H, (119.5, 125, 119.7, 120.7, 115.6, 116, 111.5), (18,) * 6 + (20,)
    c = [
        2.0**-y * ((8 if i < 6 else 1) * 2**-x + (1 + (i == 0) * 65537) * T / mf.wf(60))
        for i, (x, y) in enumerate(zip(e, b))
    ]
    return T * max(c + [2.0**-133]) + 4.25 * T * T * p0 + T / 2.0**127 + 23 * T / mf.wf(60)


N = 2.0**64
LOADS = [
    ('a full chain', CHAIN, None),
    ('2^64 approvals', CHAIN + N * 2.0 ** W['approval'], None),
    ('by Lemma 1', CHAIN + N * 2.0 ** W['approval'], QUERIES + 3 * N),
    ('2^64 whole payments, by Lemma 1', CHAIN + N * 2.0 ** W['payment'], QUERIES + N * 2.0 ** W['payment_queries']),
    ('2^64 approvals in calls', CHAIN + N * 2.0 ** W['approval_calls'], None),
    ('by Lemma 1, with scans', CHAIN + N * 2.0 ** W['approval'] + 2.0 ** W['scan_high'], QUERIES + 3 * N),
    ('a full chain with low scans', CHAIN + 2.0 ** W['scan_low'], None),
    ('with high scans', CHAIN + 2.0 ** W['scan_high'], None),
    ('2^64 longest requests', CHAIN + N * 2.0**24, None),
    ('these by Lemma 1', CHAIN + N * 2.0**24, QUERIES + 3 * N),
]
ROWS = [
    ('theft, fixed victims', 1, U),
    ('theft, any of 2^30 solo accounts', U, 1),
    ('theft, any of 2^26 9-of-16 accounts', 12870 * 2.0**26, 8),
    ('theft, any of 2^30 9-of-16 accounts', 12870 * U, 8),
]


def first_table(job):
    stage, (name, guess, keys) = job
    P, free = setting(stage)
    f = bound(P, guess, keys)
    return '%s, stage %d: ' % (name, stage) + ' | '.join(
        '%s %s' % (l, entry(lambda A, x: f(A, x, H, Q), free)) for l, H, Q in LOADS
    )


def second_table(stage):
    P, free = setting(stage)
    f, out = bound(P), []
    for unit, cheap, full in (('calls', W['reply_calls'], W['approval_calls']), ('timed', W['reply'], W['approval'])):
        out.append(
            '2^94 approvals, %s %s'
            % (unit, entry(lambda A, x: f(A, x, CHAIN + 2.0 ** (94 + cheap), QUERIES, 2.0 ** (94 + full)), free))
        )
        out.append(
            'one a unit, %s %s'
            % (unit, entry(lambda A, x: f(A, x, CHAIN + A * 2.0**cheap, QUERIES, A * 2.0**full), free))
        )
        out.append('Lemma 1 alone %s' % entry(lambda A, x: f(A, x, CHAIN + A * 2.0**full, QUERIES + 3 * A), free))
        out.append('no lemma %s' % entry(lambda A, x: f(A, x, CHAIN + A * 2.0**full), free))
    g = bound(P, U, 1)
    out.append(
        'any solo victim, 2^94 approvals, calls, Lemma 1 %s'
        % entry(lambda A, x: g(A, x, 2.0 ** (94 + W['approval_calls']), 3 * 2.0**94), free)
    )
    g = bound(P, keys=lambda T: T)
    out.append('no limit on keys %s' % entry(lambda A, x: g(A, x, CHAIN), free))
    # the number of approvals at which the floor for a late solo victim passes 2^-20
    g = bound(P, U, 1)
    for unit in ('approval', 'approval_calls'):
        n = next(
            n / 10
            for n in range(400, 900)
            if min(g(1.0, x, CHAIN + 2.0 ** (n / 10 + W[unit])) for x in free) > 2.0**-20
        )
        out.append('floor above 2^-20 from 2^%.1f approvals of 2^%g' % (n, W[unit]))
    return 'fixed victims, stage %d: ' % stage + ' | '.join(out)


if __name__ == '__main__':
    print(
        'supply, stage 1: '
        + ' | '.join('%s %s' % (l, entry(lambda A, x: supply_first(A, H), [0])) for l, H, Q in LOADS)
    )
    with mp.Pool(int(os.environ.get('JOBS', 1))) as pool:
        for line in pool.imap(first_table, [(s, r) for r in ROWS for s in (1, 2)]):
            print(line, flush=True)
        for line in pool.imap(second_table, (1, 2)):
            print(line, flush=True)
    print(
        'no limit on keys, its own terms alone: %.2f (%.2f)'
        % (-1 - lg(2.0**-119 + 2.0**-127), -20 - lg(2.0**-119 + 2.0**-127))
    )
    # failure rates of FIPS 203
    for name, rate in (('ML-KEM-512', 138.8), ('ML-KEM-768', 164.8), ('ML-KEM-1024', 174.8)):
        T = lg(LOADS[1][1])
        print(
            '%s: floors of the failure term, solo %.1f, shared %.1f (a full chain %.1f, longest requests %.1f); bits, shared %.1f'
            % (name, 33 + T - rate, 2 * T - rate, 2 * W['chain'] - rate, 2 * lg(LOADS[8][1]) - rate, (rate - 1) / 2)
        )
