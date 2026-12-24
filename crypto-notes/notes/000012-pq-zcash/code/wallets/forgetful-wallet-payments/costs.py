# The cost figures of the two-action wallet, on the model in shared/wallet-reads.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/wallet-reads'))
from wallets import *
from math import exp, lgamma, log

RATES = (1, 10, 30, 100, 1000)
row = lambda name, f, d=1: print('%-44s' % name + ''.join('%10.*f' % (d, f(r)) for r in RATES))
first = lambda f: next(r for r in range(1, 400) if f(r) > 30) - 1
row('payments per second', lambda r: r, 0)
print('MB per day')
row('scan, 2,272 bytes a payment', lambda r: MB(scan(r, 2272)), 0)
row('two-action, lightly padded', lambda r: MB(two_action(r)))
for p in ('headers', 'openings', 'steps', 'pointers', 'lookups', 'bundles', 'receipts', 'trees', 'locks'):
    row('  ' + p, lambda r: MB(two_action(r), p))
row(
    '  bits of the two lists a payment',
    lambda r: 8e6 * (MB(two_action(r), 'openings') + MB(two_action(r), 'steps')) / r / 86400,
)
row('  padded pointer reads a session', lambda r: two_action(r) and two_action.lists['ko'] + two_action.lists['ks'], 0)
row('with a sync and a session for sending', lambda r: MB(two_action(r, sy=4, send=True)))
row('  and mints, 2% of traffic', lambda r: MB(two_action(r, sy=4, send=True, mints=0.02)))
row('  mints alone', lambda r: MB(two_action(r, mints=0.02), 'mints'))
row('junk STEPs double the actions', lambda r: MB(two_action(r, junk=4.2)))
row('365 channels', lambda r: MB(two_action(r, K=365)))
row('without STEP', lambda r: MB(two_action(r, step=False)))
for lay in ('filter', 'index', 'tables'):
    row('baseline, ' + lay, lambda r: MB(baseline(r, lay)))
for lay in ('filter', 'index', 'tables'):
    row('baseline with sending, ' + lay, lambda r: MB(baseline(r, lay, send=True)))
row('baseline index, MB for each more channel', lambda r: (MB(baseline(r, c=130)) - MB(baseline(r))) / 100, 2)
print('GB per restored year')
row('two-action', lambda r: YEAR * cost(two_action(r, year=True))[0] / 1e9)
row('without STEP', lambda r: YEAR * cost(two_action(r, step=False, year=True))[0] / 1e9)
print('server')
row(
    'TB: two open epochs and 13 trees',
    lambda r: (two_action(r) and two_action.ledger.memory(13) + 2 * two_action.ptr.memory()) / 1e12,
    2,
)
row('seconds a day for a wallet, among 64', lambda r: total(two_action(r))[1])
print(
    '30 MB lasts up to',
    first(lambda r: MB(two_action(r))),
    'payments per second; with sending and mints',
    first(lambda r: MB(two_action(r, sy=4, send=True, mints=0.02))),
    '; a scan %.2f' % ((30e6 - DAY * HEADER) / 2272 / 86400),
)
c = next(c for c in range(30, 999) if MB(baseline(100, c=c)) > MB(two_action(100, K=c)))
print(
    'at 100 per second the tag index reads more from',
    c,
    'channels, where the tag filter reads %.0f MB' % MB(baseline(100, 'filter', c)),
)
print(
    'bytes: later',
    body(4, 64),
    'baseline',
    body(3, 64),
    '; change apart',
    body(5, 64),
    body(4, 64),
    '; opening',
    body(5, 1792),
    '; payments per second in 2 MiB blocks %.0f' % (2**21 / 75 / (0.8 * body(4, 64) + 0.2 * body(5, 1792))),
)
units = lambda n, memo: max(-(-n // 4), -(-body(n, memo) // 3800))  # groups, or bytes in steps of 3,800
print(
    'payments per second under the relay rules, 500 units a block: %.1f'
    % (500 / BLOCK / (0.8 * units(4, 64) + 0.2 * units(5, 1792)))
)
for q in (24, 30):  # some r of 27 bits is drawn more than 32 times among 2^q requests
    m = 2.0 ** (q - 27)
    print('2^%d requests: 2^%.0f' % (q, 27 + log2(sum(exp(-m + k * log(m) - lgamma(k + 1)) for k in range(33, 200)))))
print('lists, trials and tables')
lists_of = lambda r, **k: two_action(r, **k) and two_action.lists
row('check bits kept, a sync', lambda r: lists_of(r)['check'], 0)
row('check bits kept, a sync of four a day', lambda r: lists_of(r, sy=4)['check'], 0)
row('check bits kept, a restore', lambda r: lists_of(r, year=True)['check'], 0)
row('trials that pass in a session', lambda r: 128 * lists_of(r)['no'] / 2 ** two_action.lists['check'], 0)
trials = lambda r: 128 * 0.2 * r * 86400
row('millions of label trials a day', lambda r: trials(r) / 1e6, 0)
row('billions a restored year', lambda r: 365.25 * trials(r) / 1e9)
row('  seconds a day at 6.6 ns', lambda r: trials(r) * 6.6e-9, 2)
row('  minutes a restored year', lambda r: 365.25 * trials(r) * 6.6e-9 / 60)


def kept(r, notes):  # tables that a restore reads, for every epoch of a year
    two_action(r, year=True)
    L = two_action.ledger
    t = [L.index, L.bundles, L.cts, L.tree, two_action.ptr] + [L.notes] * notes
    return YEAR * sum(x.memory() for x in t) / 1e12


row('TB of tables a year of chain', lambda r: kept(r, 0))
row('  with the note tree', lambda r: kept(r, 1))
notes = lambda r: two_action(r) and two_action.ledger.notes
row('kB for one more path, open epoch', lambda r: notes(r).request(0.5) / 1e3)
row('  closed epoch, with its offer', lambda r: cost([(notes(r), 1, 1, 1)])[0] / 1e3)
print('hypotheses of B.4, in bits')
eras, fp, delta, T = 256, 160, -174.8, 64
N = log2(eras) + 32
print('%d eras: %.2f years, 2^%d addresses' % (eras, eras * 4 * EPOCH * BLOCK / 86400 / 365.25, N))
print('second preimage of a fingerprint: classical %d, quantum %d' % (fp - N, (fp - N) / 2))
print('collision of fingerprints: classical %d, quantum %.1f' % (fp / 2, fp / 3))
print('decapsulation error at T = 2^%d: classical 2^%.1f, quantum 2^%.1f' % (T, N + T + delta, N + 2 * T + delta))
print('highest slot: at most', 7 * 2 * EPOCH, 'in', 2 * EPOCH, 'blocks')
