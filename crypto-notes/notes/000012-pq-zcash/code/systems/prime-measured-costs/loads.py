#!/usr/bin/env python3
"""Times and loads that follow from measured ones, at ten payments a second."""
import os
import re
from math import exp
from statistics import median

HERE = os.path.dirname(os.path.abspath(__file__))


def read(name):
    return open(os.path.join(HERE, name)).read()


NATIVE, *PROVER = map(read, ('native/times.out', 'rows/times.out', 'rows/times-no-gfni.out'))


def tree(name):
    """Seconds for later epochs and for the first, and GiB."""
    first, later, memory = re.search(name + r'.*first epoch (\S+) s, later epochs (\S+) s, peak (\S+)', NATIVE).groups()
    return (float(later), float(first)), (float(memory),) * 2


def validator(part):
    return (median(map(float, re.findall(part + r' (\S+) s', NATIVE))),) * 2


def number(pattern, text):
    return float(re.search(pattern, text).group(1))


def times_of(line, unit=1):
    return tuple(unit * number(line, t) for t in PROVER)


# Inputs, in seconds on one core, as (low, high).
# From native/times.out.
TREE, TREE_MEMORY = tree('prime tree, streamed, .* 0 top')
TREE_GROUND = tree('prime tree, streamed, .* 20 top')[0]   # all words share 20 leading bits
TREE_PLAIN = tree('prime tree, plain')[0]                  # a comparison sort and single hash calls
RECURSIVE_TREE = tree('recursive tree, streamed, .* 0 top')[0]
RECURSIVE_TREE_PLAIN = tree('recursive tree, plain')[0]
VALIDATOR = validator('together')                          # bodies, names, window and anchors of an epoch
VALIDATOR_TREE = validator('; tree')
# From rows/times.out and rows/times-no-gfni.out: with GFNI, and without.
VERIFY = times_of(r'check wrap, .* median (\S+) ms', 1e-3)              # a block proof
VERIFY_UPLOAD = times_of(r'check r, .* median (\S+) ms', 1e-3)          # a released proof
RELEASE_ANY = times_of(r'step r: median (\S+) s')                       # a release
THREE_MONTHS = times_of(r'ages 2, 26 \(2 in, 2 out\).*: (\S+) s, .* s after')  # notes aged 2 and 26 epochs, two steps
TEN_YEARS = times_of(r'cold note, .*: (\S+) s')                         # syncing one note, 11 steps
PAY_ONE = times_of(r'one note, pay inside .*: (\S+) s')                 # one step
PAY_TWO = times_of(r'cold: pay \+ release: .*: (\S+) s')                # two steps
MERGE = times_of(r'910 payments.*: (\S+) s')                            # to a block proof, 38 steps
# From ../recursive-design/figures.out: the device, with fast flash and with slow.
SIGN = tuple(map(float, re.search(r'Device: (\S+) s, or (\S+) s', read('../recursive-design/figures.out')).groups()))
# One ML-KEM-1024 ciphertext under eight keys, from ../../delivery/trial-decapsulation/timing.out.
TRIALS = read('../../delivery/trial-decapsulation/timing.out')
TRIAL = 1e-6 * number(r'8 keys +(\S+)', TRIALS)                         # one re-encryption
KEY_BY_KEY = (1e-6 * min(map(float, re.findall(r'\n8 keys, +with precomputed keys +(\S+)', TRIALS))),
              1e-6 * number(r'plain reader of \S+ +(\S+)', TRIALS))     # the fastest vector code; the plain reader
# MB a day to find payments, from ../../wallets/prime-wallets/costs.out.
READS = read('../../wallets/prime-wallets/costs.out').split('Reads')[1]
SCAN, BURST_LEAK, COUNTER = (number(k + r' +\S+ +(\S+)', READS) for k in ('scan, ML-KEM-1024', 'burst-leak', 'counter'))
# The most words in a block of 2 MB, from ../prime-design-rules/bytes.out.
FULL = int(number(r'with (\d+) tachygrams', read('../prime-design-rules/bytes.out')))

BLOCKS, PER_BLOCK, BLOCK_TIME = 4096, 750, 75
PAYMENTS = BLOCKS * PER_BLOCK
RATE = PER_BLOCK // BLOCK_TIME
DAY = 86400 * RATE                # payments a day
YEAR, DECADE = 103, 1027          # epochs
PER_STAMP = 8191 // 9
WALLETS = 10**6


def show(what, pair, digits=0, unit=''):
    low, high = ('{:,.{}f}'.format(x, digits) for x in pair)
    print('  %s: %s %s' % (what, low if low == high else low + '-' + high, unit))


def times(k, pair):
    return tuple(k * x for x in pair)


def plus(*pairs):
    return tuple(map(sum, zip(*pairs)))


def proofs_per_block(cap):
    """Blocks come at random times, so their payments are exponential with mean PER_BLOCK."""
    return 1 / (1 - exp(-cap / PER_BLOCK))


def history(epochs, seconds):
    """The first epoch also pays for fresh memory."""
    total = seconds[1] + (epochs - 1) * seconds[0]
    return total, total


print('Old notes')
show('paying from notes aged 2 and 26 epochs', plus(history(26, TREE), THREE_MONTHS), 0, 's')
show('a year of history, read', times(YEAR * PAYMENTS * 9 * 32e-9, (1, 1)), 0, 'GB')
for name, t in (('', TREE), (', ground words', TREE_GROUND), (', plain code', TREE_PLAIN),
                   (', recursive design', RECURSIVE_TREE),
                   (', recursive design, plain code', RECURSIVE_TREE_PLAIN)):
    print('  trees%s: 26 epochs %.0f s, a year %.1f minutes, ten years %.0f minutes or %.2f hours'
          % (name, history(26, t)[0], history(YEAR, t)[0] / 60,
             history(DECADE, t)[0] / 60, history(DECADE, t)[0] / 3600))
show('a path of depth 25, with its leaf and two anchors', (32 * (25 + 4),) * 2, 0, 'bytes')
show('memory for a tree of full blocks, %d words each' % FULL, times(FULL / (9 * PER_BLOCK), TREE_MEMORY), 1, 'GiB')
show('the words of such an epoch, read', times(FULL * BLOCKS * 32e-9, (1, 1)), 1, 'GB')
show('proving one ten-year-old note, 12 steps', plus(TEN_YEARS, PAY_ONE), 0, 's')
show('proving two ten-year-old notes, 24 steps', plus(times(2, TEN_YEARS), PAY_TWO), 0, 's')
show('approval until ready', plus(SIGN, RELEASE_ANY), 1, 's')

print('An epoch of %d s' % (BLOCKS * BLOCK_TIME))
stamps = BLOCKS * proofs_per_block(PER_STAMP)
show('stamps', (stamps, stamps))
show('verifying them', times(stamps, VERIFY), 0, 'core-seconds')
show('validating blocks', plus(times(stamps, VERIFY), VALIDATOR, VALIDATOR_TREE), 0, 'core-seconds')
show('verifying every upload', times(PAYMENTS, VERIFY_UPLOAD), 0, 'core-seconds')
show('verifying 910 uploads', times(PER_STAMP, VERIFY_UPLOAD), 0, 's')
merge = times(PAYMENTS / PER_STAMP, plus(MERGE, times(PER_STAMP, VERIFY_UPLOAD)))
show('merging every payment, inputs verified', merge, 0, 'core-seconds')
show('the same', times(1 / 3600, merge), 0, 'core-hours')
show('the same, spread over the epoch', times(1 / (BLOCKS * BLOCK_TIME), merge), 2, 'cores')

print('Finding payments')
four, six = DAY * 9 * 32e-6, DAY * 13 * 32e-6
show('evidence for spending, four and six actions', (four, six), 0, 'MB a day')
show('a scan against a lookup', (SCAN / BURST_LEAK, SCAN / COUNTER), 0, 'times')
show('the same, if the lookup wallet reads the evidence', (SCAN / (BURST_LEAK + six), SCAN / (COUNTER + four)), 0, 'times')
show('scanning one account', (DAY * TRIAL, DAY * TRIAL), 0, 'core-seconds a day')
show('a million wallets, one re-encryption', (RATE * WALLETS * TRIAL,) * 2, 0, 'cores')
show('a million wallets, key by key', times(RATE * WALLETS, KEY_BY_KEY), 0, 'cores')
show('the same with one key each', times(RATE * WALLETS / 8, KEY_BY_KEY), 0, 'cores')
