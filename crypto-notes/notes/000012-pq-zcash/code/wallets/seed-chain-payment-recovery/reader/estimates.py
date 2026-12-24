# Figures of the page that follow by formula from the traffic model and from saved runs (day.out, junk.out, opening.out, bench.out).
import os, re
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda name: open(os.path.join(HERE, name)).read()
UNITS = 144                # units of 8 blocks in a day
ACCOUNTS, CHANNELS = 8, 30


def groups(rate):
    """Thin and fat groups in a unit: 1.05 groups a payment, and a fifth of payments are fat."""
    return 600 * rate * 0.85, 600 * rate * 0.2


def gamma(count):
    return int(log2(count))


def day(ledger, rate, text):
    """One run of day.py: the daily total in MB, the bytes of a batch of four slots on each table, and the body bytes of a bundle."""
    run = re.search(r'ledger %d rate %.1f .*?DAY MB.*?\n' % (ledger, rate), text, re.S).group()
    down, up = re.search(r"sync links.*?down (\{.*?\}) up (\{.*?\})", run, re.S).groups()
    blocks = dict(zip('AF', map(int, re.findall(r'want (\d+)', run))))
    batch = {t: eval(down)[t] + eval(up)[t] - 8192 - blocks[t] for t in 'AF'}   # less what a batch reads once
    return float(re.search(r'= ([\d.]+)', run.splitlines()[-1]).group(1)), batch, float(re.search(r'a bundle (\d+)', run).group(1))


thin, fat = groups(10)
bits_n, bits_d, bits_o = gamma(thin) + 18, gamma(fat) + 12, gamma(thin + fat) + 11
rice = lambda count: 40 - log2(count) + 1.5   # bits of a Rice-coded 40-bit key among this many
sorted_key = lambda count: sum(share * rice(share * count) for share in (0.95 / 1.05, 0.1 / 1.05))   # bundles of one and two groups are sorted apart
print('at ten payments a second')
print('  bits of a thin excerpt: %.0f for the payee, %d for o' % (sorted_key(thin) + bits_n - 16, bits_o))
fat_bits = sorted_key(fat) + 24 + 24 + bits_d
print('  bits of a fat excerpt: %.0f, or %.0f without o' % (fat_bits + bits_o, fat_bits))
chance = dict(n=thin * CHANNELS / 2**bits_n, d=fat * ACCOUNTS / 2**bits_d, o=(thin + fat) * ACCOUNTS / 2**bits_o)
print('  chance passes a day:', ', '.join('%s %.2f' % (k, UNITS * v) for k, v in chance.items()), '; sum %.2f' % (UNITS * sum(chance.values())))
unfolding = float(re.search(r'^10 .*?([\d.]+) MB a unit', read('opening.out'), re.M).group(1))
print('  unfoldings, MB a day: %.0f' % (UNITS * unfolding))

ends = 4096 * 75 * 10 * 1.05 * 4 / 24         # an epoch tree has one value for each action, and a row end for each 24
print('  row ends in an epoch tree: %.0f; log2 of a chance step for 16 and 128 values: %.1f, %.1f' % (ends, *(log2(k * ends / 2**40) for k in (16, 128))))

print('a million wallets, four syncs a day')
print('  wallets on one cursor: %.0f' % (1e6 / (UNITS / 4)))
print('  wallets left after 1, 2, 3 syncs known to the minute:', ', '.join('%.1f' % (1e6 / 360**k) for k in (1, 2, 3)))

total, batch, body = day(1, 10, read('day.out'))
bodies = 864000 * body
print('2^21 bytes of bodies a block fill at %.1f payments a second, of %.0f bytes each' % (2**21 / body / 75, body))
print('junk at ten payments a second')
print('  kB for a thin row (one slot) %.0f, for a fat row (two slots) %.0f' % (batch['A'] / 4e3, batch['F'] / 2e3))
print('  fees a day that force a download of bundles, at 1 and 5 slots a fee: %.0f, %.0f' % (bodies / 80000, bodies / 80000 / 5))
print('  that download, GB a day: %.1f' % (bodies / 1e9))
junk = [int(n) / 25 for n in re.findall(r'rate 10.0 units 24 junk \d+\ncuts (\d+)', read('junk.out'))]   # 25 units are built
more = [24 * UNITS * (n - thin - fat) / 1e6 for n in junk]
print('  W = A_r adds 24 bytes to each long excerpt, MB a day: %.0f to %.0f' % (min(more), max(more)))
trial = [float(x) for x in re.findall(r'(?:lanes|scalar): n ([\d.]+)', read('bench.out'))[:2]]
print('  500 channels a block for a day: %d keys, %.1f million fees paid to the victim' % (500 * 1152, 500 * 1152 * 4 / 1e6))
print('  core-hours a day of trials after that, at %.1f and %.1f ns: %.1f, %.1f' % (*trial, *(500 * 1152 * thin * UNITS * t / 3.6e12 for t in trial)))

print('options, MB a day at 10 / 30 / 100 payments a second')
runs = [(r, day(l, r, read('day.out'))[0]) for l, r in ((1, 10), (1, 30), (2, 100))]
print('  as run:', ' / '.join('%.1f' % t for _, t in runs))
print('  beta = 64, five more bytes an excerpt:', ' / '.join('%.1f' % (t + 5 * UNITS * sum(groups(r)) / 1e6) for r, t in runs))
print('  lists of fat excerpts alone, without o, at 10: %.1f' % (fat_bits / 8 * fat * UNITS / 1e6))

print('where the privacy bound reaches 1')
print('  payers of one address:', next(k for k in range(2, 33) if k * (k - 1) / 2 / 32 >= 1))
print('  groups of one account and date: %.0f' % (2**25)**0.5)
