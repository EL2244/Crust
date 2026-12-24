#!/usr/bin/env python3
"""The estimates of Sections I and J: the hop proof, the election, the ledger, restoring a wallet and young notes.

Sizes come from sizes.py, and times from hop_time.out and rate.out."""
import os
import re
import sys
from math import ceil, comb, log, log2

sys.dont_write_bytecode = True
from sizes import D, NAME, log_delta_A, short_table, six_sets

HERE = os.path.dirname(os.path.abspath(__file__))
EPOCH = 4096 * 75                  # seconds
YEAR = 365.25 * 86400
EPOCHS = YEAR / EPOCH              # per year
SPENDS = 100 * 2 * EPOCH           # per epoch, at 100 transactions per second with two inputs each
LIFE = 4 * 3600, 2.5 * YEAR        # a note's life is log-uniform between these
PIR_RATE, PIR_HINT = 10e9, 121e6   # SimplePIR: bytes per core-second, and the hint for 1 GB, which grows as the square root
ADDITIONS = 7 * 8 * 6              # 32-bit additions in one compression of BLAKE3

times = {int(k): dict(zip(('hash', 'one', 'batch', 'mixer', 'products', 'other', 'lists'), map(float, v)))
         for k, *v in re.findall(r'kappa (\d+) ms: hash item (\S+), follow one (\S+), follow in a batch (\S+); mixer per entry (\S+) = '
                                 r'products (\S+) \+ other (\S+) \+ hash lists (\S+);', open(HERE + '/hop_time.out').read())}
rates = {int(n): float(ms) / int(n) / 1e3 for n, ms in re.findall(r' n (\d+) ok true prove mean (\d+)', open(HERE + '/rate.out').read())}
lengths = {int(n): int(b) for n, b in re.findall(r' n (\d+) ok true .* bytes (\d+)', open(HERE + '/rate.out').read())}


def plain(size):
    """Compressions of BLAKE3 on size bytes: one per block of 64, and one parent node per further chunk of 1,024."""
    return ceil(size / 64) + ceil(size / 1024) - 1


def bytes_for_trits(count, lam):
    """Bytes to read so that those below 243, five digits each, give count digits except with probability 2^-lam."""
    need = ceil(count / 5)
    short = lambda k: sum(comb(k, j) * 13 ** j * 243 ** (k - j) for j in range(k - need + 1, k + 1)) * 2 ** lam > 256 ** k
    k = need
    while short(k):
        k += 16
    return k


def calls(s):
    """Hash calls per entry in the relation of a hop, for the hashes as hop.c computes them."""
    name = NAME[s.lam]
    return {'both lists': 2 * (plain(32 + s.entry) + name / 64 * 17 / 16),
            'offsets': ceil((32 + name) / 64) - 1 + ceil(D * s.kappa / 512),
            'name and shift': ceil((32 + 2 * name + D / 8) / 64) - 1 + ceil((name + bytes_for_trits(s.m + s.l, s.lam)) / 64),
            'lookups': ceil((33 + name) / 64) * s.cap / s.M}


def products(s):
    """Terms modulo q in the matrix products of a hop (per entry), of an issue and of an opening."""
    nb = next(k for k in range(8, s.n + 1, 8) if log_delta_A(s.beta, s.gamma, s.kappa, s.n1, k) <= -256)
    return (s.n + s.l) * s.n1 + D * s.n, (s.n + s.l) * s.n1, (nb + s.l) * s.n1


def too_young(L, k, steps=100000):
    """The fraction of notes spent before the k-th hop after their issue, for hops every L epochs and a uniform time of issue."""
    lo, hi = LIFE
    below = lambda t: min(1, max(0, log(t / lo) / log(hi / lo)))
    return sum(below((k - 1 + (i + 0.5) / steps) * L * EPOCH) for i in range(steps)) / steps


def break_even(M, L, per_note):
    """Years until an archive of per_note bytes per note outweighs two lists and the trail, for a horizon of that length."""
    years = 100
    while True:
        E = ceil(years * EPOCHS / L)
        s = short_table(M, E)
        need = ceil((2 * M * s.entry + E * s.item) / (per_note * SPENDS * EPOCHS))
        if need <= years:
            return years
        years = need


if __name__ == '__main__':
    sets = [s for s in six_sets() if s.lam == 128]
    rate, length = rates[max(rates)], lengths[min(lengths)]
    print('Proving one hash call: ' + ', '.join('%.0f us in a proof of %d calls' % (1e6 * r, n) for n, r in sorted(rates.items())))
    for s in sets:
        c = calls(s)
        total = sum(c.values())
        print('Hop proof, M 2^%d, E %d: %s; %.0f calls per entry, %.3g core-hours = %.3g core-years; the mixer\'s other work %.3g core-hours'
              % (log2(s.M), s.E, ', '.join('%s %.0f' % x for x in c.items()), total, s.M * total * rate / 3600,
                 s.M * total * rate / YEAR, s.M * times[s.kappa]['mixer'] / 3.6e6))
        hop, issue, opening = products(s)
        print('  products: %.1f million terms per entry, %.0f times the additions in its hash calls; issue %.1f million, '
              'opening %.1f million; a proof of %d bytes is %.1f entries'
              % (hop / 1e6, hop / (ADDITIONS * total), issue / 1e6, opening / 1e6, length, length / s.entry))

    s = sets[0]
    t = times[s.kappa]
    print('Election, 2^20 parties, 2^14 hops: list %.1f GB, hashing both lists %.0f s, trail %.0f GB, following it %.0f s'
          % (s.M * s.entry / 1e9, s.M * t['lists'] / 1e3, s.E * s.item / 1e9, s.E * (t['hash'] + t['one']) / 1e3))
    print('  one ciphertext of 5.8 kB for each key: %.1f GB per hop' % (s.M * 5.8e3 / 1e9))

    mean = (LIFE[1] - LIFE[0]) / log(LIFE[1] / LIFE[0]) / EPOCH
    M = round(30 * SPENDS)
    print('Ledger: %.2e spends per epoch, %.1f epochs per year, mean life %.1f epochs, %.2e unspent notes, turned over %.1f times a year'
          % (SPENDS, EPOCHS, mean, M, EPOCHS / 30))
    print('  two epochs at 0.3 kB per transaction: %.0f GB' % (2 * SPENDS / 2 * 300 / 1e9))
    print('  one proof of %d bytes per transaction: %.2f PB per year' % (length, 100 * YEAR * length / 1e15))
    I, C, T = 10, 16, round(10 * EPOCHS)
    scan = 32 * M / PIR_RATE
    for L, near in (2, sets[2]), (30, sets[1]):
        E = ceil(50 * EPOCHS / L)
        s, wide = short_table(M, E), short_table(round((30 + L) * SPENDS), E)
        print('  a hop every %d epochs: E %d, kappa %d, n %d, n\' %d, entry %.1f kB, item %.1f MB' % (L, E, s.kappa, s.n, s.n1, s.entry / 1e3, s.item / 1e6))
        print('    two lists %.0f TB, one list at 10 Gbit/s %.1f hours, per year %.2f PB by hops and %.2f PB as new entries'
              % (2 * M * s.entry / 1e12, 8 * M * s.entry / 1e10 / 3600, EPOCHS / L * M * s.entry / 1e15, EPOCHS * SPENDS * s.entry / 1e15))
        total = sum(calls(s).values())
        print('    proving a hop: %.0f calls per entry, %.1f core-years; hashing both lists %.0f core-hours at the times for kappa %d'
              % (total, M * total * rate / YEAR, M * times[near.kappa]['lists'] / 3.6e6, near.kappa))
        print('    with room for %d more epochs: entry %.1f kB, two lists %.0f TB' % (L, wide.entry / 1e3, 2 * wide.M * wide.entry / 1e12))
        print('    two copies of an entry weigh as much as %.0f archived notes of 64 bytes; the archive is smaller for %d years, or %d at 32 bytes'
              % (2 * s.entry / 64, break_even(M, L, 64), break_even(M, L, 32)))
        print('    spent before the first hop %.0f%%, before the fourth %.0f%%' % (100 * too_young(L, 1), 100 * too_young(L, 4)))
        steps, t = I * C * T * T / (2 * L), times[near.kappa]
        print('    restoring after %d epochs: %.2e steps of Fol, %.0f minutes at the times for kappa %d; trail %.1f GB; fetching b as well as a name costs %.1f times as much'
              % (T, steps, (steps * t['batch'] + T / L * t['hash']) / 6e4, near.kappa, T / L * s.item / 1e9, (32 + s.l * s.kappa / 8) / 32))
    print('  names %.0f GB, one lookup %.1f core-seconds, hint %.2f GB; %d candidates, %.0f core-days'
          % (32 * M / 1e9, scan, PIR_HINT * (32 * M / 2 ** 30) ** 0.5 / 1e9, I * C * T, I * C * T * scan / 86400))
