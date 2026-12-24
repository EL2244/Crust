# Values of the terms in H3 (Section 4), Lemma 6 and Theorem 5 (Section 5), and the limits by groups and trial times of Section 6. All computed.
from math import ceil, log2

from model import body

DELTA = -174.8  # log2 of ML-KEM-1024's mean failure rate, as FIPS 203 estimates it
WORST = -169  # log2 of the heuristic rate at the worst message
PROVED = -95  # log2 of the bound on that rate that is proved from Module-LWE
Q = 64  # log2 of the number of queries
BLOCK, SPACING, SHARE, KEYS = 2**21, 75, 0.2, 4097  # bytes, seconds, share of long payments, keys tried on an entry
NS = {'BLAKE3': 6.61, 'AES, fastest': 1.15, 'AES, slowest': 2.40}  # nanoseconds a trial, from trial_kernel.out

print('H3 (exponents of 2)')
print('  classical, Q^2 delta: %.1f at Q = 2^64, reaches 1 at %.1f' % (2 * Q + DELTA, -DELTA / 2))
print('  quantum, 12 Q^2 sqrt(delta): reaches 1 at %.1f' % ((-DELTA / 2 - log2(12)) / 2))

paid = log2(33 * 10 * 365 * 86400)
b = paid + log2(SHARE)
z = log2(2**paid + 2**b)
print('ten years at 33 payments per second (exponents of 2)')
print('  payments %.1f, entries %.1f, key indices and entries %.1f' % (paid, b, z))
print('  false match on the entry list %.1f, on the nullifier list %.1f' % (b + log2(KEYS) - 64, paid - 64))
print('  Lemma 6, middle term: %.1f at Q = 2^64, reaches 1 at %.1f' % (Q + z - 116, 116 - z))
print('  Lemma 6, last term: %d for each short payment' % (Q - 80))
print('  tries to match 8 bytes of one entry: %.1f' % (64 - b))
c = log2(16 + 16 * 2**2)
print('the failure term of SPR, 80 Q^2 delta\' (exponents of 2)')
print(
    '  %.1f at Q = 2^64; 3ab times it passes 1 at a = %d addresses'
    % (c + 2 * Q + WORST, ceil(2 ** -(log2(3) + b + c + 2 * Q + WORST)))
)
for name, d in (('worst', WORST), ('mean', DELTA), ('proved', PROVED)):
    print('  a = 2^20, %s rate: reaches 1 at %.1f' % (name, -(log2(3) + 20 + b + c + d) / 2))
print('  a = 2^20: the factor 18ab on Module-LWE is %.1f' % (log2(18) + 20 + b))

short, long_ = body(5, 64), body(4, 1824)  # two inputs: five actions in two groups, four in one
unit = lambda groups, size: max(1, groups, ceil(size / 3800))
groups = (1 - SHARE) * 2 + SHARE * 1
units = (1 - SHARE) * unit(2, short) + SHARE * unit(1, long_)
print('two-input payments, by groups')
print('  groups in a block that is full by bytes: %d' % (BLOCK / ((1 - SHARE) * short + SHARE * long_) * groups))
print('  per second under two stamps of 1,024 groups: %.1f' % (2 * 1024 / groups / SPACING))
print(
    '  units of a long and a short payment: %d, %d; with one input: %d, %d'
    % (unit(1, long_), unit(2, short), unit(1, body(3, 1824)), unit(1, body(4, 64)))
)
print(
    '  per second at 500 units: always long %.1f, fee note %.1f'
    % (500 / unit(1, long_) / SPACING, 500 / units / SPACING)
)
print('  groups needed to match a full block of long payments: %d' % (BLOCK / long_ * groups))

entry = 1734 + 64 + 32 // 4  # an entry, its output and a quarter of a descriptor
print('trials of tag keys%22s%18s%24s' % ('s a day, 10 per s', 'min a year', 's a day, full blocks'))
for name, ns in NS.items():
    day = 10 * SHARE * 86400 * KEYS * ns / 1e9
    print(
        '  %-20s%18.1f%18.1f%24.1f' % (name, day, day * 365 / 60, BLOCK // entry * (86400 // SPACING) * KEYS * ns / 1e9)
    )
