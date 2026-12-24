# The schedule of Proposition 1 over all ages and starting times at T = 4096, and the age at which lookup breaks even.
from math import log2, ceil

T = 4096
# seconds: one client's batch in Xiao et al. (ePrint 2026/243), charged for each scan
SCAN = 112
times = {
    line.split()[0]: float(line.split()[1]) * 1e-9 for line in open('clear-times.out') if line.endswith('per note\n')
}

for K in (4, 16, 64):
    batches, wait, rounds = set(), 0, 0
    for now in range(1, T):
        for age in range(1, now + 1):
            z, t, r = now - age, now, 0
            while t - z > 2 * K:
                i = ceil(log2(t - z))
                P = (1 << i) // K
                c = t // P * P
                first = max(0, c - (1 << i))
                assert first <= z
                batches.add((first, c))
                z, t, r = c, c + 2 * P, r + 1
            wait, rounds = max(wait, (t - now) / age), max(rounds, r)
    scans = sum(c - first for first, c in batches if c <= T) / T
    print(
        'K = %d: longest wait %.2f of the age (bound %.2f), most rounds %d, scans per blob %.0f'
        % (K, wait, 4 / (K - 2), rounds, scans)
    )
    print(
        '  break-even age in epochs: '
        + ', '.join('%.0e against %s' % (scans * SCAN / s, name) for name, s in times.items())
    )
