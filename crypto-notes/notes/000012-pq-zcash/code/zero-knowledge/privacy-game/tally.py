"""Adds up menus.out, plants.out and slack.out into the table of symbolic runs."""

import re
from collections import defaultdict

row = lambda line: 'recursive' if line.startswith('recursive') else 'logged, second stage, flat'
seqs, runs, wins, capped = defaultdict(int), defaultdict(int), defaultdict(int), []
for line in open('menus.out'):
    if m := re.search(r'menu (\w+) depth \d+: (\d+) sequences.* (\d+) classes over cap\), (.*)', line):
        seqs[row(line)] += int(m[2])
        wins[row(line)] += m[4] != 'none found'
        if int(m[3]):
            capped.append('%s %s' % (line.split(' menu ')[0], m[1]))
    if m := re.search(r'random: (\d+) runs of \d+ queries, (\d+) won', line):
        runs[row(line)] += int(m[1])
        wins[row(line)] += int(m[2])
found = defaultdict(lambda: defaultdict(list))  # row -> fault -> one bit for each variant searched
for name in ('plants.out', 'slack.out'):
    for line in open(name):
        m = re.search(r' plants (\w+) +(won|none found)', line)
        found[row(line)][m[1]].append(m[2] == 'won')
for r in seqs:
    f = found[r]
    print(
        '%s: %d sequences, %d random runs, %d won; %d faults planted, %d caught'
        % (r, seqs[r], runs[r], wins[r], len(f), sum(map(any, f.values())))
    )
    print('  never caught:', ' '.join(x for x in f if not any(f[x])) or '-')
    print('  caught, but missed in some variant:', ' '.join(x for x in f if any(f[x]) and not all(f[x])) or '-')
print('menus with branches over the cap:', '; '.join(capped))
