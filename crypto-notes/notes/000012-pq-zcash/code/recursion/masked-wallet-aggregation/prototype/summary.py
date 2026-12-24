#!/usr/bin/env python3
"""summary.py times.out : one line for each size."""
import re, sys
print('groups  kB  core-s  us/call  delay on 8 cores: first, later (s)  peak GB  verify ms')
for part in open(sys.argv[1]).read().split('== ')[1:]:
    g = int(part.split()[0]); one, eight = part.split('eight cores')
    size = [int(x) for x in re.findall(r'bytes (\d+)', part)]
    core, _, mb = re.search(r'median core-seconds (\S+) wall (\S+); peak MB (\d+)', one).groups()
    first = re.search(r'wall (\S+)', eight).group(1); later = re.search(r'median core-seconds \S+ wall (\S+);', eight).group(1)
    print(f'{g:6} {sum(size) / len(size) / 1000:5.0f} {float(core):7.2f} {float(core) * 1e6 / (1433 * g):8.1f} {float(first):10.2f} {float(later):8.2f} {int(mb) * 2**20 / 1e9:18.1f} {re.search(r"median (\S+) ms", eight).group(1):>9}')
