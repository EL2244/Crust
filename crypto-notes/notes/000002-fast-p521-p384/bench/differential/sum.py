"""sum.py DIR: totals of the files DIR/CORE/oN that diff wrote. A result is one call of one library under one CPU feature word and method."""
import collections, glob, sys


def backend(cpu, curve):
    if cpu & 1:
        return 'ifma128' if cpu & 16384 else 'ifma'
    if cpu & 2:
        return 'avx2' if cpu & 32 else 'mulx'
    if cpu & 4:
        return 'sve' if cpu & 2048 else 'words' if cpu & 256 and curve == 'P-384' else 'neon'
    return 'portable'


count = collections.defaultdict(collections.Counter)
for f in glob.glob(sys.argv[1] + '/*/o*[0-9]'):
    core = f.split('/')[-2]
    for w in map(str.split, open(f)):
        if w[0] == 'ref':
            count['processes by core, with the reference'][core, ' '.join(w[1:3])] += 1
        if w[0] == 'result':
            n = int(w[5]) + int(w[6])
            count['all']['results'] += n
            count['results by core and backend'][core, backend(int(w[2]), w[3])] += n
            count['results by build'][w[1][2:-3]] += n
            count['results by call'][w[4], 'accepted'] += int(w[5])
            count['results by call'][w[4], 'refused'] += int(w[6])
        if w[0] == 'input':
            count['all']['inputs'] += int(w[3]) + int(w[4])
            count['inputs by core'][core] += int(w[3]) + int(w[4])
        if w[0] == 'wrong':
            count['all']['results that differ from the reference'] += int(w[3])
        if w[0] == 'class':
            count['answers of the reference by kind of input'][' '.join(w[3:]) + ':', 'accepted'] += int(w[1])
            count['answers of the reference by kind of input'][' '.join(w[3:]) + ':', 'refused'] += int(w[2])
for title in sorted(count):
    print('#', title)
    for k, v in sorted(count[title].items()):
        print(*(k if isinstance(k, tuple) else [k]), v)
sys.exit(count['all']['results that differ from the reference'] != 0 or not count['all']['results'])
