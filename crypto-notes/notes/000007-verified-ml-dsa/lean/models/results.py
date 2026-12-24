#!/usr/bin/env python3
"""results.py put PART: puts the lines of the input into results.txt (or RESULTS), each in the place of the line with the same words before the colon.
results.py merge FILE: the same for the lines of another such file. results.py name: the name of this processor."""
import fcntl, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); FILE = os.environ.get('RESULTS', HERE + '/results.txt')
PARTS = ['calls', 'plants', 'forms']
CORES = {'I 6 85': 'Cascade Lake', 'I 6 106': 'Ice Lake', 'I 6 167': 'Rocket Lake', 'I 6 143': 'Sapphire Rapids', 'I 6 207': 'Emerald Rapids', 'I 6 173': 'Granite Rapids', 'A 23 49': 'Zen 2', 'A 25 1': 'Zen 3',
         'A 25 17': 'Zen 4', 'A 26 2': 'Zen 5', '0x41 0xd0c': 'Neoverse N1', '0x41 0xd41': 'Arm VM, part 0xd41', '0x41 0xd40': 'Neoverse V1', '0x41 0xd4f': 'Neoverse V2'}
def read(t):
    d = {p: {} for p in PARTS}
    for l in t.split('\n'):
        if l[:9] == '# run.sh ': p = l[9:]
        elif l: d[p][l.split(':')[0]] = l
    return d
def store(new):
    with open(FILE, 'a+') as f:
        fcntl.flock(f, fcntl.LOCK_EX); f.seek(0); d = read(f.read()); f.seek(0); f.truncate()
        for p in PARTS: d[p].update(new.get(p, {}))
        f.write('\n'.join('# run.sh %s\n' % p + ''.join(l + '\n' for l in (d[p].values() if p == 'forms' else sorted(d[p].values()))) for p in PARTS if d[p]))
def put(part): t = sys.stdin.read(); print(t, end=''); store(read('# run.sh %s\n%s' % (part, t)))
def merge(file): store(read(open(file).read()))
def name():
    c = dict(re.findall(r'(?m)^([^:\n]*?)\s*: (.*)', open('/proc/cpuinfo').read()))
    k = c['CPU implementer'] + ' ' + c['CPU part'] if 'CPU part' in c else '%s %s %s' % ('I' if 'Intel' in c['vendor_id'] else 'A', c['cpu family'], c['model'])
    print('Skylake' if k == 'I 6 85' and int(c['stepping']) < 5 else CORES.get(k, 'processor ' + k))
if __name__ == '__main__': globals()[sys.argv[1]](*sys.argv[2:])
