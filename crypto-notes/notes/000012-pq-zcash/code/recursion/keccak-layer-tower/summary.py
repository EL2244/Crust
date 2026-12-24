#!/usr/bin/env python3
# One line for each tower in runs/: mean bytes, bytes on 128 transactions, mean bytes by layer, Keccak calls, the prover's core-seconds
# (mean and range) and the verifier's seconds (median), over the five runs.
import glob, os, re
from statistics import mean, median
def read(name):
    t = open(os.path.dirname(os.path.abspath(__file__)) + '/runs/%s.out' % name).read()
    size = re.findall(r'^(.*?): (\d+) bytes, layers (\[.*?\]), nonces (\d+) bytes, paths (\d+) bytes, Keccak calls (\[.*?\]), accepted', t, re.M)
    time = re.findall(r'^(.*?): prover ([\d.]+) core-s.*nonces 2\^([\d.]+); verifier ([\d.]+) s, search 2\^([\d.]+)', t, re.M)
    big = [int(s[1]) for s in size if s[0] == 'a128.bin']; size = [s for s in size if s[0] != 'a128.bin']; time = [s for s in time if s[0] != 'a128.bin']
    p = [float(s[1]) for s in time]
    return dict(bytes=mean(int(s[1]) for s in size), big=big, layers=[round(mean(x)) for x in zip(*(eval(s[2]) for s in size))], nonces=mean(int(s[3]) for s in size),
                paths=mean(int(s[4]) for s in size), calls=size[0][5], prover=mean(p), low=min(p), high=max(p), verifier=median(float(s[3]) for s in time), search=median(float(s[4]) for s in time))
if __name__ == '__main__':
    for f in sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/*.txt')):
        n = os.path.basename(f)[:-4]; r = read(n)
        print('%s: %.0f bytes%s, layers %s, nonces %.0f, paths %.0f, calls %s, prover %.0f (%.0f to %.0f), verifier %.2f, search 2^%.1f' % (n, r['bytes'], ''.join(' (%d on 128)' % b for b in r['big']),
              r['layers'], r['nonces'], r['paths'], r['calls'], r['prover'], r['low'], r['high'], r['verifier'], r['search']))
