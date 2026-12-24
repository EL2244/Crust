"""judged.py DIR : fails unless, after compare.sh, each validator judged every block of every chain that it covers as the first validator did,
and the chains hold block proofs that were taken (and, among altered blocks, refused)."""
import glob, json, os, re, sys
D = sys.argv[1]; bad = []
for folder in D, D + '/alt':
    sealed = 0; files = glob.glob(folder + '/*.ch')
    for p in files:
        f = open(p, 'rb'); br = json.loads(f.readline())['BR']; n = 0
        while x := f.read(4):
            b = f.read(int.from_bytes(x, 'little')); why = f.read(f.read(1)[0]); n += 1
            sealed += why == b'vseal' if folder != D else not why and len(b) > 20000
        for v in ['validate', 'second'] + ['supply'] * (len(br) == 1 and len(br[0]['K']) == 1):
            out = open('%s/v/%s.%s-%s' % (D, v, os.path.basename(folder), os.path.basename(p)[:-3])).read()
            if not n or not re.search(r'^same %d differ 0 ' % n, out, re.M): bad.append('%s on %s, %d blocks' % (v, os.path.relpath(p, D), n))
    if not sealed and (files or folder == D): bad.append('no block proof in ' + os.path.basename(folder))
for x in bad: print('FAILS:', x)
sys.exit(bool(bad))
