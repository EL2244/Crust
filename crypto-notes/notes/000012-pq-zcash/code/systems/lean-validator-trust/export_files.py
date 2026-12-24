"""export_files.py CHAIN OUT : the circuit files of every branch of a chain file, in OUT/<branch name>/, as the Lean validators read them (Br0.of)."""
import sys, os, json, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../logged-design/chain'); os.environ.pop('DUMP', 0); os.environ['REAL'] = 'lans'
import config; config.NET.update(json.loads(open(sys.argv[1], 'rb').readline()))
from ledger import *
import seal_files
for i, b in enumerate(NET['BR']):
    out = '%s/%s' % (sys.argv[2], b['bd'])
    if os.path.exists(out + '/m'): continue
    src = seal_files.files(b)[0]; K = b['K']; P = libk(i + 1, K[0]); lib(i + 1); P.sites([]); rd = lambda n: open(src + '/' + n, 'rb').read(); hashed = rd('hashed'); os.makedirs(out, exist_ok=True)
    for n in ['tabs'] + ['%s%d' % (p, s) for s in range(len(K)) for p in ('full', 'pair')]: shutil.copy(src + '/' + n, out)
    m = PID + bytes([len(K)]) + HM[0] + BD[i] + z(J(libk(i + 1, k).ty for k in K)) + P.tya + P.fd + hashed[-32:] + z(J(le(k, 2) for k in K), 4) + J(le(b['rules'][r]) for r in RN) + hashed[:-32] + rd('entries')
    open(out + '/m', 'wb').write(m)
