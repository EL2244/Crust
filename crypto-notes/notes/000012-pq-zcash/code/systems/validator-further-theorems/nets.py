"""nets.py OUT : the genesis record that BR describes, as a chain file with no block, and its circuit files under OUT/files."""
import chain, json, os, sys
out = sys.argv[1]; sys.argv[1:] = []; os.environ['REAL'] = 'lans'
from hostile import *
import branch_files
for b in NET['BR']:
    d = '%s/files/%s' % (out, b['bd'])
    if not os.path.exists(d): os.makedirs(d); branch_files.write(b, d)
open('%s/%s.ch' % (out, BD[-1].hex()[:8]), 'w').write(json.dumps(dict(NET, pid=PID.hex(), pre=[])) + '\n')
