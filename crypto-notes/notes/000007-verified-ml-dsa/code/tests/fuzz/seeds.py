#!/usr/bin/env python3
"""seeds.py SET DIR [vectors]: first inputs for target.c. Honest calls of each kind, with one change that does not alter the verdict; with the third
argument also the cases of note 000003 and ct0.txt."""
import glob, os, struct, sys
S, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True); here = os.path.dirname(os.path.abspath(__file__)); n = 0
KEYGEN, SIGN, VERIFY, SEED, MU, RAW, QUICK, DET, FORGED = 0, 1, 2, 4, 8, 16, 32, 64, 128
def put(what, coins, key=b'', sig=b'', change=b'', ctx=b'', m=b''):
    global n; n += 1
    open(f'{out}/{n}', 'wb').write(bytes([what]) + coins + struct.pack('<4H', len(key), len(sig), len(change) // 4, len(ctx)) + key + sig + change + ctx + m)
x = bytes(range(32)); put(KEYGEN, x)
for w in (0, QUICK, DET, RAW): put(SIGN | SEED | w, x, ctx=b'c', m=b'message'); put(SIGN | SEED | MU | w, x, m=x + x)
put(SIGN | SEED, x, change=bytes([0, 40, 0, 1]), m=b'message')
for w in (0, RAW): put(VERIFY | SEED | w, x, ctx=b'c', m=b'message')
for k in (0, 4, 5): put(VERIFY | SEED | FORGED, x, change=bytes([k, 1, 0, 250]), m=b'message')
un = lambda s: b'' if s == '-' else bytes.fromhex(s)
for p in (sorted(glob.glob(here + '/../../../../000003-fast-mlkem-mldsa/vectors/*_dsa.txt')) + [here + '/../ct0.txt']) * (len(sys.argv) > 3):
    for f in map(str.split, open(p)):
        form = lambda w: {'pure': 0, 'inner': RAW, 'mu': MU}[w]
        if f[1] != S: continue
        if f[0] == 'dsa-keygen': put(KEYGEN, un(f[2]))
        elif f[0] == 'dsa-verify': f[4] == 'mu' or put(VERIFY | form(f[4]), x, un(f[3]), un(f[7]), b'', un(f[6]), un(f[5]))
        elif f[3] == 'sk' and len(un(f[9])) == 32: put(SIGN | form(f[6]), un(f[9]), un(f[4]), b'', b'', un(f[8]), un(f[7]))
        elif f[3] == 'seed' and len(un(f[4])) == 32: put(SIGN | SEED | DET | form(f[6]), un(f[4]), b'', b'', b'', un(f[8]), un(f[7]))
