# python3 whole.py > whole.out : these signers in the wallet shell, from reset to the last wipe
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('build', exist_ok=True); sys.path.insert(0, '../../../shared/aes-signer/device')
from firmware import signers, whole, bare, traces
S = signers()
for f in sys.argv[1:] or ('85', '86', '87', '89', '69', '71', 'columns-81', 'columns-82'):
    s = S[f](); whole(s, False); whole(s, True)
for f in () if sys.argv[1:] else ('85', '86', '87', '69', 'columns-82'): traces(S[f]())
