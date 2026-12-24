# python3 whole.py > whole.out : the signer of suite P in the wallet shell, from reset to the last wipe
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('build', exist_ok=True); sys.path.insert(0, '../../../shared/aes-signer/device')
from firmware import signers, whole
S = signers()
for f in sys.argv[1:] or ('81', '82'):
    s = S[f](); whole(s, False); whole(s, True)
