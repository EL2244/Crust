# python3 whole.py > whole.out : the signers of suite C with self-tests in the wallet shell, and the hidden-key signers of hidden/ alone
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('build', exist_ok=True); sys.path.insert(0, '../../../shared/aes-signer/device')
from firmware import signers, whole, bare, traces
S = signers()
# tested: schedule S-minus; rerun: schedule S; h: hidden key, hs: with streamed weights; b, bs: the same without self-tests. The number is the format.
for f in sys.argv[1:] or 'tested-1 tested-2 rerun-1 rerun-2 h3 h4 hs3 hs4 h7 h8 b3 b4 bs3 bs4 b7 b8 bs7 bs8'.split():
    s = S[f]()
    if f[0] == 'b': bare(s, False)
    else: whole(s, True)
for f in () if sys.argv[1:] else ('b3', 'b4', 'bs4', 'b7', 'b8', 'h8'): traces(S[f]())
