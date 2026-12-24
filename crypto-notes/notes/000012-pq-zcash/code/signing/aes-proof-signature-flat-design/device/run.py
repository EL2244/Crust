# python3 run.py > run.out : bare signers of suite C on the emulator
import sys,os
os.chdir(os.path.dirname(os.path.abspath(__file__)));sys.path.insert(0,'../../../shared/aes-signer/device')
from bench import Signer
S=Signer('signer.c','c');T=Signer('signer_small_tables.c','c');R=Signer('signer_rerun.c','c');H=Signer('hidden_key.c','c','hidden');G=Signer('hidden_key_streamed.c','c','hidden');F=Signer('search_free.c','c','free');K=Signer('search_free.c','c','free',True)
S.known();H.known()
for f in(0,1):
  S.compare(f,24)
  for x in T,R,H,G,F,K:x.compare(f,2)
  for x in S,H,G:x.compare(f,1,'-DVEC -DNOSW -DKAT=512')
  S.stats(f,4000,'-DVEC',(3,13),(8,),(9,22,10));R.stats(f,4000,'-DVEC -DNOSW',(32,),(35,),(36,16,37));H.stats(f,1000,'-DVEC -DNOSW',(3,13),(8,),(9,22,10))
S.traces(0,4);S.traces(1,4)
for x in T,R,H,G:x.traces(1,3)
