# python3 run.py > run.out : the bare signer of suite P on the emulator
import sys,os
os.chdir(os.path.dirname(os.path.abspath(__file__)));sys.path.insert(0,'../../../shared/aes-signer/device')
from bench import Signer
S=Signer('signer.c','p');S.known()
for f in(0,1):S.compare(f,12);S.compare(f,1,'-DVEC -DNOSW -DKAT=512 -DKM=%d'%(15,5)[f]);S.stats(f,4000,'-DVEC',(3,13),(8,),(9,22,10),1050)
