# Tests of the challenge-sampling rows, of other lifts of W and of key digits.
from rows import *
import os,random
from collections import Counter
from cryptography.hazmat.primitives.asymmetric import mldsa
PK,SK=getattr(mldsa,f'MLDSA{SET}PublicKey'),getattr(mldsa,f'MLDSA{SET}PrivateKey'); print(f'ML-DSA-{SET}')
random.seed(2); ok=0
for it in range(8):
    sk=SK.generate(); pk=sk.public_key().public_bytes_raw(); ctx=os.urandom(31); m=os.urandom(32); sig=sk.sign(m,ctx)
    tr,B=expand(pk); Mp=bytes([0,31])+ctx+m; ct,u,h=decode(sig); S=rows(Sys(),tr,B,Mp,ct,u,h); ok+=not S.bad
print('honest, 264 bytes',ok,'/8')
st={k:r.bits for k,r in S.rows.items()}; miss=[]; cnt=Counter()
nb=len(st['bal'])
for i in list(range(512,nb,6))+list(range(nb-60,nb,2))+[nb-20,nb-3,nb-2,nb-1]:
    p=random.choice([random.randrange(TAU),random.randrange(264)])
    b=rows(Sys(st,('bal',i,p)),tr,B,Mp,ct,u,h).bad; cnt[tuple(sorted(b))]+=1
    if not b: miss.append((i,p))
print('ball flips passed',miss,sum(cnt.values()),cnt)
def f(d):
    def g(Wv): Wv=Wv.copy(); Wv[2,9]=d(Wv[2,9]); return Wv
    return g
for nm,d in(('other lift',lambda x:(x+q)%(2*q)),('+%d'%MD,lambda x:x+MD),('top',lambda x:2*q+x%MD)):
    print(nm,sorted(rows(Sys({},('W',f(d))),tr,B,Mp,ct,u,h).bad))
B2=B.copy(); B2[1,2,3]+=q; print('digits + q',sorted(rows(Sys(),tr,B2,Mp,ct,u,h).bad)); B2[1,2,3]+=1; print('other key',sorted(rows(Sys(),tr,B2,Mp,ct,u,h).bad))
