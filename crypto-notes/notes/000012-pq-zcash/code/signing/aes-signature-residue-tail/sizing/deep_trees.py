# Search for sets with deeper trees, for verifiers outside a circuit. Runs model.py with the exact distribution of the sibling words and with the lower masks of Lemma 9' (TB = 0).
# Bytes and errors are exact. Cycles only steer the search: they are model.py's estimate plus 5.5M, a constant fitted to four emulated sets.
import sys,numpy as np;sys.argv=sys.argv[:1]
from functools import lru_cache
from math import comb
LM,WM=26,700
def join(A,B,wa,wb):
    o=np.zeros((LM+1,WM))
    for i in range(LM+1):
        for j in range(LM+1-i):
            if A[i].any() and B[j].any() and i+j:
                c=np.convolve(A[i],B[j])[:WM];s=(wa if i==0 else 0)+(wb if j==0 else 0);o[i+j,s:]+=c[:WM-s]
    o[0,0]=1;return o
@lru_cache(None)
def law(N,ht,sh):
    A=np.zeros((LM+1,WM));A[0,0]=A[1,0]=1
    for s in range(ht):w=4-(s<sh);A=join(A,A,w,w)
    c=1
    while c<N>>ht:A=join(A,A,4*c,4*c);c*=2
    return np.cumsum(A,1)
src=open('model.py').read().split("if __name__")[0]
for a,b in (('sp=1;','sp=TB;'),('d=k+l+e;','d=k+l+e-1+TB;'),('Wb=2*j*(d+1)-16','Wb=2*j*(k+l+e+1)-16'),('D=dist(N,ht,l,sh)','D=law(N,ht,sh)[l]/comb(N,l)'),('l>32','l>26'),('2.4e6','7.9e6'),("CAP or [D[int(q*4000)] for q in(.004,.01,.03,.1,.3,.6)]","[int(np.searchsorted(D,w/t)) for t in(256,512,1024,2048,4096,8192) if w<t*.8]"),("sum(x<=cap for x in D)/len(D)+1e-9","float(D[cap])")):assert src.count(a)==1,a;src=src.replace(a,b)
exec(src);KS=[8,16,24]
for rel,md in(('S',1),('S',-1),('S',2),('S',0),('P5',-1),('P5',2)):
    R=[]
    for TB in(0,1):R+=[x for x in rows(rel,md,[(2048,9),(4096,10),(8192,11)]) if TB or (x[2][2]>x[2][3] and (rel!='S' or x[2][2]<24))]
    for B in((55,62,72,82,95,125) if rel=='S' else(105,120,135,170)):print(rel,md,B,sorted(x for x in R if x[1]<=B)[:1],[y[:3] for y in sorted(x for x in R if x[1]<=B and x[2][4])[:1]],flush=True)
