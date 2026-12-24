# Prices of store and load. Unit: one hash call proved in circuit (P1 BLAKE3, P2 Keccak-f).
import os
from math import *
def lC(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
P1=dict(lam=135,dig=32,F=32,blk=64,tag=0,bits=16384); P2=dict(lam=263,dig=48,F=48,blk=136,tag=16,bits=40960)
# Work outside the circuit at P1, in ms, from times.out: the tree by (log K, log m); a product in GF(2^256); a product by a point; one compression in a batch.
T=[l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'times.out'))]
TREE={(int(l[2]),int(l[4])):float(l[6]) for l in T if l[0]=='tree'}
PROD,KPROD,COMP=(max(float(l[-1]) for l in T if l[0] in x)*1e-6 for x in (('values','point_weights'),('row_weights',),('batch_compression',)))
MEASURED={l[0]:float(l[3]) for l in T if l[1]=='prover'}
def plan(p,lK,lm,t,s,nd=2,r=4,mulbits=None):
    dig,F,b,tag,bits=(p[x] for x in('dig','F','blk','tag','bits')); mb=mulbits or 16*F
    K=2**lK;m=2**lm;h=lK-lm+r;n=2**h;k=K//m; g=[2**i for i in range(12) if t>>i&1]; best=None
    hs=lambda x:ceil((x+tag)/b)
    for cc in range(1,h+1):
        leaf=hs(m*F);cap=hs(2**cc*dig); hd=hs(nd*dig+s*F) if s else 0; ex=ceil(s*F/b); pos=ceil(t*h/8/b)
        calls=t*(leaf+h-cc)+cap+hd+ex+pos+1
        mux=(sum(max(0,2**cc-x) for x in g)+t*(h-cc))*8*dig/bits
        mul=2*lK*s+2*(lK-lm)*t+t*m+2*(s+t)+2*lm; wr=K*8*F/bits
        tree=TREE.get((lK,lm),inf)
        x=dict(all=calls+mux+mul*mb/bits+wr,calls=calls,stc=hd+ex+2,st=hd+ex+2+(2*lK*s+2*s)*mb/bits+wr,m=m,k=k,n=n,c=cc,t=t,s=s,mul=mul,mux=mux,wr=wr,
               parts=(t*leaf,t*(h-cc),cap,hd,ex,pos),by=2**cc*dig+t*(h-cc)*dig+t*m*F+nd*dig+s*F,ld=tree+(s*K+K)*PROD+t*k*KPROD,sm=tree+2*s*K*PROD)
        if best is None or x['all']<best['all']: best=x
    return best
# mode: E exact load, L stored page, C canonical, J Johnson variant
def opt(p,lK,mode,g=0,mulbits=None,key=lambda x:x['all']):
    o=[]
    for lm in range(1,8):
        k=2**(lK-lm);n=16*k
        if k<8: continue
        per=8*p['F']-log2(2**lK-1)
        if mode=='J': a=4*k; B=log2(n*(a-k+1)/(a*a-n*(k-1)))
        else: a=k; B=lC(n,k)
        t=ceil((p['lam']-g)/log2(n/(a-1)))
        s={'E':0,'C':ceil((p['lam']+2*B-1)/per)}.get(mode,ceil((p['lam']+B)/per))
        x=plan(p,lK,lm,t,s,{'E':0,'C':1}.get(mode,2),mulbits=mulbits); x['eld']=t*log2((a-1)/n); x['epin']=(2*B-1 if mode=='C' else B)-s*per; x['B']=B; o.append(x)
    return min(o,key=key)
