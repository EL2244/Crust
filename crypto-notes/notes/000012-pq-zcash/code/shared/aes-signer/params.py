# Parameter sets: bytes, grinding, errors, calls and a rough estimate of Cortex-M4 cycles in millions (assumed costs). usage: params.py words nz T boxes N ht lmax [k ...]
import sys,random
from math import lgamma,log2,ceil,log,comb
def lc(n,k): return log2(comb(n,k))
from functools import lru_cache
def dist(N,l,ht):
    # exact law of (#siblings) and mean nodes for uniform l-subset; tree with odd promotion = recursive split at largest power of two < n
    @lru_cache(None)
    def f(n):
        # returns dict j -> list counts by siblings inside subtree with j>=1 opened
        if n==1: return {1:{0:1}}
        h=1<<((n-1).bit_length()-1); A=f(h); B=f(n-h); o={}
        for S in (A,B):
            for j,dd in S.items():
                t=o.setdefault(j,{})
                for s,c in dd.items(): t[s+1]=t.get(s+1,0)+c
        for j,da in A.items():
            for i,db in B.items():
                if i+j>l: continue
                t=o.setdefault(i+j,{})
                for s,c in da.items():
                    for u,e in db.items(): t[s+u]=t.get(s+u,0)+c*e
        return o
    one=dict(f(1<<ht)); one[0]={1:1}; cur={0:{0:1}}
    for _ in range(N>>ht):
        o={}
        for j,da in cur.items():
            for i,db in one.items():
                if i+j>l: continue
                t=o.setdefault(i+j,{})
                for s,c in da.items():
                    for u,e in db.items(): t[s+u]=t.get(s+u,0)+c*e
        cur=o
    del cur[0]
    return cur
def go(words,nz,T,boxes,Ns,ks=(8,),gmax=14.2):
  for N,ht,lm in Ns:
    D=dist(N,lm,ht); h=(N-1).bit_length()
    for k in ks:
      kap=k.bit_length()-1; kr=ceil(words/k); rows=kr+2+2*ceil((T+9+2*nz-(kr*k-words)//2+2)/k)
      for l in sorted(D):
        d=k+l-1; g=ceil(128-l*h+log2(comb(d,l))+lgamma(l+1)/log(2)-1e-9)
        g=max(g,0); pv=lc(N,l)+lgamma(l+1)/log(2)-l*h; w=g-pv
        if w>gmax or w<6: continue
        need=128+lc(N,d+2); eta=ceil((need-13)/64); g1=max(0,ceil(need-64*eta))
        base=32+8*eta*(d+1)+16*(3+2*nz+1+T+6+2*kap+d)+(3 if g1 else 0)+4+nz+kap+3+8*rows*l
        tot=sum(D[l].values()); mean=sum(s*c for s,c in D[l].items())/tot; lb=ceil((rows+2+eta)/8); lg=d.bit_length()-1
        out=[]; acc=0
        for s in sorted(D[l]):
          acc+=D[l][s]; p=acc/tot; ww=w-log2(p)
          if ww>gmax or p>0.97 : continue
          cyc=2*(N*((lb+1)*1040+2710*(rows+2+eta)/23*(lg+(d+1-2**lg)/2**lg)/4.44)+7.9e6*boxes/480+2e5+(2**ww+2**g1)*1040)+9e5
          out.append((s,base+32*s,round(ww,1),round(cyc/1e6)))
        chk=1+2+ceil((eta+rows+1-6)/8)+ceil((eta*(d+1)+1)/8)+1+1+nz+1+ceil((2*T+3)/8)+5+1+kap+ceil((2*d+1)/8)+l*lb+l*ht+ceil((N>>ht)/2)
        print(N,'k',k,'l',l,'eta',eta,'g1',g1,'g',g,'rows',rows,'errJ',round(l*h+g-log2(comb(d,l))-lgamma(l+1)/log(2),2),'errG',round(64*eta+g1-lc(N,d+2),2),'mean sib',round(mean,1),'max',max(D[l]),'meanB',round(base+32*mean),'ht',ht,'circuit calls',chk,out[-12:],flush=True)
if __name__=='__main__':
  if len(sys.argv)<8: sys.exit('usage: params.py words nz T boxes N ht lmax [k ...]')
  a=[int(x) for x in sys.argv[1:]]; go(a[0],a[1],a[2],a[3],[tuple(a[4:7])],ks=tuple(a[7:]) or (8,))
