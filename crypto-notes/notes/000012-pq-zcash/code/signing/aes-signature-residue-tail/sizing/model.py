# model.py S|P5 MODE [k ..]: bytes and calls (counted), millions of Cortex-M4 cycles for two gated passes (estimated); best sets under cycle budgets
import sys,random
from math import comb,perm,log2,ceil
from functools import lru_cache
@lru_cache(None)
def lev(N,ht,l):
    random.seed(1);o=[]
    for _ in range(NS):
        J=set(random.sample(range(N),l));c=[]
        for _ in range(ht):
            P={p>>1 for p in J};c.append(2*len(P)-len(J));J=P
        o.append(c+[(N>>ht)-len(J)])
    return o
@lru_cache(None)
def dist(N,ht,l,sh):return sorted(4*sum(c)-sum(c[:sh]) for c in lev(N,ht,l))
NS,CAP=4000,0
KS=[int(x) for x in sys.argv[3:]] or (8,16,24,32)
REL={'S':(31,4,5,8.1,4,1),'P5':(100,3,7,27,18,5)}
def rows(rel,mode,Ns):
    we,T,nz,mm,hs,nl=REL[rel];npad=T+10+2*nz;R=[]
    for N,ht in Ns:
      hb=(N-1).bit_length()
      for k in KS:
        rw=ceil((we+npad)/(k//8))
        for j in (4,8):
          e=ceil(k/j)-1
          if (e+1)*(j-1)>=k or e>7 or rw<16:continue
          sp=1;n=rw+j
          for r in([0] if mode==0 else [3] if mode in(1,3) else [4] if mode<0 else [5,6]):
            for l in range(12,6*(64//hb)+1):
              d=k+l+e;thr=max(d+1+2*r,d+e+r) if r else d+e;g=max(0,ceil(128-hb*l+log2(perm(thr,l))));w=2**g*2**(hb*l)/perm(N,l)
              if w>9000 or d+r>63:continue
              s=d+2+2*r
              if r:
                hv=(r+1)*(128-log2(n<<r.bit_length()))-log2(comb(N,s))-128;sh=min(7,ht,int((hv+10)//s)) if mode>1 else 0;g1=max(0,ceil(sh*s-hv));eta=8
                if g1>10 or (mode>1 and sh<1):continue
              else: need=128+log2(comb(N,s));eta=4*ceil((need-10)/64);g1=max(0,ceil(need-16*eta));sh=0
              nr=n+eta;lb=ceil((nr+4*(sh>0))/32);Rb=2*eta*(d+r+1)
              if Rb>1856 or l>32:continue
              Wb=2*j*(d+1)-16;base=32+8*(sh>0)+Rb+16*(npad+1)+Wb+3*(g1>0)+7+nz+2*rw*l;D=dist(N,ht,l,sh)
              rc=n*(r+1)*((r+1)*640+1100+305*(d+1)) if r else n*eta*(d+1)*40
              fx=2*(N*((lb+1)*1045+lb*(770+17*(d+r+1-38)))+mm*1e6+3e4*(d-34)+rc)+2.4e6
              ch=3+ceil((hs+4)/8)+ceil((hs+12+(sh>0))/8)+ceil(((4*r+4 if r else (n+eta+2)//4)-6)/8)+ceil((Rb+32+32*(Rb>928))/64)+ceil((2*nz-2)/8)+2+nz+1+2+6+ceil((2*(1+T+nl)-6)/8)+ceil((Wb+48)/64)+l*lb+ceil((N>>ht)/2)
              for cap in CAP or [D[int(q*4000)] for q in(.004,.01,.03,.1,.3,.6)]:
                p=sum(x<=cap for x in D)/len(D)+1e-9
                R.append((base+8*cap,round((fx+2*(w/p*(1080+900/2**g)+2**g1*1075))/1e6,1),(N,ht,k,j,sp,r,eta,sh,l,g1,g,cap),'leaf',2*nr+8*(sh>0),'circ',ch+l*ht,'tries',round(w/p),'G',round((hv+128-sh*s if r else 16*eta+128-need)+g1,2),'J',round(hb*l+g-log2(perm(thr,l)),2)))
              if g==0:break
    return R
if __name__=='__main__':
    rel,mode=sys.argv[1],int(sys.argv[2]);R=rows(rel,mode,[(512,6),(768,6),(1024,7),(1536,7),(1792,7),(2048,7),(2048,8),(3072,7),(3584,7),(3072,8),(3584,8),(4096,8)])
    for B in((30,33,36,40,45,50,55,66) if rel=='S' else(75,85,100,115,130)):print(rel,mode,B,sorted(x for x in R if x[1]<=B)[:2])
