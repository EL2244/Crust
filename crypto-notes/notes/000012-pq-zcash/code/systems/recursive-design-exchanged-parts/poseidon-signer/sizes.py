# candidate shapes after SmallWood (2025/1085); 8,390 modelled cycles a permutation; 148 S-boxes; g0 estimates the verifier's products at the openings
from math import comb, log2, ceil
p=2**31-2**24+1; lp=log2(p)
def nodes(l,h):
    N=1<<h; t=0
    for z in range(h):
        m=N>>z; s=1<<z
        t+= m*(comb(N-s,l)-comb(N-2*s,l))/comb(N,l)
    return t
def row(th,h,s,dbl,lam=128): # degree, tree height, columns, paired columns
    n=ceil(148/s)<<dbl; dq=4*s-dbl; mu=ceil(dq/n); N=1<<h
    for l in range(8,120):
        d=n+l-1
        e4=sum(log2((d-i)/N) for i in range(l))-(lp-30)*ceil(l/(30//h))
        if e4<=-lam: break
    else: return
    if d+2>N or mu>s or ceil(l/(30//h))>15: return
    ew=ceil((log2(comb(N,d+2))+lam)/lp); ek=ceil(ew/th); eta=ek*th
    rows=s+(mu+2)*th; leaf=rows+eta+10; lp_=ceil(leaf/15)
    nu=ceil(dq/mu)
    el=eta*n+(dq+n+nu)*th+l*(rows+eta)+9*l+9*nodes(l,h)+9+9+16+1
    g0=l*((ek+2)*(d+1)+ek*(ceil(rows/th)+1)+s+mu+2)+l*(l-1)//2
    return dict(th=th,N=N,s=s,n=n,l=l,d=d,eta=eta,etamin=ew,rows=rows,leaf=leaf,lp=lp_,KB=round(el*31/8/1000,2),Mc=round(N*(lp_+1)*8390/1e6,1),polyKB=round((rows+eta)*(d+1)*4/1000,1),g0=g0,e4=round(e4,1),e1=round(log2(comb(N,d+2))-eta*lp,1))
if __name__=='__main__':
  for th,dbl in [(5,0),(8,0),(5,1),(8,1)]:
    for h in (8,9,10,11,12):
      for s in (4,5,6,8,10,12,15,16,20):
        r=row(th,h,s,dbl)
        if r and r['polyKB']<13: print('CP'[dbl],' '.join(f'{k}={v}' for k,v in r.items()))
