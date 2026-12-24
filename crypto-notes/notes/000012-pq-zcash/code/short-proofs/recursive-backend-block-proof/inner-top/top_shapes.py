# top_shapes.py g : Pareto front (modelled work, calls of the node layer) over level shapes of the inner top for 2^g batches
import sys,math,functools
from math import log2,ceil,isqrt
g=int(sys.argv[1]); kb=85<<g; LN=8
while kb>2<<LN: LN+=1
HASH,ROW0,ROW16=12e-6,200e-6,70e-6  # assumed unit costs: a hash call, a point of level 0, a point with 16-element leaves
k0=LN+5; ch=-(-kb>>LN-3)
@functools.lru_cache(None)
def A(n,kk,R,nv,gf):
    B=2**gf; ba=n
    for f in range(2,9):
        for lL in range(2,41):
            D=B>>f; Lm=int(2**(lL/2)); lp=3*(128+log2(Lm)-log2(D))-(R+3)*(128-log2(nv)); r=B-D-2-sum(2**(128+lp/i) for i in range(1,R+1))
            if r<1: continue
            d=ceil(n/r); lo,hi=isqrt(n*(kk-1)),n
            while hi-lo>1:
                a=(lo+hi)//2; de=a*a-n*(kk-1)
                if de>0 and n*(a-kk+1)//de<=Lm: hi=a
                else: lo=a
            a=hi+R*d
            if a<ba and a-2*R*d>=kk: ba=a
    return ba
def lev(l,fb,nco,lk,kk,gq,gf,rest):
    n=nco<<lk; R=fb+6*(l==0); a=A(n,kk,R,R-1+lk+4,gf)
    if a>=n: return None
    t=ceil((132-gq+.01)/-log2((a-1)/n)); np=R+3+3*(l==0); dp=n.bit_length()-1; w=8 if l==0 else 2**fb//4
    c=sum((t>>i&1<<0)*2**i*(w+dp-i) for i in range(9))+2**(t.bit_length()-1)+R*(1+(np+2)//4)+np*rest/4+np/2+(t*1.25+np)/4+2+(t+np)*rest*2/95
    return n*((w+1)*HASH+(ROW0 if l==0 else ROW16 if fb==4 else HASH*2**fb))+HASH*(2**gq+(R+1)*2**(gf+4)),c,t
def par(x):
    x.sort(); o=[]
    for a in x:
        if not o or a[1]<o[-1][1]-4: o.append(a)
    return o
def tails(k,d):
    for fb in (2,3,4,5):
        if 2<=k-fb<=9 and -(-(kb<<8)>>(k0-k+fb))<=1000: yield [fb]
        if d<3 and k-fb>5 and fb>2:
            for t in tails(k-fb,d+1): yield [fb]+t
best=[]
for fbs in tails(k0,1):
    F=[(0,0,'')]; kf=k0-sum(fbs); KQ=-(-(kb<<8)>>k0-kf)
    for l in range(len(fbs)+1):
        lk=k0-sum(fbs[:l]); O=[]
        for z in range(2,12):
            nco=16<<z if l else 2<<z
            if nco<<lk>1<<(23 if l else 24) or not l and (nco<2*ch or nco>2048): continue
            for gq in range(16,25):
                for gf in (11,13,15,17):
                    x=lev(l,fbs[l-1] if l else 1,nco,lk,KQ<<lk-kf,gq,gf,lk+4+(fbs[l-1] if l else 7))
                    if x and x[2]<128: O.append((x[0],x[1],'(%d,%d,%d,%d)'%(fbs[l-1] if l else 1,z if l else nco,gq,gf)))
        P=par(O); F=par([(a[0]+b[0],a[1]+b[1],a[2]+b[2]) for a in F for b in P])
    best+=[(a[0],a[1]+KQ/4+kf+4,a[2]) for a in F]
for mu in (1.,.45,.2,.08,.03): a=min(best,key=lambda a:a[1]+mu*a[0]); print(g,mu,'work %.0f calls %.0f %s'%a)
