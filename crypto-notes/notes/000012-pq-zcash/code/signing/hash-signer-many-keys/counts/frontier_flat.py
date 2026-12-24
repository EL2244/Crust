# frontier_flat.py HASH n s DIGEST COVER ROUTED BYTES_A_PLACE full|z|se TOPS QUANT
# Searches SPHINCS+C parameters for the least upload in the flat design, under several caps on signing cycles (calls times the model's unit cycles).
# HASH: K12 or K24 (Keccak with 12 or 24 rounds) or S2 (SHA-256). n, s: bytes of outer and inner values. DIGEST, COVER: bits asked of the digest and of FORS.
# ROUTED: 1 pools the chains. BYTES_A_PLACE: upload per circuit place (one 12-round call). full, z, se: encrypted signature, option Z or option SE.
# TOPS: comma-separated heights to try for a cached top tree (0: none). QUANT: 1 rounds the circuit up to whole blocks.
import sys,itertools,numpy as np
from math import *
ce=lambda a,b:-(-a//b)
R=np.arange(1,500); lf=np.array([lgamma(x+1) for x in R])
def cover(H,a,k,q=64):
    lam=2.0**(q-H); e=-lam+R*log(lam)-lf+k*np.log(-np.expm1(R*log1p(-2.0**-a))); m=e.max(); return -(m+log(np.exp(e-m).sum()))/log(2)
def cnt(ws):
    f=np.array([1.0])
    for w in ws: f=np.convolve(f,np.ones(w)/w)
    return f
def KS(x): x=max(x,.25); return max(1-2*sum((-1)**(j-1)*exp(-2*j*j*x*x) for j in range(1,40)),1e-9)
# hash: places a call, cycles a call, calls to hash m bytes, bytes a PRF call
HS={'K12':(1,4600,lambda m:ce(m+49,136),136),'K24':(2,8900,lambda m:ce(m+49,136),136),'S2':(2,1800,lambda m:ce(m+31,64),32)}
def links(Lv,routed,W=10):
    o=[]
    for b in(1,2,3,4):
        for v in range(24,140):
            for vw in range(0,v,1):
                ws=[2**b]*(v-vw)+[2**(b+1)]*vw; bits=(v-vw)*b+vw*(b+1); free=bits-(b+1 if vw else b)  # last chain = slack
                if not Lv-13<=free<=Lv: continue
                if vw and vw%4: continue
                f=cnt(ws); S=sum(ws)-v
                for d in (range(S//4,S//2+1) if routed else [S//2]):
                    tr=2.0**(Lv-bits)/f[d]
                    if routed:
                        if tr>2e4: continue
                        var=-1/min(log(f[d+1])-2*log(f[d])+log(f[d-1]),-1e-9); tr/=KS((W/2+.6)*d/v/sqrt(var))
                    if tr>2e4: continue
                    # share of digits 0
                    g=cnt(ws[1:]); p0=g[d]/ws[0]/f[d]; g2=cnt(ws[:-1]); p1=g2[d]/ws[-1]/f[d]; z0=(v-vw)*p0+vw*p1
                    o.append((v,S,d,max(tr,1),z0,b,vw))
    return o
def run(hs,n,ns,Lv,tg,routed,pb,esc,tops=(0,),caps=(380,500,700,950,1400,1878),quant=0):
    pl,cy,T,pr=HS[hs]; LK=links(Lv,routed); ln=ce(ns,8); feet={}
    for H in range(60,70):
        f=[]
        for a in range(5,12):
            for k in range(9,45):
                z=max(0,ceil(tg-cover(H,a,k)))
                if z>13 or cover(H,a,k)>tg+6: continue
                f.append((k*(ns+a*n),(k*a+T(2*k*n))*pl+k*a*.15+ce(H+a*k+z,1088 if pr>32 else 256)*pl+1,k*2**a*(2+ns/pr)+2**z,(a,k,z)))
        feet[H]=f
    for b in tops:
      best={c:None for c in caps}
      for L in range(6,24):
        m=L-(b>0)
        for H in range(60,70):
            q,r=divmod(H-b,m); K=(m-r)*2**q+r*2**(q+1)+(b>0)
            if K*130*2*cy>caps[-1]*1e6: continue
            for v,S,d,tr,z0,bb,vw in LK:
                c1=K*(S+T(v*n)+ce(v*ns,pr)+1)+L*tr
                if c1*2*cy>caps[-1]*1e6: continue
                if routed: lay=d*(pl+.3+.25*(esc=='full')*ln/2)+v*2/32
                else: lay=S*(pl+ln/32)+v*(ns+n)/800
                lay+=T(v*n)*pl+v*n/800+pl+3
                for fb,fp,fc,fn in feet[H]:
                    M=(c1+fc)*2*cy/1e6
                    if M>caps[-1]: continue
                    ct=fb+L*(v*ns+4)+H*n+36; rep=ct-L*z0*(ns-n)-b*n
                    places=fp+L*lay+(H-L+1)*(pl+.15)
                    if esc=='full': places+=ct/136*1.25; up=ct
                    elif esc=='z': places+=ct/136*1.25; up=32
                    else: up=36+ns+L*(2*n+4+ns*(3 if routed else 1)); places+=up/136*1.25
                    cost=up+(pb*places if not quant else pb*2048*ceil((places+256)/2048))+1e-3*M+1e-4*places
                    for c in caps:
                        if M<=c and (best[c] is None or cost<best[c][0]): best[c]=(cost,up,rep,places,M,L,H,q,r,v,S,d,tr,bb,vw,fn,L*((d if routed else S)+T(v*n)+1)+H-L+1+fn[0]*fn[1]+T(2*fn[1]*n)+1,2**b*(S+T(v*n)+ce(v*ns,pr)+1)*cy/1e6)
      for c in caps:
        x=best[c]
        if x: print(hs,n,ns,'R' if routed else 'U',esc,'top',b,'cap',c,'| cost %d ct %d reply %d places %d M %d | L%d H%d h%d+%d v%d S%d d%d tr%d w2^%d vw %d F%s calls %d key %dM'%x,flush=True)
if __name__=='__main__':
    a=sys.argv; run(a[1],int(a[2]),int(a[3]),int(a[4]),float(a[5]),int(a[6]),float(a[7]),a[8],tuple(map(int,a[9].split(','))),quant=int(a[10]))
