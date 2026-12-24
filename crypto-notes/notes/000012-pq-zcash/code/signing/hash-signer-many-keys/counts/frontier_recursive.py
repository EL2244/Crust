# frontier_recursive.py n s n3 DIGEST COVER BMAX TOP : BLAKE3 signer of the recursive design (slack chain, pairs, counters, window 15) with outer values of n and inner values of s bytes. Least bytes (b), calls (c) or cycles (m) under caps; unit cycles are model constants, two passes.
import sys; from frontier_flat import cover,cnt,KS,ce; from math import *; import numpy as np
def Tc(x,m):  # x words a value
    c=0; first=True
    while m:
        j=min(m,(118-(0 if first else x))//x); c+=ce(2+(0 if first else x)+x*j,8); m-=j; first=False
    return c
def links(Lv,bmax):
    o=[]
    for b in range(2,bmax+1):
        for v in range(28,90):
            for vw in (range(0,v,2) if b<bmax else [0]):
                ws=[2**b]*(v-vw)+[2**(b+1)]*vw; bits=(v-vw)*b+vw*(b+1); free=bits-(b+1 if vw else b)
                if not Lv-13<=free<=Lv+1: continue
                f=cnt(ws); S=sum(ws)-v; g=cnt(ws[1:]); g2=cnt(ws[:-1])
                for d in range(S//4,S//2+1):
                    tr=2.0**(max(Lv,free)-bits)/f[d]
                    if tr>2e4: continue
                    var=-1/min(log(f[d+1])-2*log(f[d])+log(f[d-1]),-1e-9); tr/=KS(8.1*d/v/sqrt(var))
                    if tr>2e4: continue
                    z0=((v-vw)*g[d]/ws[0]+vw*g2[d]/ws[-1])/f[d]; zt=((v-vw)*g[d-ws[0]+1]/ws[0]+vw*g2[d-ws[-1]+1]/ws[-1])/f[d]
                    o.append((v,S,d,max(tr,1),z0,zt,b,vw))
    return np.array(o)
def run(n,ns,n3,Lv,tg,bmax,top,qs):
    x=ce(n,8); W=ns>16; u=dict(st=1593 if W else 1495,T=1920 if n>16 else 1850,P=1308 if W else 1260,k=6640 if n>16 else 6030,tr=2023 if n>16 else 1617,h=2116 if n>16 else 1950 if W else 1902,fx=5.2e6 if W else 4.6e6)
    A=links(Lv,bmax); v,S,d,tr,z0,zt=A[:,:6].T; T=np.array([Tc(x,int(a)) for a in v]); key=S*u['st']+v*205+T*u['T']+np.ceil(n3*v/64)*u['P']+u['k']; lb=z0*n+zt*n3+(v-z0-zt)*ns+4
    best={q:None for q in qs}
    for H in range(61,69):
        F=[]
        for a in range(6,12):
            for k in range(10,42):
                X=cover(H,a,k); z=max(0,ceil(tg-X))
                if z>13 or X>tg+6 or H+a*k+z>512: continue
                F.append((k*(n3+a*n),k*a+min(Tc(x,2*j)+Tc(x,2*(k-j)) for j in range(1,k)),k*2**a*(2*u['h']+u['P']*n3/64)+2**z*2936,(a,k,z)))
        for L in range(6,20):
            m=L-(top>0); q,r=divmod(H-top,m); K=(m-r)*2**q+r*2**(q+1)+(top>0)
            for fb,fc,fm,fn in F:
                by=60+fb+L*lb+(H-top)*n; ca=3+fc+L*(d+T)+H; cy=(K*key+L*(tr*u['tr']+5e4)+fm+76*by+u['fx'])/1e6
                for qq in qs:
                    o,B,C,M=qq; ok=(by<=B)&(ca<=C)&(cy<=M)
                    if ok.any():
                        val=np.where(ok,{'b':by+1e-3*ca,'c':ca+1e-5*by,'m':cy}[o],1e18); i=val.argmin()
                        if best[qq] is None or val[i]<best[qq][0]: best[qq]=(val[i],'B %d calls %d M %d | L%d H%d h%d+%d v%d d%d tr%d w2^%d vw %d z0 %.1f F%s'%(by[i],ca[i],cy[i],L,H,q,r,v[i],d[i],tr[i],A[i,6],A[i,7],z0[i],fn))
    for qq in qs: print((n,ns,n3,Lv,tg,bmax,top),qq,best[qq] and best[qq][1],flush=True)
if __name__=='__main__':
    a=sys.argv; I=1e9
    run(int(a[1]),int(a[2]),int(a[3]),int(a[4]),float(a[5]),int(a[6]),int(a[7]),[('b',I,1663,333),('b',I,1500,333),('b',I,1290,333),('b',I,1348,255),('m',29436,1663,I),('m',I,1290,I),('m',I,1500,I),('c',29436,I,333),('m',I,850,I),('b',I,I,170),('b',I,3000,333),('b',I,3000,250),('b',I,3000,120),('m',I,3000,I),('m',22000,1350,I),('m',17000,1663,I)])
