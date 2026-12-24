# Bit-security level of the masked merge tree: binary search on log2 of the adversary's time T such that the summed error stays below a target,
# with a max over node patterns by knapsack on a grid of slot sizes.
# 'bridged' rows read the ideal oracles as one hash function, at four times the work.
import math,sys,numpy as np
from multiprocessing import Pool
q=2.0**128
def So(p):
    s=p*32//33+2
    while s+-(-s//32)>p: s-=1
    return s
def read(al,k1,k2,A,B):
    # min A*zeta+B*n  s.t. sum .84 w_j/(nu_j-3)<=al ; vectorised over al,A,B
    k=(k1,k2,k1*k2); best=np.full(al.shape,np.inf)
    for r1 in (2,4,8,16):
     for r2 in (2,3,4,8):
      for r3 in (1.3,1.5,1.75,2,2.5,3,4):
        l=[int(k[0]*r1),int(k[1]*r2),int(k[2]*r3)]; w=[l[j]/(l[j]-k[j]+1) for j in range(3)]
        for s1 in (.02,.04,.08,.14,.22,.3):
         for s2 in (.06,.1,.16,.24,.32):
            sh=(s1,s2,1-s1-s2); n=0;z=0
            for j in range(3):
                nu=np.maximum(6,np.ceil(.84*w[j]/(sh[j]*al))+3); n=n+l[j]*nu; z=z+w[j]*nu*nu/(2*q)
            best=np.minimum(best,A*z+B*n)
    return best
E4=(143.8,126.4,119.7,118.4,119.0,124.4,114.3,115.5); B4=(10,20,14,14,14,9,18,17)
E1=(152.5,126.4,119.7,118.4,115.7,112.3); B1=(10,19,14,14,17,20)
EG=(119.5,125,119.7,120.7,115.6,116,111.5)
def grid(S):
    g=set(range(9,min(S,70)+1)); x=70.
    while x<S: g.add(int(x)); x*=1.25
    for c in (128,512,2048,8192,16384,32768):
        for u in range(0,4):
            for dv in (1,2,3,4):
                for o in (0,8,9,16,17,18,24,25,26,27):
                    y=(c-o)//dv
                    for yy in (y,y-(y%33)):
                        if 9<=yy<=S: g.add(yy)
    return np.array(sorted(g))
GR=grid(32768); SO=np.array([So(int(p)) for p in GR])
def best4(ps,cs,cap,slots=4):
    # max sum of costs over <=4 slots with sum<=cap ; prefix-max trick
    m=ps<=cap; p=np.concatenate(([0],ps[m])); c=np.concatenate(([0],cs[m]))
    if slots==1: return c.max(),None
    P=p[:,None]+p[None,:]; C=c[:,None]+c[None,:]; ok=P<=cap; P=P[ok];C=C[ok]
    o=np.argsort(P);P=P[o];C=C[o];M=np.maximum.accumulate(C)
    idx=np.searchsorted(P,cap-P,side='right')-1
    t=C+M[idx]; i=t.argmax(); return t[i],int(P[i])
def eps(lT,lev,a0,e,cfg):
    T=2.0**lT; TF=cfg['TF']; f=lambda x:2.0**min(x,lev)/math.sqrt(2)/TF
    W,Ws,Wd=f(255.5),f(248),f(240); Wn=2.0**127/cfg.get('TN',TF)
    v=6593+2*e; wh=1+v/(e+1); L=65536; ch={'s':2.0**-133}
    for i in range(7): ch['g%d'%(i+1)]=2.0**-(20 if i==6 else 18)*8*(2.0**-EG[i]+T/Wd+(i==0)*wh*L*T/W+(i==6)*(v+1)*T/Ws)
    for i,x in enumerate((133.2,125.4,125.8)): ch['a%d'%(i+1)]=2.0**-x+T/Wd+(i==0)*1024*T/W+(i==2)*T/Ws
    Xc=1/Ws+1/Wd+8/Wd+42*wh/W+v/Ws+4/Wd+39/W
    ex=cfg['plus']
    ps=np.concatenate(([8],GR)); Psi=np.concatenate(([0],a0*SO)); w=1+a0*ps; al=w/(1+Psi)-1
    X=np.concatenate(([Xc],(4+Psi[1:])*(43+ex)/W))
    c2=read(al,64,13*36,1+Psi,T*X)+w*(2.0**-126.4+T/W)
    wb=wh
    for nm,d,SM,x2,xo in cfg['cls']:
        La=2**d; sw=4*La+a0*SM; wb=max(wb,1+a0*SM)
        for i in range(8):
            if i==1: ch[nm+'.2']=2.0**-(20+x2)*La*best4(ps,c2,SM//La)[0]
            else: ch[nm+'.%d'%(i+1)]=2.0**-(B4[i]+xo)*sw*(2.0**-E4[i]+T/W+(i==0)*(L*T/W+ex*T*2.0**-256))
    for nm,SM,x in cfg['one']:
        for i in range(6):
            ch[nm+'.%d'%(i+1)]=2.0**-(B1[i]+x)*(best4(ps,c2,SM,1)[0] if i==1 else (1+a0*SM)*(2.0**-E1[i]+T/W+(i==0)*L*T/W))
    if cfg.get('cap'):
        D,N,ec,bb=cfg['cap']; wk=1+2*D*a0*2**15; vc=6593+2*ec; wc=1+vc/(ec+1)
        er=[2.0**-119.5,3/q+2.0**-119]+[486/q]*5+[487/q]+[486/q]*2+[2.0**-x for x in (125,119.7,120.7,115.6,116)]+[(9492/65536)**44*(1+2**-10)]
        for i in range(16):
            ch['c%d'%(i+1)]=2.0**-bb[i]*(wk*(er[i]+T/W+(i==0)*wc*L*T/W)+(i==15)*T*(vc*(44*(4+a0*2**15)+12*(N+1)+3*wk)/W+(vc+1)/Ws))
        wb=max(wb,wk*wc)
    k=max(ch,key=ch.get)
    return 4.25*T*T*2.0**-256+2.0**46*T*((5 if ex else 2)*wb/W+2/Wd)+2*T/Ws+T*ch[k]+T/Wn+cfg.get('br',0),k,ch
def bits(t,lev,a,e,cfg,lo,hi):
    for _ in range(9):
        m=(lo+hi)/2
        if eps(m,lev,2.0**-a,e,cfg)[0]<=t: lo=m
        else: hi=m
    return lo,eps(lo,lev,2.0**-a,e,cfg)[1],a,e
dcls=[('d%d'%d,d,2**15,x,y) for d,x,y in ((0,2,2),(2,3,2),(4,4,3),(6,6,3),(8,8,4))]
bb=[19]+[18]*9+[13,18,17,21,21,16]
C={'base':dict(TF=1,plus=0,cls=[('n',0,2**14,0,0)],one=[('o',2**14,0)]),
 'large-cap':dict(TF=2,plus=1,cls=dcls,one=[('o',8,0)],cap=(8,1024,1400,bb)),
 'large-cap-bridged':dict(TF=8,plus=1,cls=dcls,one=[('o',8,0)],cap=(8,1024,1400,bb),br=2.0**-69),
 'large-cap-with-base-nodes':dict(TF=2,plus=1,cls=dcls+[('n',0,2**14,0,0)],one=[('o',2**14,0)],cap=(8,1024,1400,bb))}
C['large-cap-two-unit-trials']=dict(C['large-cap'],TF=3,TN=1);C['large-cap-timed']=dict(C['large-cap'],TF=1.125,TN=1)
LEVELS=((240,.5,(5.25,5.5,5.75,6,6.25,6.5,6.75),(350,),107),(240,2.0**-20,(5.5,5.75,6,6.25,6.5,7),(350,),98),(999,.5,(1.5,2,2.5,3,3.5,4),(30,),112),(999,2.0**-20,(5.5,6,6.5,7,7.5,8),(30,),100))
def run(job):
    nm,(lev,t,As,Es,lo)=job
    r=max(bits(t,lev,a,e,C[nm],lo,lo+7) for a in As for e in Es)
    return nm,lev,t,round(r[0],2),r[1:]
if __name__=='__main__':
    names=sys.argv[1:] or list(C)
    jobs=[(nm,L) for nm in names for L in LEVELS]
    with Pool() as pool:
        for res in pool.imap(run,jobs): print(*res,flush=True)
