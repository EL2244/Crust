# Security bits of the masked merge tree on a sample of slot sizes: the largest log2 work T at which the summed
# charge bound stays below 1/2 and 2^-20, for each node-class schedule and cap shape, at 60-byte digests.
import math,sys,os
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../../shared/logged-design')
from read_charges import *
SM=2**15
def eps(lT,cap,a0,e,j,CL,CAPS,ka,TF):
    T=2.0**lT; lv=lambda x:2.0**min(x,cap)/math.sqrt(2)
    W,Ws,Wd,Wn=lv(255.5)/TF,lv(248)/TF,lv(4*60)/TF,2.0**127/(TF if TF>=4 else 1)
    v=6593+2*e; wh=1+v/(e+1); l=65536
    ch={'seal':2.0**-133}
    for i,(x,b) in enumerate(zip((119.5,125,119.7,120.7,115.6,116,111.5),(18,)*6+(20,))):
        ch['g%d'%i]=2.0**-b*8*(2.0**-x+T/Wd+(i==0)*wh*l*T/W+(i==6)*(v+1)*T/Ws)
    for i,x in enumerate((133.24,125.415,125.836)): ch['a%d'%i]=2.0**-x+T/Wd+(i==0)*1024*T/W+(i==2)*T/Ws
    Xc=1/Ws+1/Wd+(8/Wd+42*wh/W+v/Ws)+(4/Wd+39/W)
    k1,k2=64//ka,13*j
    C={8:read(8*a0,k1,k2,1,T*Xc)}
    def cn(p):
        S=So(p); Psi=a0*S; al=(1+a0*p)/(1+Psi)-1
        return read(al,k1,k2,1+Psi,T*(4+Psi)*44/W)
    up=lambda S:S-(-S//32)
    def tight(p): return up(So(p))
    PS=set([9,10,12,16,24,33,34,50,66,67,99,132,200])
    for d in (0,1,2,4,6,8):
        c_=SM>>d
        for x in (c_,c_-8,c_-16,c_-24,c_-33,c_-41,c_-49,c_-66,c_-74,c_-99,c_-198,c_//2,(c_-8)//2,(c_-16)//2,(c_-41)//2,(c_-66)//2,c_//3,(c_-8)//3,(c_-33)//3,c_//4):
            if x>=9: PS.add(tight(x))
    for p in PS: C[p]=cn(p)
    e4=(143.88,126.415,119.70,128-math.log2(5*(4*j+2)),119.075,124.415,114.358,115.52)
    e1=(152.55,126.415,119.70,128-math.log2(5*(4*j+2)),115.788,112.307)
    for d,bs in CL:
      La=2**max(d,0); SMd=2**14 if d<0 else SM; sw=4*La+a0*SMd
      for i,(x,b) in enumerate(zip(e4,bs)):
        if i!=1: ch['n%d.%d'%(d,i)]=2.0**-b*sw*(2.0**-x+T/W+(i==0)*(l*T/W+T*2.0**-256))
        else:
          m=0
          f={p:(1+a0*p)*(2.0**-x+T/W)+C[p] for p in C if p*La<=SMd}; f[0]=0
          two=sorted((p+q_,f[p]+f[q_]) for p in f for q_ in f if p<=q_ and (p+q_)*La<=SMd)
          best=[];mx=0
          for s_,z in two: mx=max(mx,z); best.append(mx)
          import bisect; ks=[s_ for s_,z in two]
          for s_,z in two: m=max(m,La*(z+best[bisect.bisect_right(ks,SMd//La-s_)-1]))
          ch['n%d.1'%d]=2.0**-b*m
    for i,(x,b) in enumerate(zip(e1,(10,21 if ka>1 else 19,14,14,17,20))):
        ch['lone%d'%i]=2.0**-b*((1+8*a0)*(2.0**-x+T/W+(i==0)*l*T/W)+(read(8*a0,64,13*j,1,T*Xc) if i==1 else 0))
    wb=max(1+a0*SM,wh)
    for nm,S0,ht,N,bb,bs,br,last,sh in CAPS:
        Ps=2*ht*a0*S0; X=(44*(4+a0*S0)+12*(N+1)+3*(1+Ps))/W+1/Ws
        er=(119.5,126.4,119.7,120.7,115.6,116,last)
        if not sh:
            ec=1400; wc=1+Ps; vc=6593+2*ec; whc=1+vc/(ec+1)
            for i,(x,b) in enumerate(zip(er,bb)):
                ch[nm+'%d'%i]=2.0**-b*(wc*(2.0**-x+T/W+(i==0)*whc*l*T/W+(i==1)*2.0**-br)+(i==6)*vc*T*X)
            wb=max(wb,wc*whc)
        else:
            ak,as_,kk,b1=sh; wc=(1+ak)*(1+Ps); ws=(1+as_)*wc
            for i,(x,b) in enumerate(zip(er,bb)):
                ch[nm+'%d'%i]=2.0**-b*(wc*(2.0**-x+T/W+(i==0)*l*T/W+(i==1)*2.0**-br)+(read(ak,64,kk,1+Ps,T*X) if i==1 else 0))
            for i,(x,b) in enumerate(zip(e1,b1)):
                ch[nm+'s%d'%i]=2.0**-b*(ws*(2.0**-x+T/W+(i==0)*l*T/W)+(read(as_,64,13*31,wc,T*wc*62/W) if i==1 else 0))
            wb=max(wb,ws)
        ch[nm+'lam']=2.0**-(13 if S0==SM else 10)*wc*(2.0**-125+T/W)
        ch[nm+'side']=2.0**-bs*wc*(2.0**-(119 if S0==SM else 118.2)+T/W)
    k=max(ch,key=ch.get)
    return 4.25*T*T*2.0**-256+2.0**46*T*(6*wb/W+2/Wd)+2*T/Ws+T*ch[k]+T/Wn,k
def bits(t,*a):
    lo,hi=90,122
    for _ in range(13):
        m=(lo+hi)/2
        if eps(m,*a)[0]<=t: lo=m
        else: hi=m
    return lo,eps(lo,*a)[1]
b4=(10,20,14,14,14,9,18,17)
ad=lambda x,y:tuple(b+(y if i==1 else x) for i,b in enumerate(b4))
CLs={'standard':[(0,ad(2,2)),(2,ad(2,3)),(4,ad(3,4)),(6,ad(3,6)),(8,ad(4,8))],'less-grinding':[(0,ad(2,1)),(2,ad(2,3)),(4,ad(2,4)),(6,ad(3,6)),(8,ad(4,7))]}
H=lambda x,y:tuple(b+(y if i==1 else x+(4 if i==0 else 0)) for i,b in enumerate(b4))
z5=((0,2,2),(2,2,3),(4,3,4),(6,3,6),(8,4,8))
CLs['eight-sums']=[(d,H(x,y)) for d,x,y in z5]; CLs['eight-sums-three-bits-less']=[(d,ad(x,y-3)) for d,x,y in z5]
CLs['with-base-nodes']=CLs['standard']+[(-1,b4)]
bz=('c',SM,8,1024,(22,18,18,17,21,21,19),18,119,122.6,None); b18=('c',SM,8,1024,(19,18,18,17,21,21,16),18,119,122.6,None)
s11=('k',2**11,5,128,(14,18,15,14,18,18,17),16,119,117.1,(.3,.3,1001,(12,19,14,14,17,20)))
s12=('m',2**12,6,256,(15,18,16,15,19,19,18),17,119,117.1,(.3,.3,1586,(14,20,16,17,19,22)))
t11=('k',2**11,5,128,(16,20,15,14,18,18,17),16,119,117.1,(.3,.3,1110,(15,21,15,16,18,21)))
t12=('m',2**12,6,256,(17,21,16,15,19,19,18),17,119,117.1,(.3,.3,1800,(16,22,16,17,19,22)))
P={'large':[('c',SM,8,1024,(19,18,18,17,21,21,16),18,119,122.6,None)],'large+small':[b18,s11],'all':[b18,s11,s12],
 'eight-sums-large+small':[bz,t11],'eight-sums-all':[bz,t11,t12]}
ROWS=[('standard','large',1,1.125),('less-grinding','large',1,1.125),('with-base-nodes','large',1,1.125),
 ('standard','large+small',1,1.125),('standard','all',1,1.125),('standard','all',1,4.0),
 ('eight-sums','eight-sums-large+small',8,1.125),('eight-sums','eight-sums-all',8,1.125),('eight-sums','eight-sums-all',8,4.0),
 ('eight-sums-three-bits-less','all',8,1.125),('eight-sums-three-bits-less','all',8,4.0)]
def row(r):
    cn_,cp,ka,TF=r; o=[]
    for cap in (240,999):
        for t in (.5,2.0**-20):
            r=max((bits(t,cap,2.0**-a,e,36,CLs[cn_],P[cp],ka,TF),a) for a in ((5,5.5,6,6.5,7,7.5) if cap==240 else ((1.5,2,2.6,3.3) if t==.5 else (5,6,7,7.5,8,8.5))) for e in ((350,) if cap==240 else (30,)))
            o.append((round(r[0][0],2),r[0][1],r[1]))
    c=P[cp][-1]
    return (cn_,cp,ka,TF,o,'cap tries M',round((sum(2**b for b in c[4])+7*2**17)/1e6,1),'side each',round(2**c[5]/1e6,2),'shrink',round(sum(2**b for b in c[8][3])/1e6,1) if c[8] else 0)
if __name__=='__main__':
    with Pool() as pool:
        for res in pool.imap(row,ROWS): print(*res,flush=True)
