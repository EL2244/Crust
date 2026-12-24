# The flat design's classical bound, for wallet proofs with six rounds of challenges, and the bytes of wallet and block proofs.
# Oracles are ideal. Hash terms take TurboSHAKE's security claim (ePrint 2023/342) in one of three readings:
# L, its collision bound at the birthday level only; P, its stated strength; C, its collision bound at every work level.
from math import log2,ceil,sqrt,exp
from functools import lru_cache
import os,sys
import proof_size as S
sys.path.append(os.path.dirname(os.path.abspath(__file__))+'/../flat-oracles')
from figures import block
k=13312;q=128
def leaf(t,s,be=21):   # n=2, strata of w points, 8|w, 9 nodes
    w=8*(8192//t);l=t*w;A=(l+k+1)//2;assert A>=k+1024 and ceil(t/8)<=62 and 256<w<=512
    m=[17536,2*s*k+5056,2496,10176,30160,28672];mc=ceil((m[0]+64*t+8)/136)+sum(ceil((x+72)/136) for x in m[1:])
    e=[-log2(l/(2.0**(16*s)-1)+8*2.0**-q),q-log2(315),q-log2(155),q-log2(635),q-log2(1664),t*log2(l/(A-1))]
    return dict(l=l,A=A,w=w,e=e,body=sum(m)+24+t*(76+2*s+128*be+576),calls=mc+t*(be+10)+5,lanes=25*(mc+t*(be+1)+5)-12*t+144*t)
claim=lambda lgN,n:2-exp(-2**(2*lgN-n-1))-exp(-2**(2*lgN-513))   # claimed chance of a collision on an n-bit cut
def lgW(n,rd):
    if rd=='L': L=n/2 if n<=504 else {511:255.25,512:255.5}[n];assert claim(L,n)<=.5;return L-.5
    if rd=='P': return n/2-1                                    # stated strength N/p >= 2^(n/2)
    return log2(2/3)-.5*log2(2.0**(511-n)+.5)+256                # from the collision bound N^2(2^-(n+1)+2^-513)
def terms(x,P,rd,c=0):   # x = lg Q, T = 2^c Q
    L=leaf(P['t'],P['s']);T=x+c;b=P['b'];d=8*P['d'];Ws=lgW(P['om'],rd);z=lambda y:2.0**y
    o={'Te':z(T-P['lam']),"G'":2*z(2*T-8*P['nb']),'G':2*z(2*T-8*P['gw'])+(.25*z(2*T-256) if P['gw']==32 else 0),'lk':z(x-256)}
    o['nm']=z(2*T-P['nm']-1) if rd=='C' else z(T-lgW(P['nm'],rd))
    if 'id' in P: o['id']=z(2*T-P['id']-1) if rd=='C' else z(T-lgW(P['id'],rd))   # a short id
    r=[(z(x-b[i]-e),0 if rd=='C' else z(x-b[i]+T-lgW(d,rd)),z(x-b[0]+T-Ws)*(L['l']+1) if i==0 else 0) for i,e in enumerate(L['e'])]
    o['max']=max(sum(y) for y in r);o['sum']=2*z(T-Ws)+(0 if rd=='C' else 6*z(15+T-lgW(d,rd)))
    if rd=='C': o['collisions']=sqrt(sum(z(x-u+38.91+2*T+1-d)*(1+z(d-512)) for u in b))   # caps of four classes sum to 1.875 x 2^38
    return o,r
def bits(P,rd,s0=.5,c=0):
    lo,hi=60,136
    for _ in range(30):
        m=(lo+hi)/2;lo,hi=(lo,m) if sum(terms(m,P,rd,c)[0].values())>s0 else (m,hi)
    return int(lo*100)/100
form=lambda P:28+2*ceil(P['om']/8)+7+(P['nm']+2)//8*(1+2*(1+4607/32768))
# block proof. reg: U half the distance, P cube-root radius, O values and slopes; wd = bytes of a fold coin and of words above level 0
def lev(reg,k_,N,R,cb,lam,nb,wd,l0):
    S.Q=8*wd;o=[]
    for a,gf,w in S.opts(reg,k_,N,R,lam,l0):
        if gf>31: continue
        for gq in range(16,25):
            t=ceil((lam-gq+.01)/-log2(a));s,u=S.sib(t,N)
            o.append((N*S.col(cb)+S.HG*(2**gq+(R+(reg=='O'))*2**gf),u*cb+nb*(s+1)+wd*(w+2*R)+R*(gf//8+1)+4,((R,k_,N,t,gf,gq),)))
    return S.par(o)
near=lambda k_:[31<<j for j in range(5,23) if 2*k_<=31<<j<=32*k_]   # lengths just under a power of two
@lru_cache(None)
def up(reg,m,dep,lam,nb,wd):
    o=[(0,wd*m,())] if m<=4096 else []
    if m<256 or dep==0: return o
    for R in (2,3,4,5):
        k_=-(-m>>R);u=up(reg,k_,dep-1,lam,nb,wd)
        for N in [k_*r for r in (4,6,8,12,16,24,32,64,128,256,512,1024)]+near(k_):
            r=N/k_
            if N>2**25: continue
            if reg=='O' and 24<=k_<=700 and r>=64:
                for gq in (12,16,20):
                    b=S.sp(k_,N,R,gq,lam,nb)
                    if b: o.append((N*S.col(16<<R)+S.HG*2**gq,b[0],(('seed',R,k_,N,b[1]),)))
            o+=[(x[0]+y[0],x[1]+y[1],x[2]+y[2]) for x in lev(reg,k_,N,R,wd<<R,lam,nb,wd,0) for y in u]
        o=S.par(o)
    return o
@lru_cache(None)
def commit(reg,lanes,n,lam,nb,wd):
    o=[]
    for R in (6,7,8,9,10):
        k_=8*ceil(lanes/512)*n*128>>R;u=up(reg,k_,4,lam,nb,wd)
        for N in [int(k_*r) for r in (2,3,4,5,6,7,8.38,10,12,16,24)]+near(k_):
            o+=[(x[0]+y[0],x[1]+y[1],x[2]+y[2]) for x in lev(reg,k_,N,R,4<<R,lam,nb,wd,1) for y in u]
    return S.par(o)
BUILT={1024:[(7,2252800,18874368,110,13,24),(4,140800,2359296,101,10,24),(4,8800,147456,101,6,24),(3,1100,8192,113,4,24)],128:[(7,281600,2359296,114,10,21),(4,17600,294912,104,7,21),(4,1100,18432,105,4,20)]}
MEAS={(n,r):block('base',p,variant=v)['bytes'] for n,p in((1024,910),(128,75)) for r,v in(('U',None),('P','cube-root'),('O','multipliers'))}   # mean bytes of the built proofs
def built(n):
    co=by=0
    for i,(R,k_,N,t,gf,gq) in enumerate(BUILT[n]):
        cb=(16 if i else 4)<<R;s,u=S.sib(t,N);co+=N*S.col(cb)+S.HG*(2**gq+R*2**gf);by+=u*cb+32*(s+1)+32*R+2*R+4
    return co,MEAS[n,'U']-by-16*1100      # model cost of the built levels; measured bytes ahead of the levels
L0=leaf(128,7)['lanes']
def pick(reg,lanes,n,lam,nb,wd,mul):
    co,fr=built(n);x=[y for y in commit(reg,lanes,n,lam,nb,wd) if y[0]<=mul*co*lanes/L0]
    return (fr+x[-1][1],x[-1][0]-co*lanes/L0,x[-1][2]) if x else None
def seal(reg,lanes,n,lam,nb,wd=16,mul=1):   # search at the built coding cost a lane (x mul), scaled so that 116 bits give the measured bytes; 800 B more are assumed for P, O above 128 bits
    x=pick(reg,lanes,n,lam,nb,wd,mul)
    return x and (x[0]*MEAS[n,reg]/pick(reg,L0,n,116,32,16,1)[0]+(800 if reg in'PO' and lam>128 else 0),x[1],x[2])
mk=lambda t,s,b,d,om,nm,gw,nb,lam:dict(t=t,s=s,b=b,d=d,om=om,nm=nm,gw=gw,nb=nb,lam=lam)
B=lambda a,z=20,m=18:[a,m,m,m,m,z]
# sets named by their classical bits in the ideal model; 112 is the set of the flat design's prototype, whose measured proofs (MEAS, bytes) scale the size model; the others price 8 and 16 bits more
SETS={'112':mk(128,7,B(19),52,456,254,32,32,116),'120':mk(140,8,B(19),56,480,254,32,32,124),
 '128':mk(151,8,B(21),61,511,270,64,33,130)}
DIGEST_BYTES_C={'112':46,'120':49,'128':52}   # bytes of a hash digest in each set under reading C
