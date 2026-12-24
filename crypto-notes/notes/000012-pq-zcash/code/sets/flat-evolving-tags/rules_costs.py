# numbers and exhaustive checks of the integer lemmas (ideal hashes, one chain, one note)
import re
from math import log2,log,ceil,floor,exp
def mk(E,L,K): return (lambda t:K+t//E),(lambda t:K+max(0,t-L)//E)
def model(E,L,g,K,kinds,NE,mut=''):
    e,U=mk(E,L,K); T=NE*E; ref=live=0
    def walk(Z,u,sp):   # catch-up chain through the archive tree at frontier u, best pointer
        while True:
            n=Z
            if 'u' in kinds:
                for y in range(u+(mut=='open')):
                    if 2*y<=Z+2*(mut=='gap') and not(sp and sp[0]==y and y<u): n=max(n,2*y+2)
            if 'p' in kinds:
                for i in range((u+(mut=='pearly'))//2):
                    if 4*i-1<=Z+(mut=='pgap') and not(sp and sp[1]//2==i and (2*i+1<u or sp[0]<u)): n=max(n,4*i+3+(mut=='pend'))
            if n==Z: return Z
            Z=n
    def slot(Z0,h,t,sp):
        Z=walk(Z0+(2 if mut=='start' else 0),U(t-1),sp)
        for y in range(U(h)-K,U(h)):
            if 2*y<=Z and not(sp and sp[0]==y): Z=max(Z,2*y+2)
        return Z
    def run(b,first):   # first=(t1,h1) or None ; returns the first spend (or None) and the accepted slots (t, h, pointer)
        sp=(e(first[0]),U(first[1])+1) if first else None
        src={};best=2*e(b);acc=[]
        for t in range(b,T):
            nb=best
            for h in range(0,t-1,g):
                if h<b or e(t)>U(h)+1+(mut=='late'): continue
                Z=slot(src[h],h,t,sp); nb=max(nb,Z)
                acc.append((t,h,Z))
            best=nb; src[t]=best
        return sp,acc
    for b in range(0,2*E+1):
        _,acc=run(b,None)
        for t in range(b+g+1,T):   # completeness from the root, latest anchor
            h=(t-2)//g*g; assert h>=b and U(h)<=e(t)<=U(h)+1
            if slot(2*e(b),h,h+1,None)<2*U(h): return 'DEAD',b,t
            live+=1
        for (t1,h1,Z1) in acc:
            if Z1<2*U(h1) or t1>4*E: continue
            sp,a2=run(b,(t1,h1))
            for (t,h,Z) in a2:
                if t<t1: continue
                ref+=1; f=U(h)
                probe=range(e(t) if mut=='noback' else f,min(e(t),f+1)+1)
                if Z>=2*f-2*(mut=='short') and not(sp[0] in probe and sp[0]<=sp[1]): return 'DOUBLE',b,(t1,h1),(t,h)
    return 'safe',ref,live
for E,L,g in((3,1,1),(4,0,1),(4,1,2),(5,2,2),(6,2,2)):
  for K in(1,2,3,4):
    for k in('u','p','up'): print(E,L,g,K,k,model(E,L,g,K,k,9))
for m,k in(('open','u'),('gap','u'),('start','u'),('late','u'),('noback','u'),('short','u'),('pearly','p'),('pgap','p'),('pend','p'),('start','p')): print('mutation',m,k,model(4,1,1,2,k,9,m))
# clock, at E=4096, L=1024, g=8, a=8, K=3, phi=128
E,L,g,a,K,phi=4096,1024,8,8,3,128; e,U=mk(E,L,K); st=lambda y:(y-K)*E
G=[];F=[]
for h in range(L,L+3*E,g):
    x=U(h)+1; hp=st(x+1)+L; assert U(hp)>x>=U(hp-g) and hp%g==0; G.append(hp-h);F.append(st(x+1)-h)
print('gap',min(G)/E,max(G)/E,'life',min(F)/E,max(F)/E)
an=lambda v:max(0,v-a)//g*g; day=E*75/86400
W=[st(e(v)+2)+L+a-v for v in range(2*E,4*E)];print('restore wait epochs',min(W)/E,max(W)/E,'days',min(W)/E*day,max(W)/E*day,'epoch days',day)
for d in(0,128,L+a): assert all(U(an(v+d))<=e(v) for v in range(3*E))
for z in range(40):
  for f in range(3,40):
    if z<2*(f-K):
      i0=(z+1)//4;i1=min(i for i in range(99) if 4*i+3>=2*(f-K)); assert i0<=i1 and 2*i1+1<f and i1-i0+1<=(2*(f-K)-z+2)/4+1
# Sizes and costs. Proof sizes and verifier calls are read from circuits/prove.out, and the rate of building tiles from ../routed-nullifiers/native/tile_build.out.
# 1317 is the calls of a part beside its slots, and rn the calls of a two-input part with routed nullifiers, counted as in Section 8.1.
SORT=1e6*float(re.search(r'256-bit.* ([\d.]+) M keys/s',open('../routed-nullifiers/native/tile_build.out').read())[1])
R={m[0]:(int(m[1]),int(m[3]),int(m[2])/1e3) for m in re.findall(r'^(\S+): calls (\d+).* (\d+) bytes.*verifier calls (\d+)',open('circuits/prove.out').read(),re.M)}
M=sorted(v for k,v in R.items() if k.startswith('catchup'))   # rows (calls, verifier calls, kB)
def ip(c,j):   # linear between measured catch-up proofs, and along the line through the first and last beyond them
    for p,q in list(zip(M,M[1:]))+[(M[0],M[-1])]:
        if p[0]<=c<=q[0] or (p,q)==(M[0],M[-1]): return (p if c<=q[0] else q)[j]+(q[j]-p[j])*(c-(p if c<=q[0] else q)[0])/(q[0]-p[0])
yr=365.25*86400/(75*E);print('epochs a year',yr,'checkpoints',yr/K)
for nm,nb,cap,D,inc,gmax,pmax,rn in(('small',15000,2**14,16,30,8,7,1781),('large',7.5e6,2**23,22,36,6,5,1863)):
    base=R['slot,1308,%d,%d'%(inc,D)]; n=nb*E; assert cap*E<2*3**D and 3*cap*E<2*3**(D+1) and n>2*3**(D-1)
    s=7+4+3+1+1+inc+K*(1+D); gu=27*(1+D)+14+13+10; gp=27*(2+D)+27+13+10
    print(nm,'n',n,'slot',s,'one-call keys',s-4,'part',1317+2*s,'group',gu,gu/27,gp,gp/54,'year',7+4*gu,7+5*gu,7+2*gp,7+3*gp,'one call a tag: slot',s+3,'group',gu+13,(gu+13)/27)
    print(' window GB',32*nb*(2*E+phi)/1e9,'cap',32*cap*(2*E+phi)/1e9,'pair',32*nb*(4*E+phi)/1e9,'archive TB/y',32*n*yr/1e12)
    l=round(log2(n/64)); q=32*n/2**l+128*D; lp=l+1; qp=32*2*n/2**lp+128*(D+1)
    print(' prefix',l,'keys',n/2**l,'KB',q/1e3,'year MB',q*yr/1e6,qp*yr/2e6,'per tx KB',6*q/1e3,'q/s',nb/75*3,'MB/s',nb/75*3*q/1e6,'LR at 64 keys, 1 min',1/(1-exp(-64/5120)),'15 min',1/(1-exp(-15*64/5120)))
    print(' label bound bits per signed version',log2(102*n*128/(51*qp*8)),'pair prefix',lp,'unit',2*l,'sort core-s',n/SORT,'years at 1023 leaves',1023*27*gmax/yr, '50y leaves',ceil((50*yr+26)/27/gmax))
    # assumed age distribution: log-uniform 4 h .. 2.5 y, 75% of slots real, no checkpoints
    for nmx,gc,per,gm in(('unit',gu,27,gmax),('pair',gp,54,pmax)):
      N=400000;lo,hi=log(192),log(2.5*yr*E);st_=lv=ca=vc=kb=0
      for j in range(N):
        age=exp(lo+(hi-lo)*(j+.5)/N);t=300*E+(j*2654435761)%(54*E);f=U(t-12);z=e(int(t-age))
        if z<f-K:
            if per==27: A,B=z//27,(f-K-1)//27
            else: A,B=((2*z+1)//4)//27,(-(-(2*(f-K)-3)//4))//27
            gs=B-A+1;k=ceil(gs/gm);st_+=1;lv+=k;ca+=7*k+gs*gc
            for w in [gm]*(k-1)+[gs-gm*(k-1)]: vc+=ip(7+w*gc,1);kb+=ip(7+w*gc,2)
      print(' ',nmx,'stale',st_/N,'leaves/tx',1.5*lv/N,'calls/tx',1.5*ca/N,'saved',rn-1317-2*s,'bytes/slot',64+.75*37*lv/N,'verifier calls +%',150*vc/N/base[1],'proof bytes +%',150*kb/N/base[2])
