# Byte sizes of the small-form masked-merge proofs (full-switch and one-side-round cap forms, with or
# without a one-slot node above the cap) against the base merged form, and a fit check of balanced tree levels.
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/logged-design')); from block_bytes import *
# form 'sw': the full switch (15 digests); form 's1': one side round (8 digests); shr: one-slot node above the cap; ka: number of block sums.
# The constants in model() are assumed inputs. cap() shifts its hash calls so that the full switch at 44 columns has those of the prototype (cap_size.py).
sm=lambda f,n,w:np.mean([f(m)/m for m in range(max(2,n-w),n+w+1)])
from cap_size import cap_size
def model(n,form,J,N,t,ka=1):
    E=2*(n+N)+(5+16*ka)*N; nd=54+(12 if ka==8 else 0)
    if form=='sw':
        D=ceil((2*n+2*N+4)**.5); D0=ceil((4*N+2)**.5); words=1890+126+4*(D-1)+4*(D0-1)
        r=(n+N)/4+(n+N)*(1 if J>128 else .5)+N*(1 if J>128 else 1/3)+nd*N+8.25*n; dg=15
    else:
        words=2*(4*N+10); r=(n+N)*(ceil((4*N+5)/448)+.5)+(nd+(25 if ka==8 else 11))*N+25*n; dg=8
    r+=words*128/1600+E/34+8030
    g=r/64; kb=92.9+.0842*g*t/40+(t-40)*.81+words*.016+E/1e3
    calls=t*ceil((144+2*g)/136)+902+(t-40)*10+g/33+words*16/136+E/136
    return r,kb,calls,dg,E
def cap(n,form,J,N,t,ka=1):
    r,kb,calls,dg,E=model(n,form,J,N,t,ka)
    return r,kb,calls+cap_size(n,N)[2]-model(n,'sw',J,N,44)[2],dg,E

def kept(n,mu,form,shr,shape,t,ka):
    T,nd,nb=tree(n,mu); nn,N=shape; r,kb,c,dg,E=cap(nn,form,nb,N,t,ka)
    stub=64*dg+2*(dg+1)+245+(32 if form=='sw' else 16)+12+n
    if shr: z=lambda p:size(953+ceil((E+200)/136)+n*(12+2*p),[0,0,0,0,1,0,0,0]); stub+=16+385+N1+3
    else: z=lambda p:size(c+n*(12+2*p),[0,0,0,0,0,1,0,0])
    return stub+544*nb+3+(1-PI)*z(0)+PI*z(1)
SH=[(32,32),(150,111),(384,256),(1024,680)]
sh=lambda n:next(s for s in SH if s[0]>=n)
for n,w in((5,1),(16,3),(30,2),(75,12),(140,10),(300,40),(910,90)):
    for mu in ('all',30,16,10):
        if mu!='all' and mu>=n: continue
        b=sm(lambda m:merged(m,S['N'],mu),n,w); o=[]
        for ka in(1,8):
          for form,shr in (('sw',0),('sw',1),('s1',0),('s1',1)):
            if (form=='s1' and n>150) or (shr and n>384): continue
            o.append((ka,form,shr,float(round(sm(lambda m:kept(m,mu,form,shr,sh(m),44 if n>384 else 42,ka),n,w)-b,1))))
        print(n,mu,'base',int(round(847+b)),'J',tree(n,mu)[2],o,flush=True)
for s in SH:
    for f in('sw','s1'): print(s,f,[[round(x) for x in cap(s[0],f,100,s[1],44 if s[0]>384 else 42,ka)] for ka in(1,8)])

t_=lambda m:44 if m>384 else 42
def best(m,mu,ka=1,t=None):
    nsub=1 if mu=='all' else ceil(m/mu)
    o=[]
    for f,s in (('sw',0),('sw',1),('s1',0),('s1',1)):
        if (f=='s1' and (m>150 or nsub>4)) or (s and m>384): continue
        o.append((kept(m,mu,f,s,sh(m),t or t_(m),ka)-merged(m,S['N'],mu))/m)
    return o
print('point values, one merger: n base [sw,sw+shr,s1,s1+shr] eight-best')
for n in (2,5,9,13,16,19,30,32,33,36,40,50,63,70,74,75,76,80,87,100,140,150,151,160,200,300,384,385,400,500,910,1024):
    print(n,int(round(847+merged(n,S['N'],'all')/n)),[float(round(x,1)) for x in best(n,'all')],float(round(min(best(n,'all',8)),1)),'t48',[float(round(x,1)) for x in best(n,'all',1,48)])
for a,b in ((13,19),(28,32),(33,40),(33,45),(63,87),(151,170),(385,420)):
    v=[min(best(m,'all')) for m in range(a,b+1)]; e=[min(best(m,'all',8)) for m in range(a,b+1)]
    print(a,b,'mean',float(round(np.mean(v),1)),'min',float(round(min(v),1)),'max',float(round(max(v),1)),'eight',float(round(np.mean(e),1)),float(round(max(e),1)))
for n in (16,75):
    E=cap(sh(n)[0],'s1',4,sh(n)[1],42)[4]; s=953+ceil((E+200)/136)+12*n; print(n,'sites',s,'entry',ent(s)[0],'base',ent(953+11*n)[0])
print([e[0] for e in ENT if 1000<e[0]<3200])
for n,w in((16,3),(30,2),(75,12),(140,10),(300,40),(910,90)):
    b=sm(lambda m:merged(m,S['N'],'all'),n,w)
    print(n,'t48 means',[(f,s,float(round(sm(lambda m:kept(m,'all',f,s,sh(m),48,1),n,w)-b,1))) for f,s in (('sw',0),('s1',0)) if f=='sw' or n<=150])
for s in SH:
    for f in('sw','s1'): print(s,f,[[round(x) for x in cap(s[0],f,100,s[1],t,ka)[:3]] for ka in(1,8) for t in (42,44,48)])
# fit check: balanced tree levels, one pattern per tuple
up=lambda w:w-(-w//32)
def lvl(T,top):  # T list of (size,ht); balanced levels; returns S0,ht,tuples,rows
    tu=r=0
    while True:
        k=ceil(len(T)/4); per=ceil(len(T)/k); T=sorted(T,reverse=True)
        pat=[T[c*k][0] for c in range(per) if c*k<len(T)]
        S_=sum(pat); ht=max(h for _,h in T)+1; tu+=ceil(k/256); r+=k
        if k==1: return S_,ht,tu,r
        T=[(up(S_),ht)]*k
for lo,hi,Sm,hm,N in ((5,32,2**11,5,32),(33,150,2**11,5,111),(151,384,2**12,6,256),(385,1024,2**15,8,680)):
  for mu in ('all',30,16,10):
    bad=[];ex=0
    for n in range(lo,hi+1):
        if mu=='all' or mu>=n: S0,h,tu,r=lvl([(8,0)]*n,1)
        else:
            T=[];tu=r=0
            for i in range(0,n,mu):
                a=lvl([(8,0)]*min(mu,n-i),0); T.append((up(a[0]),a[1])); tu+=a[2]; r+=a[3]
            a=lvl(T,1); S0,h=a[0],a[1]; tu+=a[2]; r+=a[3]
        ex=max(ex,tu-tree(n,mu if mu=='all' or mu<n else 'all')[2])
        if S0>Sm or h>hm or r-1>N: bad.append(n)
    print(lo,hi,mu,'unfit',len(bad),bad[:1],bad[-1:],'extra tuples',ex)
