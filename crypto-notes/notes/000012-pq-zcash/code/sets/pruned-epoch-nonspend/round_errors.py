# Round errors of the child's commitment in exact integers, and a search for shapes.
# round_errors.py LR X wF wR : shapes for 4 * 2^LR rows at X bits, with wF, wR ground bits at folds and at the ring switch
from math import log2,ceil,isqrt,sqrt
from functools import lru_cache
from fractions import Fraction as Fr
import sys,os
IL=int(os.getenv('IL',1)) # 1: fold count without the union over row pairs; 0: with it
path=lambda d:2*(d//3)+max(0,d%3-1)
lv=lambda w,t,d:t*(1+ceil((w-12)/8)+path(d))+ceil(t*(2 if d%3 else 1)/2)+ceil(ceil(t/(64//d))/8)
def Cert(n,D,A,m,B,H):return D*B<=m*A and B<=H and m<=H and 3*n*m*(m+1)*(H+1)+n*m+3*D*B*(B+1)*(H+1)+3*m*A*B*(B+1)<6*(B+1)*m*A*(H+1)+D*B*(B+1)*(2*B+1)+n*m**3
def bound(n,D,A,B,H):return (H*((A-D)*2*B+(n-D)*(1+4*D*B))+B*((A-D)*(n-D)+n-D))//(A-D)
def f(n,D,A,m,B):
    al=6*(B+1)*m*A-3*n*m*(m+1)-3*D*B*(B+1)
    if al<=0:return None
    H=max(B,m,(n*m+3*m*A*B*(B+1)-D*B*(B+1)*(2*B+1)-n*m**3)//al);return(bound(n,D,A,B,H),m,B,H)
def cert(n,D,A):
    best=None;e=A/sqrt(n*D)-1;m=max(1,int(.4*(1-sqrt(D/n))**2/e));w=0
    while w<3 and m<400:
        hi=m*A//D;c=f(n,D,A,m,hi)
        if c:
            lo=1;h=hi
            while lo<h:
                md=(lo+h)//2
                if f(n,D,A,m,md):h=md
                else:lo=md+1
            while hi-lo>12:
                a=lo+(hi-lo)//3;b=hi-(hi-lo)//3
                if f(n,D,A,m,a)<f(n,D,A,m,b):hi=b
                else:lo=a
            c=min(f(n,D,A,m,B) for B in range(lo,hi+1))
            if not best or c<best:best=c;w=0
            else:w+=1
        m+=1+m//12
    return best
J=lambda n,D,A:n*(A-D)//(A*A-n*D)
@lru_cache(None)
def least(k,t,d,s,fb,Lmax): # least A: s B + 2 L <= 2^fb, L <= Lmax ; returns query bits without grinding
    n=t<<d;D=k-1;lo=isqrt(n*D)+1;hi=n
    def ok(A):
        L=J(n,D,A)
        if L>Lmax:return 0
        c=cert(n,D,A);return c and (1 if IL else s)*c[0]+2*L<=2**fb
    if n<=k or not ok(n):return None
    while hi-lo>lo//4000:
        md=isqrt(lo*hi)
        if md==lo:md+=1
        if ok(md):hi=md
        else:lo=md
        if hi-lo<=1:break
    return -t*log2((hi-1)/n)
def lims(LR,X,w,wr,l,mp):
    if l==0:return min(2**(161-X+wr),2**(192-X)//(3<<LR+10),65536)
    return min(isqrt(2**(192-X-mp)),65536)
def opts(k,wd,s,X,w,Lm,m,LR,top):
    o=[]
    for d in range(max(LR-4,m-2),min(21,m+top)+1):
        for g in range(4,21):
            lo,hi=4,65
            while lo<hi:
                t=(lo+hi)//2;q=least(k,t,d,s,192-X+w,Lm)
                if q and q+g>=X+.002:hi=t
                else:lo=t+1
            # q may be non monotone when n grows past the fold budget
            if lo<65:o.append((lv(wd,lo,d),(lo<<d)*8*wd,g,lo,d))
    return o
def exact(LR,sh,X,w,wr,pr=1):
    q=2**192;lg=lambda x:log2(x.denominator)-log2(x.numerator);m=LR+5;P=[]
    for i,(fb,t,d,g) in enumerate(sh):
        mp=m;m-=fb;P.append((26<<LR if i==0 else 1<<m,t,d,g,7 if i==0 else fb,m,mp))
    nx=1;r=[];S=[]
    for i in range(len(P))[::-1]:
        k,t,d,g,R,m,mp=P[i];n=t<<d;A=int(n*2**((g-X)/t))+3
        while ((A-1)**t*q+nx*(t+1)*n**t)*2**X>2**g*n**t*q:A-=1
        c=cert(n,k-1,A);L=J(n,k-1,A);assert Cert(n,k-1,A,*c[1:])
        r+=[('q%d'%i,(Fr((A-1)**t,n**t)+Fr(nx*(t+1),q))/2**g),('f%d'%i,Fr(2**(0 if IL else R-1)*c[0]+2*L,q*2**w))]+([('z%d'%i,Fr(L*L*2**mp,q))] if i else [('ring',Fr(L*2**31,q*2**wr)),('p',Fr(L*3*2**(LR+10),q)),('lay',Fr(6*L,q))])
        S.append((m,k,R,128 if i==0 else P[i-1][0]//k,t,d,g,A,L,c[0],c[1:]));nx=L
    if pr:
        print('   ',' '.join('%s %.2f'%(a,lg(b)) for a,b in r[::-1]))
        for s in S[::-1]:print('    Sh',s)
    return min(lg(b) for a,b in r)
def search(LR,X,w,wr,G,bud):
    k0=26<<LR;m0=LR+5;o0=opts(k0,64,64,X,w,lims(LR,X,w,wr,0,0),m0,LR,1);best={}
    f1=f2=4 # folds of levels 1, 2
    k1=1<<m0-f1;o1=opts(k1,3*(k0//k1),2**(f1-1),X,w,lims(LR,X,w,wr,1,m0),m0-f1,LR,5)
    m2=m0-f1-f2;o2=opts(1<<m2,3<<f2,2**(f2-1),X,w,lims(LR,X,w,wr,2,m0-f1),m2,LR,8)
    base=ceil((3*2**m2+1)/8)+505+14*(LR-10)+(wr>0);ex=(w>0)*(7+f1+f2)*2**w+(wr>0)*2**wr # calls outside the levels, counted on the built verifier: 505 at 4,096 rows, 14 more a row bit
    p=[(a[0]+b[0],a[1]+b[1],2**a[2]+2**b[2],a,b) for a in o1 for b in o2]
    for a in o0:
      for c,by,gr,b,e in p:
        if gr+2**a[2]+ex>G:continue
        kb=(a[1]+by)/1024/(4<<LR)
        for B in bud:
            if kb<=B:
                z=(base+a[0]+c,round(kb),gr+2**a[2]+ex,[(0,a[3],a[4],a[2]),(f1,b[3],b[4],b[2]),(f2,e[3],e[4],e[2])])
                if B not in best or z<best[B]:best[B]=z
    return best
if __name__=='__main__':
    LR,X,w,wr=map(int,sys.argv[1:5]);G0=2**20+2**16+2**18
    for G in (G0,G0//2,G0//8):
        b=search(LR,X,w,wr,G,(150,175,200,300));seen=set()
        for B in sorted(b):
            z=b[B];s=';'.join(','.join(map(str,x)) for x in z[3])
            if s in seen:continue
            seen.add(s);print(4<<LR,X,'w',w,wr,'G %.1f'%log2(G),'calls',z[0],'KB/row',z[1],'grind %.1f'%log2(z[2]),s,'%.3f'%exact(LR,z[3],X,w,wr,0))
