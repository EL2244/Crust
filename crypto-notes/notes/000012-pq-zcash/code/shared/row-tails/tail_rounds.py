#!/usr/bin/env python3
# tail_rounds.py < shapes : the error bound of every round of a tail, in exact arithmetic, printed in bits and rounded down.
# The steps' bounds are Theorems H and L of folded-row-per-level.md and Theorem 1 of
# reed-solomon-polynomial-multipliers.md, all in notes/short-proofs. A row fold is shown under up to four bounds:
#   closed  Johnson radius, the closed form in Theorem 5.12 of Dao, Kominers and Thaler (ePrint 2026/2056)
#   seven   Johnson radius, the exponent-7 bound in Theorem 9.2 of Bordage, Chiesa, Guan and Manzur (ePrint 2025/2051)
#   own     Johnson radius, Lemma 5 of folded-tower-openings.md
#   cube    the cube-root bound, Lemma 4(i) of self-verifying-proof-coding.md
# These are different guarantees for the same fold. The round errors use closed, or cube for a shape marked 3:.
# line: NAME [CAP=][3:]b,R,1,zk,salt,1,k,(kappa,d,t,g)x2[/last level][~strata][!group bits]^256%k_0,lg mu[,lg mu] ; 3: cube-root folds
import sys
from math import comb as C, isqrt, log2
from fractions import Fraction as Fr
q=1<<192; Q=1<<64; q0=q>>1; TAU,E=5,4; T=132
def bits(x):
    x=Fr(x); a,b=x.numerator,x.denominator; s=a.bit_length()-b.bit_length(); y=Fr(a,b<<s) if s>=0 else Fr(a<<-s,b); return int(100*(-s-log2(float(y))))/100
J=lambda n,a,d:n*(a-d+1)//(a*a-n*(d-1)) if a*a>n*(d-1) else None   # sets of a points, fewer than d common
def top(n,t,g,u):   # largest A with u 2^-g ((A-1)/n)^t <= 2^-132 (1 - 2^-20)
    lo,hi=1,n
    while lo<hi:
        m=(lo+hi+1)//2
        if u*((m-1)**t<<T+20)<=(n**t<<g)*((1<<20)-1): lo=m
        else: hi=m-1
    return lo
def folds(n,k,a):
    D=k-1; r={}; m=next(m for m in range(3,9999) if 4*m*m*a*a>=(2*m+1)**2*n*D); r['closed']=Fr((2*m+1)**3*n*n,3*D)
    m=next(m for m in range(3,9999) if 4*m*m*a*a>=(2*m+1)**2*n*k); r['seven']=Fr((2*m+1)**7*n*n*(isqrt(n**3//k**3)+1),384)
    b=None
    for m in range(1,400):
        for d1 in range((m*a-1)//D,max(0,(m*a-1)//D-4),-1):
            s0=sum(m*a-D*i for i in range(d1+1))-n*m*(m+1)//2
            if s0<=0: continue
            s1=sum((m*a-D*i)*i for i in range(d1+1))-n*sum((m-i)*i for i in range(m)); d2=max(d1,m-1,s1//s0)
            N=2*d1*d2+Fr(d1*(1+4*D*d2)*(n-D),a-D)+d1*(1+n-a); b=N if b is None else min(b,N)
        if b and m>8 and N>4*b: break
    r['own']=b
    if a**3>D*n*n: r['cube']=(n+1)/(Fr(a,n)**3-Fr(D,n))
    return r
for ln in sys.stdin if __name__=='__main__' else []:
    name,s=ln.split(); s=s.split('=')[-1]
    if '%' not in s: continue
    z=s.split(':')[-1] if s[:2]=='3:' else s; z,row=z.split('%'); row=list(map(int,row.split(','))); z,*ge=z.split('^')[0].split('!'); z,*mp=z.split('~'); z,*pin=z.split('/')
    a=list(map(int,z.split(','))); lv=[a[7:11],a[11:15]]; ns=list(map(int,mp[0].split(','))) if mp else [v[2] for v in lv]; pin=list(map(int,pin[0].split(','))) if pin else None; k1=a[6]; least=999; print(name,s)
    def out(nm,x):
        global least; b=bits(x); least=min(least,b); return '%s %.2f'%(nm,b)
    for l,(ka,d,t,g) in enumerate(lv):
        n=ns[l]<<d; G=ns[l]>>int(ge[0].split(',')[l]) if ge else 1 if mp else t; u=Fr(Q+n,Q)**t if mp and not ge else Fr(1)   # groups; one tree
        for i in range(G): x=(i+1)*t//G-i*t//G; u*=Fr(G*x,t)**x
        A=top(n,t,g,u); o=[]
        if l+1<len(row):
            k=row[0] if l==0 else k1; mu=1<<row[l+1]; N=k1<<lv[1][0] if l==0 else k+3*mu+E-1; assert N>=k+3*mu+E-1 and k%mu==0
            j=next(j for j in range(E,999) if C(n,E)*q<=C(j+1,E)*Q**E); a0=A-j; assert A>=max(N,k+2*j); L0,L1,L2=J(n,a0,k),J(n,A,N),J(n,a0,N+1); ep=Fr(7,1<<136); F=folds(n,k,a0)
            chi=Fr(N+3*(3*mu+E),q0)**TAU*((q*L2)**2+(L1/ep)**4/ep); zz=2*ep+Fr(3*TAU+N//mu+8,q0)
            src='cube' if s[:2]=='3:' else 'closed'
            o=['k %d N %d A %d j1 %d lists %d %d %d;'%(k,N,A,j,L0,L1,L2),out('last fold + chi',chi+(F[src]+2*L0)/q),'(folds '+', '.join('%s %.1f'%(x,bits(y/q)) for x,y in F.items())+')',out('zeta,Z',zz)]
            o+=[out('ring, W0',Fr(L0*(2**max(31,3*(a[0]-5)*(ka==7))+2**13),q))] if l==0 else [out('sample',Fr(L0*L0*(k1<<ka),2*q)),out('merge',Fr(L0*(lv[0][2]+7),q))]
        elif len(pin)==3:
            rho,A1,mm=pin; r=rho-1; assert A1>=k1+3*r and max(A1,k1+(3<<mm)-1+r)<=A; o=['k %d A %d;'%(k1,A1),out('seeds',Fr(1<<ka,Q)**rho*C(n,k1+2*r+1)/C(A1-r-1,k1+r))]
        else:
            el,A1,mm,_=pin; assert A1<=A; de=3<<mm; dd=k1+de-1; b=lambda v:Fr(C(n,dd+v),C(A1-v,dd)); ep=Fr(1,3<<132); rho=next(v for v in range(1,A1-dd+1) if b(v)<=ep*Q**v); r=rho-1
            o=['k %d A %d r %d;'%(k1,A1,r),out('samples',Fr(dd+de+2*r+(1<<ka),q)**el*(sum(map(b,range(1,rho+1)))*Q/(Q-1)/ep)**2),out('zeta,gamma',b(rho)/Q**rho+ep+Fr((k1>>mm)+2*(r+de),q-Q*Q))]; A=A1
        print('  n',n,*o,out('points',u*Fr(A-1,n)**t/2**g))
    print('  least',least)
