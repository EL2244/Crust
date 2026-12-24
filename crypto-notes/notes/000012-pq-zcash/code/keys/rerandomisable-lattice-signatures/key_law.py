# Certificates for the law of re-randomised keys: Psi, the terms of X, p_ok, e_U, chi_0. Balls (arb, natural logs) and exact integer tables;
# the logarithms are upper bounds in bits, p_ok is a lower bound; smax and p/x are plain values.
import numpy as np, functools, math
from flint import arb, ctx
from fractions import Fraction as Fr
from math import comb
ctx.prec=100
A=arb; PI=arb.pi(); L2=A(2).log()
ln=lambda x: A(x).log()
def lnF(f): return A(f.numerator).log()-A(f.denominator).log()
up=lambda x: float(x.upper().mid())+1e-12*abs(float(x.mid()))
def S(v):
    v=[x for x in v if x is not None]
    if not v: return None
    m=max(v,key=up); return m+sum(((x-m).exp() for x in v),A(0)).log()
mn=lambda v: min((x for x in v if x is not None),key=up)
C=functools.cache(lambda a,b: ln(comb(a,b)))
bits=lambda x: None if x is None else math.ceil(up(x/L2)*10)/10
q,k,l,N,D,n=8380417,6,10,384,512,256;LQ=ln(q);Vn=((n*PI.log()/2-A(n//2+1).lgamma())/n).exp();v2=lambda M:(M&-M).bit_length()-1
# Psi: the one-slot term, by signs given magnitudes
# phi(x) = mean over odd m < D of |cos(pi m x / q)|, upper bounds at scale 2^30 on all residues; cos(pi y/q) for y mod 2q: |cos(pi y/q)| = |cos(2 pi (y/2 mod q)/q)|
rd=lambda x:int((x*2**30+A(1)/2).mid().floor().unique_fmpz())
a=[2*PI*(i*4096)/q for i in range(q//4096+1)];b=[2*PI*i/q for i in range(4096)]
C1,S1,C2,S2=(np.array([rd(f(x)) for x in t],dtype=np.int64) for t,f in((a,A.cos),(a,A.sin),(b,A.cos),(b,A.sin)))
X=np.arange(q,dtype=np.int64);ct=((np.abs(C1[X>>12]*C2[X&4095]-S1[X>>12]*S2[X&4095])+2**31+2**12>>40)+1).astype(np.int32)   # scale 2^20, upper
H=np.arange((q+1)//2,dtype=np.int64);acc=np.zeros(len(H),dtype=np.int64);cur=H.copy();st=2*H%q
for m in range(D//2):
    acc+=ct[cur];cur+=st;cur-=q*(cur>=q)
# acc[y] = sum over odd m of |cos(2 pi m y/q)|; characters: x = 2y runs over the same orbits
T=4096;idx=np.minimum(acc*T//(2**20*(D//2))+1,T);lt=np.array([0]+[int(((A(i)/T).log()*2**30).upper().ceil().unique_fmpz()) if i<T else 0 for i in range(1,T+1)],dtype=np.int64)
from sympy import primitive_root
g=primitive_root(q);ze=pow(g,(q-1)//512,q);Pw=np.array([pow(ze,i,q) for i in range(n)],dtype=np.int64);O=np.ones((q-1)//512,dtype=np.int64)
for i in range(1,len(O)):O[i]=O[i-1]*g%q
Y=np.outer(O,Pw)%q;Y=np.minimum(Y,q-Y);sm=lt[idx[Y]].sum(1);Psi=S([ln(512)+2*A(int(x))/2**30 for x in sm]);print('lg Psi',bits(Psi),'worst orbit',float(2*sm.max()/2**30/math.log(2)))
# collision bounds: Fourier, Minkowski cell, packing
def col(M,s):
    x=(s*LQ/n).exp();p=(2*(A(20*n)/9).log()).sqrt()*2*x/Vn/A(12).sqrt()
    return [S([A(0),s*LQ-v2(M)*PI*PI/(x*x)])-s*LQ, ln(10)+n*(1+2*p/M).log()-s*LQ, n*((1+16*M/x)/M).log()]
sm=int(up(n*ln(16*(N-1))/LQ));tm={s:C(n,s)+l*mn(col(N,s))+k*(s*LQ+mn(col(D,s))) for s in range(1,sm+1)};plain=tm[1];tm[1]=ln(n)+l*mn(col(N,1))+ln(k+1)+Psi
d0=k*n*LQ-l*n*ln(N)-k*n*ln(D);X=S([d0]+list(tm.values()))
w=lambda M,s:min(range(3),key=lambda i:up(col(M,s)[i]))
print('smax',sm,'diag',bits(d0),'s=1 without signs',bits(plain),'(s, term, bound used for N, for D)',[(s,bits(tm[s]),w(N,s),w(D,s)) for s in (1,2,3,4,5,6,10,40,60,70,80,100,sm)],'max s>=3',max(bits(tm[s]) for s in tm if s>=3),'X',bits(X),'p/x',float(((2*(A(20*n)/9).log()).sqrt()*2/Vn/A(12).sqrt()).upper().mid()))
# p_ok by Cantelli's bound; the window of |2e+1|^2 runs from 4 deviations below the mean to 1 above
R1l,R1h=29428153,31807993;x=[i*i for i in range(-N//2,N//2)];mu=Fr(sum(x),N);va=(Fr(sum(i*i for i in x),N)-mu*mu)*l*n;mu*=l*n
pok=(1-va/(va+(R1h-mu)**2)-va/(va+(mu-R1l)**2))*(Fr(1,2)-Fr(1,17))
print('p_ok',float(pok),'e_U at (lg keys, -lg fraction)',{(a,b):bits(-lnF(pok)+(X+(a+b)*L2)/2) for a,b in ((30,0),(30,128),(94,128))})
print('chi',bits(n*((A(2)/(5*12446))**l+(A(2*32736+3)/q)**k).log()), 'tail |y|>2^20', bits(-2048*(A(2**40)/(4096*A(12446.3)**2)-1-(A(2**40)/(4096*A(12446.3)**2)).log())))
