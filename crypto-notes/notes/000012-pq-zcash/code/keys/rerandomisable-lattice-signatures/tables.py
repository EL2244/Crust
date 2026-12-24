# Integer tables (stdout, a C header) and interval certificates (stderr) for signer.c.  usage: tables.py full|small
import sys, math, numpy as np
from flint import arb, ctx
from fractions import Fraction as Fr
import mpmath as mp
ctx.prec=400; mp.mp.prec=300; A=arb; L2=A(2).log(); PI=A.pi()
# Inputs: T1, bound of the spectral test; R1L, R1, window of |r|^2 (computed if absent); LC, squared norm cap of the link (if absent, one that no honest witness exceeds); lo_, lower edge of the computed windows in deviations.
# EPS (over 2^40) and TEST (mantissa, exponent) fix epsilon and the constant of the exact test, which all signers of a set share; they are checked against their bounds below, and set to them if absent.
S={'full':dict(k=6,l=10,N=384,D=512,T1=67800,lo_=4,R1L=29428153,R1=31807993,LC=77356995,EPS=4213522629,
               TEST=(0xe696a513bb6dd5d9e13aba032886c73bf08cf7180c6d630d,207528)),
   'small':dict(k=1,l=2,N=1000,D=1000,T1=99999,lo_=1.5)}[sys.argv[1]]
globals().update(S);eta_,q,lam,Dh,W,w,w0,kb,kc,P=2,8380417,256,64,256,5,2**28,13,12,30
sh=P-26;n=256;kap=k*n;m1=l*n;gam=(q-1)//W
def cap(N,m):
    x=[i*i for i in range(-(N//2),N-N//2)];mu=Fr(sum(x),N);va=Fr(sum(i*i for i in x),N)-mu*mu;return mu*m,va*m
a1,v1=cap(N,m1)
# squares; the tests are ok1(|r|^2) and ok2(|2e+1|^2)
R1=S.get('R1') or int(a1+math.sqrt(v1))+1;R1L=S.get('R1L') or int(a1-lo_*math.sqrt(v1));Ss=eta_**2*(l+k)*n
xs=[(2*i+1)**2 for i in range(D//2)];a4=Fr(sum(xs),D//2);v4=(Fr(sum(i*i for i in xs),D//2)-a4*a4)*kap;a4*=kap
R2H=int(a4+math.sqrt(v4))+1;R2L=int(a4-lo_*math.sqrt(v4));R2=(math.isqrt(R2H)+math.isqrt(kap)+3)**2//4;Rlo=R1L+(math.isqrt(R2L)-math.isqrt(kap)-1)**2//4
LC=S.get('LC') or R1+(math.isqrt(R2)+(math.isqrt(kap)+1)*Dh//2+1)**2
V0=w0+w*(A(R1+R2).sqrt()+A(Ss).sqrt())**2;Vlo=w0+w*(A(Rlo).sqrt()-A(Ss).sqrt())**2;vp=lambda V:2*L2*V/2**P
fl=lambda x:int(x.lower().floor().unique_fmpz());ce=lambda x:int(x.upper().ceil().unique_fmpz());lg=lambda x:float((x.log()/L2).upper().mid())
eps0=2*sum((-PI*PI*u*u/(2*vp(V0))).exp() for u in range(1,12))+A(2)**-200
# ex2: degree 7 Chebyshev fit of 2^-f, scale 2^31
co=mp.chebyfit(lambda f:mp.power(2,-f),[0,1],8)[::-1];EC=[int(mp.nint(abs(c)*2**31)) for c in co]
def ex2(e):
    f=(e&(2**26-1))<<6;y=EC[7]
    for i in range(6,-1,-1):y=EC[i]-(y*f>>32)
    return y>>min(e>>26,31)
DK,DH,Y0=128,256,32; assert (Y0+9)*V0<2**(31+sh) and Vlo>3*2**(23+sh)
need=ce((eps0+A(8*(2*DH+2))*(1+2*eps0)/2**32)*2**40);EPS=S.get('EPS',need);assert EPS>=need
eps=Fr(EPS,2**40); C2=-((-2**32*eps.denominator)//(eps.numerator+eps.denominator))
# eta: mass moved to the mode: 16*2*DK + window tail + theta deviation, over the least mode mass
Ei=lambda V:(vp(V)/(2*PI)).sqrt(); off=A(1)/2+A(2)**-18
tail=2*Ei(V0)*(-vp(Vlo)*(9-off)**2/2).exp()*2; th=3*(-2*PI*PI/vp(V0)).exp(); mode=Ei(Vlo)*(-vp(V0)*off*off/2).exp()
eta=(A(32*DK)/2**32+tail+th)/mode
rho=lambda x,ww:(-L2*ww*x*x/2**P).exp()
K=2**kb;nb=31-kb
Zb=sum(rho(K*x,w) for x in range(60));mx=[max(1,ce(rho(K*x,w)/Zb*2**32*(1-A(2)**-26))) for x in range(32)];mx[0]+=2**32-sum(mx)
nn=lambda x,v:min((ex2(w*v*(v+2*K*x)>>sh)>>kb)+2,2**nb)
Zt=sum(mx[x]*nn(x,v)*(2-(x+v==0)) for x in range(32) for v in range(K))
Z1=(PI*2**P/(w*L2)).sqrt()*(1+A(0,2.**-300)); nu1=max(((rho(K*x+v,w)/Z1*Zt/(mx[x]*nn(x,v))).upper() for x in range(32) for v in range(K)),key=lambda a:float(a.mid()-1))*(1+A(2)**-45)
Z0=1+2*sum(rho(x,w0) for x in range(1,80))+A(0,2.**-300);m0=[max(1,ce(rho(j,w0)/Z0*2**32*(1-A(2)**-25))) for j in range(-Y0,Y0)];m0[32]+=2**32-sum(m0);assert m0[32]>=ce(1/Z0*2**32*(1-A(2)**-25))
nu0=nu1**(m1+kap)/(1-A(2)**-25)**lam; W0=nu0*(1+eta)**lam*(1+A(eps.numerator)/eps.denominator)**lam/A(2)**lam
Cn=(A(Zt)/Z1)**(m1+kap)*(A(2)**32/Z0)**lam/W0.upper()*(1-A(2)**-168);KE=fl(Cn.log()/L2)+1;KM=fl(Cn*A(2)**(192-KE))
if 'TEST' in S: assert TEST[1]==KE and TEST[0]<=KM;KM=TEST[0];W0=(A(Zt)/Z1)**(m1+kap)*(A(2)**32/Z0)**lam*(1-A(2)**-168)/(A(KM)*A(2)**(KE-192))
sg=(A(2)**P/(2*w*L2)).sqrt();s0=(A(2)**P/(2*w0*L2)).sqrt();t=32*K
dout=(m1+kap)*2*rho(t,w)/Z1/(1-(-L2*2*w*t/2**P).exp())+lam*4*rho(Y0,w0)/Z0
p0=(sum(rho(j,w0) for j in range(-8,8))/Z0)**lam/A(2)**lam/W0
sf=float(sg.mid());mu=(m1+kap)*sf*sf+kap*gam*gam/12;va=m1*2*sf**4+kap*(2*sf**4+sf*sf*gam*gam/3+gam**4/180);B2=int(mu+1.3*math.sqrt(va))
T0=T1/(1024*(PI/8).cos()-A(lam).sqrt()/2)
f=lambda x:round(float(x.upper().mid()),6)
print('gam',gam,'R1L,R1H,R2L,R2H',R1L,R1,R2L,R2H,'R+^2,R-^2,Bs^2',R1+R2,Rlo,Ss,'V0,Vlo',f(vp(V0)),f(vp(Vlo)),'eps0',float(eps0.upper().mid()),'eps',float(eps),'lg eta',lg(eta),'nu0',f(nu0),'1/p0',f(1/p0),'lg dout',lg(dout),'sg',f(sg),f(s0),'B2',B2,'T0',f(T0),'pimax*sg',f(A(mx[0]*2**nb)/Zt*sg),'accept',Zt/2**(32+nb+kb+1),file=sys.stderr)
from scipy.stats import norm as G
def fr(p,bits=15):
    p=np.array(p);x=np.maximum(1,np.round(p/p.sum()*2**bits)).astype(int);x[np.argmax(x)]+=2**bits-x.sum();return [0]+list(np.cumsum(x))
Fz=fr([G.cdf((h+1)*2**kc-.5,0,sf)-G.cdf(h*2**kc-.5,0,sf) for h in range(-16,16)]);F0=fr([float(rho(j,w0).mid()) for j in range(-8,8)])
Fh=[fr([np.mean([G.cdf((h-u+.5)*gam/sf)-G.cdf((h-u-.5)*gam/sf) for u in (b+np.arange(8)/8+1/16)/16-.5]) for h in range(-4,4)]) for b in range(16)]
EH=[fl(L2**i/A(math.factorial(i))*2**191) for i in range(42)]
lim=lambda x:'{'+','.join(str((x>>32*i)&0xffffffff)+'u' for i in range(6))+'}';ar=lambda v,s='':'{'+','.join(str(int(x))+s for x in v)+'}'
for a,b in dict(Q=q,KK=k,LL=l,NR=N,DEL=D,DHH=Dh,WW=W,GAM=gam,WT=w,WZ=w0,KB=kb,KC=kc,T1C=T1,R1H=R1,DK=DK,DH=DH,KE=KE,SH=sh,R1L=R1L,R2L=R2L,R2H=R2H,LC=LC).items():print('#define',a,b)
print('#define B2S %dLL\n#define C2C %dULL\n#define CEC %dULL'%(B2,C2,fl(L2/PI*2**38)))
print('static const u32 EC[8]='+ar(EC,'u')+',MX[32]='+ar(mx,'u')+',M0[64]='+ar(m0,'u')+',KM[6]='+lim(KM)+',EH[42][6]={'+','.join(map(lim,EH))+'};')
print('static const u32 FZ[33]='+ar(Fz)+',F0[17]='+ar(F0)+',FH[16][9]={'+','.join(map(ar,Fh))+'};')
print('static const int CS[512]='+ar([int(mp.nint(1024*mp.cos(mp.pi*i/256))) for i in range(512)])+';')
