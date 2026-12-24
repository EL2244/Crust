# table.py SIGMA CUT LENGTH [discrete BITS]: sampler tables for round(SIGMA g), or for the discrete Gaussian of that parameter; error terms go to stderr
import sys
from decimal import Decimal as D,getcontext
from math import log2,lgamma,log
getcontext().prec=600
sg,T,m=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
def I(x):
    t=x;s=x;k=0
    while abs(t)>D(10)**-200 or k<10: k+=1;t=-t*x*x/(2*k);s+=t/(2*k+1)
    return s
Z=I(D(30));c=[I((D(i)+D('0.5'))/sg)/Z for i in range(T+1)];p=[c[0]]+[c[i]-c[i-1] for i in range(1,T+1)] # law of |round(sg*g)|
bits=194
if len(sys.argv)>4:
    w=[(1+(i>0))*(-D(i*i)/(2*sg*sg)).exp() for i in range(40*sg)];Z=sum(w);p=[x/Z for x in w[:T+1]];c={T:sum(p)};bits=int(sys.argv[5])
a=[int(x*2**31) for x in p];n1=max(i for i in range(T+1) if a[i])+1;esc=2**31-sum(a);pe=D(esc)/2**31
r=[(p[i]-D(a[i])/2**31)/pe for i in range(T+1)];s=0;C1=[];
for i in range(n1): s+=a[i];C1.append(s)
s=0;C2=[]
for i in range(T): s+=r[i];C2.append(int(s*2**189))
lam=float(pe)*m;J=1
while (J+1)*log2(lam)-lgamma(J+2)/log(2)>-bits:J+=1
print('#define N1 %d\n#define N2 %d\n#define JJ %d'%(n1,T,J));print('static const int32_t C1[]={%s};'%','.join(map(str,C1)))
print('static const int64_t C2[][3]={%s};'%','.join('{%d,%d,%d}'%(x>>126,x>>63&(2**63-1),x&(2**63-1)) for x in C2))
sys.stderr.write('sg %d n1 %d log2 pe %.2f J %d over %.1f tail/addr %.1f table/addr %.1f\n'%(sg,n1,log2(pe),J,(J+1)*log2(lam)-lgamma(J+2)/log(2),float((1-c[T]).ln()/D(2).ln())+log2(m),log2(lam*T)-189))
