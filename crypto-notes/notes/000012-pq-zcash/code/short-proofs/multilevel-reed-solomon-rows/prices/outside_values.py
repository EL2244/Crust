# outside_values.py < towers: exact count (fractions) of the rounds of outside values on every K level; c=4, e=8, |B|=2^32
import sys,re
from fractions import Fraction as Fr
from math import comb,log2
Q=2**32;c=4;q=Q**c;q0=q-Q*Q;e=8
lg=lambda x:log2(x.numerator)-log2(x.denominator)
def Jn(n,a,b):
    d=a*a-n*(b-1); assert d>0; return n*(a-b+1)//d
seen=set();worst=[999]*4;tau=set()
for ln in sys.stdin:
    for m in re.finditer(r'K\(w(\d+) k(\d+) d(\d+) t(\d+) g(\d+) gf(\d+) np(\d+) sg(\d+) Th(\d+) mu(\d+)\)',ln):
        v=tuple(map(int,m.groups()))
        if v in seen: continue
        seen.add(v);w,k,d,t,g,gf,np_,s,Th,mu=v;n=t<<d if d<100 else (t*(d%100)<<d//100)>>3;A=Th+1;de=c*mu;N1=k+e-1+de;H=k//mu
        lo,hi=e-1,n
        while hi-lo>1:
            x=(lo+hi)//2
            if comb(n,e)*q<=Q**e*comb(x+1,e): hi=x
            else: lo=x
        J=hi; assert A>=k+2*J and J<=3+-(-n//65536)+8
        La=Jn(n,A,N1);Lb=Jn(n,A-J,k+de+2*c-2);eta=Fr(N1+c*(de+e),q0)
        ez=Fr(1,2**118)-Fr(2,q);b=Fr(H+2*c+c*s,q0);ezeta=Fr(1,2**116)-b
        r1=eta**s*((q*Lb)**2+(La/ez)**(c+1)/ezeta)
        bits=[14-lg(r1),16-lg(ezeta+b),14-lg(ez+Fr(2,q)),g-lg(Fr(Th,n)**t+Fr(8,q))]
        tau.add(s);worst=[min(x,y) for x,y in zip(worst,bits)]
        if '-v' in sys.argv: print(v,'J',J,'La',La,'Lb',Lb,['%.2f'%x for x in bits])
print('e',e,'outside values',sorted(tau),'grinding at chi, zeta, z: 14, 16, 14')
print(len(seen),'levels; least bits: chi %.2f zeta %.2f z %.2f points %.3f'%tuple(worst))
