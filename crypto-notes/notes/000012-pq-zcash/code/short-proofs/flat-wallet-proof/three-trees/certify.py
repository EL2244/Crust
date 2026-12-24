# certify.py shapes.txt [certified.h] : every round of a three-tree shape (lines: name shape rows) against 2^-132, in exact fractions, with the bits printed to two decimals; the header lists the shapes that pass
import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"../../../shared/flat-proof"))
from fractions import Fraction as Fr
from math import comb,factorial,log2
from list_test_bound import Cert,U
def PP(n,k,a,eta,w,l1,p,s0):
    c=Cert(n,k,a,32,4,eta,w,l1,None,None,1,1); assert c.t0 and c.s0==s0; return Fr(U.add(*c.pin(p))),Fr(c.proj)
La=lambda n,a,d,S:sum(Fr(-(-comb(n,d+2*s+1)//comb(a-u,d+2*s+1))) for s,u in S)
w0=lambda n,eta,u:Fr(3*n**u,factorial(u)<<32*eta*u)
def errs(v,NS):
    J,q,tx,d,p,a,gq,_,mb,gg,pm,a4,l,ar,gl,J2,m2,q2,tx2,d2,pE,pL,a2,g2,mg,nx=v; assert (gg,pm,l,ar,a4)==(7,1,5,0,0) and tx>31<tx2 and nx in(4,8) and 4*J>=q+4
    mu=1<<mb; k=4*mu*J+(q+3&~3)+1; w=-(-NS//4); n,n2=(tx&31)<<d,(tx2&31)<<d2; K2=k-1+4*mg*mu; G=J2<<m2; k2=4*G; gE=-(-p//G//4); gT=gE-(-(K2//4)//G//4); K=1<<128; g=lambda a:4+(a-1).bit_length(); last=lambda q,m,d,a,g:Fr((a-1)**q,1<<g+q*(d+(m%32-1).bit_length())); e={}
    if mg: A=8*J+4*mu+5; gz=g(A*5//3); x,y=PP(n,K2+1,a,1,w,134-gz,p,3); e['pin']=K*x+(K*La(n,a,K2,[(s,u) for s in range(4) for u in range(11)]))**2*Fr(K2+4*mu+5+w,K)**p; e['gam']=(Fr(A+3,K)+y+w0(n,1,11)+Fr(4*p,K*K))/2**gz
    else: e['pin'],y=PP(n,k,a,1,w,125,p,3); e['gam']=y/2**gg
    e['q']=last(q,tx,d,a,gq); e['A']=La(n2,a2,k2-1,[(s,u) for s in range(3) for u in range(3-s)])**2*Fr(k2+2+gE,K)**pE; e['B'],y=PP(n2,k2,a2,2,gT,125,pL,2); e['gam2']=(y+w0(n2,2,3))/2**gg; e['q2']=last(q2,tx2,d2,a2,g2); return e
lg=lambda x:log2(x.denominator>>max(0,x.denominator.bit_length()-900))+max(0,x.denominator.bit_length()-900)-log2(x.numerator>>max(0,x.numerator.bit_length()-900))-max(0,x.numerator.bit_length()-900)
def one(ln):
    nm,s,NS=ln.split(); v=[*map(int,s.split(':')[0].split(','))]; e=errs(v,int(NS)); ok=max(e.values())<=Fr(1,1<<132); t=' '.join([nm,str(ok)]+['%s %.2f'%(x,lg(y)) for x,y in e.items()])
    return t,',\n{'+','.join(map(str,v[11:15]+v[25:]+v[:7]+v[8:10]+v[15:25]+[-(-int(NS)//4)]))+'}' if ok else ''
if __name__=='__main__':
    from multiprocessing import Pool
    R=Pool().map(one,open(sys.argv[1]).readlines()); print(*[r[0] for r in R],sep='\n')
    if sys.argv[2:]: open(sys.argv[2],'w').write('static const int CERT[][25]={{}'+''.join(r[1] for r in R)+'}; // written by certify.py\n')
