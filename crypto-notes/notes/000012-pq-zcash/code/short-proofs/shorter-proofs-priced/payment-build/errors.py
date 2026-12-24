# errors.py : bits of the round errors eps_1, eps_6, eps_7 of the random-modulus test for the three tuples that nodes.h admits and for the third at 512 groups; s = degree of the modulus polynomial (MM of config.sh), the least that meets E1; w = groups. Search in floats, result in integers. Fails unless the errors are within E1, E6 and E7 and Lean certifies a row for each tuple of nodes.h
from math import *; from fractions import Fraction as Fr
import os,re
E1,E6,E7=119.4,116,111.5      # round errors in bits as in shared/flat-counts, before the 18 to 20 ground bits of each round
def count(mu,k0,t,sw,xx,s,w,ss=1):
    c=8>>xx; lq=128//c; n=65536<<xx if ss else t*sw; dl=128*mu; d=k0*mu+dl; q=2**128; Q=2**lq; lC=lambda n,j:(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1))/log(2); lg=lambda x:(lambda a,b:log2(a>>max(0,a.bit_length()-64))+max(0,a.bit_length()-64)-log2(b>>max(0,b.bit_length()-64))-max(0,b.bit_length()-64))(x.numerator,x.denominator)
    p=Fr(2**32+-(-65*(64-t)//t),n<<32) if ss else Fr(-(-2**32//sw),2**32*t); A=int(2**(-E7/t)/p)+1      # a point of a stratum has chance <= ceil(2^32 / sw) / 2^32; STS: the draw's factor exp(64 (64 - t) / 2^32)
    th=lambda r:Fr(1,q)+Fr(max(k0+258-lq,128+128*((r+dl)//(-(-(A-d-r)//c)*c))),q-2**64); best=None
    for rho in range(1,A-d+2-2*c):
        b=lC(n,d+rho)-lC(A-rho,d)
        if b-lq*rho<-E6 and (e:=2**-E6-float(th(rho-1))-2**(b-lq*rho))>0:
            x,y=s*(log2(w)-128),lC(d+dl+2*rho+s-3,s)-128*s; z=max(x,y)+2*(b-log2(e)); best=min(best or (z,rho,e),(z,rho,e))
    _,rho,e=best; e=Fr(e*.999); b=Fr(comb(n,d+rho),comb(A-rho,d)); S=y=1<<80      # sum of b(nu) / b(rho), rounded up
    for v in range(rho,1,-1): y=-(-y*(d+v)*(A-v+1-d)//((n-d-v+1)*(A-v+1))); S+=y
    e1=Fr(w**s+comb(d+dl+2*rho+s-3,s),q**s)*(Fr(Q*S,(Q-1)<<80)*b/e)**2
    assert 2*s+t<=k0*mu and 16*mu>=t; print('mu %d k0 %d t %d SWD %d s %d w %d: A %d rho %d i0 %d | bits eps_1 %.2f eps_6 %.2f eps_7 %.3f '%(mu,k0,t,sw,s,w,A,rho,A-d-rho+1,-lg(e1),-lg(b/Q**rho+e+th(rho-1)),-lg((p*(A-1))**t)))
    two=lambda x:Fr(2**(int(x)-x))/2**int(x); ok=e1<=two(E1) and b/Q**rho+e+th(rho-1)<=two(E6) and (p*(A-1))**t<=two(E7); print('least degree',s+ceil((E1+lg(e1))/(128-log2(w))),'| errors within E1, E6, E7:',ok); assert ok; return A,rho
got={x:count(*x) for x in((4,1624,40,1024,0,640,256),(8,1620,59,1024,0,860,256),(4,1620,29,2048,1,680,256),(4,1620,29,2048,1,685,512))}
H=os.path.dirname(os.path.abspath(__file__)); text=lambda f:open(f,encoding='utf8').read()
rows=lambda f:{tuple(map(int,m.split(','))) for m in re.findall(r'⟨((?:\d+, ){12}\d+)⟩',text(H+'/../../../../lean/short-proofs/random-modulus-rows/'+f))}      # mu, k0, groups, t, A, rho, s, eps', bits of rounds 1, 6, 7, points, draw
built=[tuple(map(int,m)) for m in re.findall(r'\(m\)==(\d+)&&\(k\)==(\d+)&&\(t\)==(\d+)&&\(sw\)==(\d+)&&\(st\)==\d+&&\(s\)==(\d+)',text(H+'/nodes.h'))]
files={1024:'LayoutProtocol/CertifiedParameterSets.lean',2048:'RowLevels/WideRows.lean'}      # the certified rows over 16-bit and over 32-bit symbols
assert len(built)==3 and all(any(r[:7]==(mu,k0,256,t,*got[mu,k0,t,sw,sw//2048,s,256],s) and r[8:12]==(119500,116000,111500,64*sw) for r in rows(files[sw])) for mu,k0,t,sw,s in built)
print('tuples of nodes.h with a row in Lean:',len(built))
