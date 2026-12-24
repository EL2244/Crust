# certify_single.py shapes.txt [certified.h] : sample, projection and last round of single-tree shapes (lines: name shape rows), in bits; the header lists the shapes that pass
import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"../../shared/flat-proof"))
from math import log2
from multiprocessing import Pool
from list_test_bound import Cert,U,Lo,two,bits
def one(ln):
    nm,s,w=ln.split(); J,q,tx,d,p,a,g,_,mb,gg,pm=map(int,s.split(',')[:11]); assert pm==1
    n=(tx%32 if tx>31 else q+tx)<<d; K=(4*J<<mb)+q+1; w=-(-int(w)//4); X=gg-3; l=128+X-gg; c=Cert(n,K,a,32,4,1,w,l,pack=1,iid=1); e=U.add(*c.pin(p))
    den=1<<q*(d+(tx%32-1).bit_length()) if tx>31 else q**q<<q*d+tx; ok=e<=two(Lo,-128-X) and (a-1)**q<<128+X<=den<<g
    return ok,(n,K,a,w,l,p,pm,X,q,tx,d,g),'%s %s k %d t0 %d target %d sample %.2f projection %.2f last %.2f'%(nm,ok,K,c.t0,128+X,bits(e),gg+bits(c.proj),g+log2(den)-q*log2(a-1))
if __name__=='__main__':
    R=Pool().map(one,open(sys.argv[1]).readlines()); print(*[r[2] for r in R],sep='\n')
    if sys.argv[2:]: open(sys.argv[2],'w').write('static const int CERT[][12]={{}'+''.join(',\n{'+','.join(map(str,k))+'}' for k in sorted({r[1] for r in R if r[0]}))+'}; // written by certify_single.py: n k a w l p pm X q tx d gq\n')
