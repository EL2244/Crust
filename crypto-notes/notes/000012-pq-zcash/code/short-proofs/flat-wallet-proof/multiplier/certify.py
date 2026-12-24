# certify.py shapes.txt : errors of the seeds and of the positions (lines: name shape rows), in exact integers. Theorems 1(b), 2 and 3 of the polynomial-multiplier test
import sys
from math import comb,log2
for ln in open(sys.argv[1]):
    nm,s,w=ln.split(); J,q,tx,d,r,a,g,_,mb=map(int,s.split(',')[:9]); w=int(w); n=q+tx<<d; k=(4*J<<mb)+q+1; k2=k+(4<<mb)
    num,den=w**(r+1)*comb(n,k+2*r+1),comb(a-r-1,k+r)<<64*(r+1); th=max(a,k2+r)-1; pd=q**q<<q*d+tx+g
    ok=a>=k+3*r and num<<132<=den and th**q<<132<=pd
    print('%s %s k %d k2 %d n %d bits a query %.2f seeds %.2f last %.2f'%(nm,ok,k,k2,n,log2(n/th),log2(den)-log2(num),log2(pd)-q*log2(th)))
