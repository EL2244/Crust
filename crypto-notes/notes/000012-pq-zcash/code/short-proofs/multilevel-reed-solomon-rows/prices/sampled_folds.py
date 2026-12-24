# sampled_folds.py: j2, j3 and fold errors of the two outside-value levels at 2^29.6 bits, 1.09 s
from math import log2
def J0(n,a,b):
    d=a*a-n*(b-1); return n*(a-b+1)/d if d>0 else None
def folds(n,k,A,j1,R,tau,l0,g):
    best=None
    for j2 in range(1,4000):
        A1=A-j1-R*j2
        L=J0(n,A1,k)
        if L is None or A1-R*j2<k: break
        for f in range(1,40):
            j3=int(2**(f/3))
            lp=3*(128+log2(int(L))-log2(j3))+tau*(log2(l0)-128)
            e2=sum(2.0**(128+lp/i) for i in range(1,R+1))
            e=n/j2+j3+e2+2
            if best is None or e<best[0]: best=(e,j2,j3,int(L),A1,e2)
    print('n',n,'k',k,'R',R,'samples',tau,'bits at a fold %.2f'%(g+128-log2(best[0])),'at the samples, unground %.2f'%(128-log2(best[5])),'j2 %d j3 %d list %d A1 %d'%best[1:5])
folds(3334144,397312,1178796,54,6,9,25,15); folds(1179648,13568,131364,21,3,6,19,15)
