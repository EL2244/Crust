# Rows, size and hash calls of the cap, and on-chain bytes per payment against the same tree without a cap.
# A bundle takes one more byte (848 for 847): d1 gains two, the core loses one.
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/logged-design'))
from block_bytes import *
from cap_size import cap_size
sm=lambda f,n,w:float(np.mean([f(m)/m for m in range(max(1,n-w),n+w+1)]))   # bytes a payment, averaged over block sizes n-w..n+w
def keptJ(n,mu):
    T,nd,nb=tree(n,mu); c=cap_size(n,ceil(n*max(.44,nd/n)))[2]
    z=lambda p:size(c+n*(12+2*p),[0,0,0,0,0,1,0,0])
    return 16*66+245+10+544*nb+(1-PI)*z(0)+PI*z(1), nb, nd
for n in(16,75,300,910,2000):
    for sh in(.44,2/3):
        if ceil(n*sh)<=1024: print(n,'contents,',ceil(n*sh),'cards: rows, bytes, calls',cap_size(n,ceil(n*sh)))
print('same tree, without and with the cap (64 B digests, 44 columns, 544 a batch, lift in, one more byte a bundle): B a payment; batches; nodes')
for mu in ('all',64,16,4):
    print(mu,[(n,round(847+sm(lambda m:merged(m,S['N'],mu),n,w)),round(848+sm(lambda m:keptJ(m,mu)[0],n,w)))+keptJ(n,mu)[1:] for n,w in((910,90),(300,40),(75,12),(16,3))])
