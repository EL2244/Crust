# Baseline shapes for plain recursion: shape strings of ../../shared/blake3-proof (log blocks, rows, lanes, three fields at zero, final length, then fold, depth, queries, grinding per level).
from math import *
# bits that one level reaches with t queries and g grinding bits
def lev(nb,nfin,ks,l,d,t,g):
    m=lambda l:nb+8-sum(ks[:l+1]);n=t<<d;D=(nfin<<(m(l)-m(len(ks)-1)))-1;rho=D/n;b=0
    if n<D+3:return 0
    for e in range(2,11):
        M=1<<e;a=ceil(sqrt(rho)*(1+.5/M)*n);L=n*(a-D)/(a*a-n*D)
        b=max(b,min(g-t*log2((a-1)/n),192-log2(8/3*n*(M+.5)**3/rho+L*(2**31 if l==0 else L*2**m(l-1)))))
    return b
ks=[6,4,4]
for nb,nfin,tg in ((16,704,128),(16,1024,128),(16,720,128),(16,936,148),(16,800,148),(14,256,128)):
    d=nb-5
    o=[]
    for l,g in enumerate([18,18,14]):
        t=2
        while lev(nb,nfin,ks,l,d,t,g)<tg:t+=1
        o+=[ks[l],d,t,g]
    print(tg,'bits:',','.join(map(str,[nb,52,2,0,0,0,nfin]+o)))
