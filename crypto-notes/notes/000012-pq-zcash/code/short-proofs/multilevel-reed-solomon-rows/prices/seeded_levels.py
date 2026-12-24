# seeded_levels.py: the built seed levels with packed rows (two tables, two levels each), |B|=2^64, c=3, 140 bits; bits of eps_z by number of pairs (exact interpolation count)
from math import log2
from seed_bound import best
for n,k,N,w,mu,rho,e,t,g,A in ((2818048,53248,55296,32,512,12,353,43,20,407254),(475136,1024,1079,54,16,8,8,29,18,25729),(5636096,106496,110592,64,1024,14,833,43,20,814507),(851968,1024,1131,108,32,12,12,26,18,32954)):
    r=e-1;de=3*mu;k1=N-r;assert k1>=k+de and A>=N+2*(de+r) and A>=k1+3*r
    a=k1+de+2*r;L=n*(A-a+1)//(A*A-n*(a-1));h=2*(r+3-(-(k1-k-de)//mu));b={x:-best(n,N,A,w,x)[0] for x in range(4,rho+1)}
    print(n,k,N,w,'A',A,'A/sqrt(nk) %.3f'%(A/(n*k)**.5),'L',L,'eps_z %.1f'%b[rho],'least rho',min(x for x in b if b[x]>=140.01),'zeta %.1f'%(192-log2(L*(k//mu+h-1))),'points %.3f'%(g-t*log2((A-1)/n)),'a pair buys',*['%.1f'%(b[x]-b[x-1]) for x in range(5,rho+1)])
