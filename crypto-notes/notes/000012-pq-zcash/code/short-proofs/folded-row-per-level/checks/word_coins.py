#!/usr/bin/env python3
# word_coins.py < ../shapes.txt : bits that general counts alone (Johnson radius after 2026/2056, cube-root radius, half distance) give a round whose coin lies in GF(2^64),
# at the threshold of the test and at the best threshold; the same for step H by the bound for multipliers alpha + beta X (Theorem 1.1 of arXiv 2611.15128); then lg calls at which one proof's bound Q 2^-132 + u Q^2 2^-257 reaches 1/2 and 2^-20
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/row-tails'))
import re
from tail_rounds import *
def closed(n,D,a): m=next(m for m in range(3,10**7) if 4*m*m*a*a>=(2*m+1)**2*n*D); return Fr((2*m+1)**3*n*n,3*D)
def seeds(n,D,a):
    e=Fr(a,n)**3-Fr(D,n)
    if e<=0: return []
    s=Fr(isqrt(a**3*10**24//n**3),10**12); return [(n*(1-s)+2/(Fr(a,n)-s-Fr(1,10**12)))/e]
def affine(n,N,t,g):   # best threshold for three words against t queries; eta = a/n - sqrt(rho), with n eta^2 >= 4/rho, and one point lost
    rho=(N-1)/n
    def coin(a): eta=a/n-rho**.5; return -log2(3*(4/(eta*Q)+2**14*n*n/(rho**3*eta**10*Q*Q)))
    lo,hi=int(n*rho**.5+2*(n/rho)**.5)+1,n-1; points=lambda a:g-t*log2(a/n)
    while lo<hi:
        x=(lo+hi)//2
        if coin(x)<points(x): lo=x+1
        else: hi=x
    return max(min(coin(a),points(a)) for a in (lo-1,lo))
AF={}
R={'step, as sized, list counts':[],'step, as sized':[],'step, best':[],'last level, best':[]}
for ln in sys.stdin:
    m=re.search(r'[ =:]([\d,]+)(?:/([\d,]+))?(?:~([\d,]+))?(?:!([\d,]+))?(?:\^256)?%([\d,]+)',ln); a,pin,st,gr,row=[x and list(map(int,x.split(','))) for x in m.groups()]
    for l in (0,1):
        ka,d,t,g=a[7+4*l:11+4*l]; n=(st[l] if st else t)<<d; step=l+1<len(row); c=3 if step else 1
        N=(a[6]<<a[11] if l==0 else a[6]+(3<<row[2])+3) if step else a[6]+(3<<pin[2])-1
        f=lambda x,h=1:bits(min([c*closed(n,N-1,x)]+seeds(n,N-1,x)+[Fr(c*n)]*(h and 2*x>n+N))/Q)
        x=top(n,t,g,1) if step else isqrt(n*N)*21//20; b=0
        if step: AF[ln.split()[0],l]=affine(n,N,t,g)
        if step: R['step, as sized'].append(f(x)); R['step, as sized, list counts'].append(f(x,0))
        while x<n-1: b=max(b,min(f(x),bits(Fr(x-1,n)**t/2**g))); x=x*41//40+1
        R['step, best' if step else 'last level, best'].append(b)
for k,v in R.items(): print(k,len(v),'levels','least',min(v),'largest',*sorted(v)[-2:])
print('step, best, affine multipliers',len(AF),'levels','least %.2f largest %.2f samples.upload %.2f'%(min(AF.values()),max(AF.values()),AF['samples.upload',0]))
for u in (2,3):
    for p in (1,20):
        lo,hi=90.,130.
        for _ in range(60): x=(lo+hi)/2; lo,hi=(x,hi) if 2**(x-132)+u*2**(2*x-257)<=2**-p else (lo,x)
        print('u',u,'chance 2^-%d'%p,'%.2f'%lo)
