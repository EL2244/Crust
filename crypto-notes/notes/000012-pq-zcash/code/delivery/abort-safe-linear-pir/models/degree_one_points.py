# 16 words over 36 units, MB a session: unchecked reads at primes of degree rho = 3, or at points of degree one with three value polynomials
# (words on a used point: 11 B in clear), against the checked sessions of box/bytes.sh (J = 2); cap = mean + 2.5 sd, surplus .0023 sd a bin; NCK: no circular keys
from math import *
key=lambda k:513024 if NCK else 2*2048*50/8+(2*k-1)*2*2048*43/8
def bare(rate,rho):
    W=rate*21600*4.2; best=9e9
    for S in ((1,) if NCK else (1,2,4)):
      for k in range(16,3000,16):
        m=W/36/k; E=3*m*(1+2.5/sqrt(m)); T=rho*16; cols=36*(E+T*3/rho)
        best=min(best,key(S)+k*T*42/8+cols*18/8+ceil(ceil(cols/2048)/S)*7424+36*k*11*(.0023*sqrt(m)+(m*m/2/61441 if rho==1 else 0)))
    return best/1e6
for NCK,checked in ((0,(.313,.725)),(1,(.778,1.218))):
    for r,c in zip((10,100),checked):
        a,b=bare(r,3),bare(r,1)
        print('levelled' if NCK else 'circular','rate',r,'checked %.3f | unchecked rho 3 %.3f (x%.2f), rho 1 %.3f (x%.2f)'%(c,a,c/a,b,c/b))
