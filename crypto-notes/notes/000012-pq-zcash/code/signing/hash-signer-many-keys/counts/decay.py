# decay.py: bits at 2^64, 65, 66, 68, 70 messages a key: random function, quantum at 1/2, games on N parameters
from math import *; import numpy as np
R=np.arange(1,3000); lf=np.array([lgamma(x+1) for x in R]); N=2.0**30
def m(H,q,l): lam=2.0**(q-H); e=-lam+R*log(lam)-lf+l; z=e.max(); return exp(z)*np.exp(e-z).sum()
print('set, then at 2^64, 65, 66, 68, 70 messages a key: (random function, quantum at 1/2, games on N parameters), in bits')
for nm,n,s,n1,H,a,k,z in(('S0',128,128,128,65,8,22,0),('A18',144,144,144,65,8,25,0),('S18x11',144,144,144,66,8,23,0),('All 20',160,160,160,65,8,28,0),('F21',128,128,128,63,7,34,0),('P0',128,168,128,65,8,28,0),('narrow',128,192,128,64,8,28,8),('wide',192,192,152,64,8,26,11)):
    t=2.0**a;e1=-np.expm1(R*log1p(-1/t));e2=np.maximum(1-2*np.exp(R*log1p(-1/t))+np.exp(R*log1p(-2/t)),1e-300);o=[]
    for q in(64,65,66,68,70):
        X=m(H,q,k*np.log(e1));X2=m(H,q,k*np.log(e1/t+(1-1/t)*e2));b=max(2.0**-n+2.0**-s,2.0**-n1)*2**z
        e=min(th+N*2.0**-H*X2/4/(th-X) for th in [max(b,X*(1+2**(i/8-30))) for i in range(400)] if th>X)*2.0**-z
        o.append((floor(-10*log2(e))/10,floor(-5*log2(e)-15)/10,floor(-10*log2(max(2.0**-n,2.0**-n1)+N*(X*2.0**-z+7*2.0**-s)))/10))
    print(nm,o)
