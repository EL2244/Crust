# the failure bound by a closed form with no enumeration, and by enumeration on a coarser grid of t
import numpy as np, mpmath as mp, itertools
ve=34494482432/2**64;Pu=16*(ve+2.**-22/12);Pk=16*(ve+2.**-24/12);o=(2**15.1+1024)/2**32
base=lambda t,L=mp:-t*(1-4*o)+4*L.log(L.sinh(t/64)/(t/64))+2*t*t*ve
# Parseval: the 128 values |c(w)|^2 lie in [0,16] with mean 4; -log(1-aL) is convex, so 32 values at 16 is worst
g=min(base(mp.mpf(t))-128*(mp.log(1-16*t*t*Pu)+mp.log(1-16*t*t*Pk)) for t in range(100,400))
print('closed form: lg delta <= %.1f'%((g+mp.log(mp.binomial(256,4)*16))/mp.log(2)))
# all patterns, best of three values of t (any t is valid), positions 0 < i < j < l
w=np.exp(1j*np.pi*np.outer(np.arange(256),2*np.arange(128)+1)/256);ts=[346.,380.,401.];tot=0
for i in range(1,254):
    J,Lx=np.triu_indices(255-i,1);J+=i+1;Lx+=i+1
    for a,b,c in itertools.product((1,-1),repeat=3):
        L=np.abs(1+a*w[i]+b*w[J]+c*w[Lx])**2
        tot+=np.exp(np.min([base(t,np)-4*np.log(np.prod((1-t*t*Pu*L)*(1-t*t*Pk*L),axis=1)) for t in ts],axis=0)+150).sum()
print('all patterns: lg delta <= %.2f'%((np.log(tot)-150)/np.log(2)+7))
