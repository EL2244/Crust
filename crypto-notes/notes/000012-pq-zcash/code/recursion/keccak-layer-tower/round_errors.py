#!/usr/bin/env python3
# First-round error, last-round error and the rewinding bound for the layers of the 132-bit rows.
# Row: k, e, s0, r, L, q, n; eta = 2, 17 bits ground in round 1; the last round is ground to error (15/16) 2^-132.
# The proxy rows list every layer, the aggregate rows the layers above the base layer; 'top' marks the highest hidden layer.
from math import *
def l2c(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
def eps1(n,k,e,s0,L,eta,r):
    Q=eta*L; N0=k+e-1; T=[l2c(n,N0+s0+1)-Q*(s0+1), -Q*r*e]
    for j in range(1,r):
        if j*e>s0: break
        for w in range(0,s0-j*e+1): T.append(l2c(n,k-1+(j+1)*min(w+1,e)+w)-Q*(j*e+w))
    m=max(T); return m+log2(sum(2**(x-m) for x in T))
def tail(a,p,e):
    T=[l2c(a,i)+i*log2(p)+(a-i)*log2(1-p) for i in range(e+1,a+1)]; m=max(T); return m+log2(sum(2**(x-m) for x in T))
rows={'proxy 2^23, layer 0 top':(710,239,434,496,24,8,8*5**9),'proxy 2^23, layer 1':(164,64,126,157,27,6,1<<26),
'proxy 2^24, layer 0':(1050,309,514,696,23,10,10*5**8),'proxy 2^24, layer 1 top':(500,172,315,328,24,8,7*5**9),'proxy 2^24, layer 2':(148,59,116,145,27,6,1<<26),
'proxy 2^25, layer 0':(1790,485,771,816,23,11,9*5**8),'proxy 2^25, layer 1 top':(555,188,340,408,23,9,4*5**9),'proxy 2^25, layer 2':(168,66,129,144,27,6,1<<26),
'proxy 2^26.5, layer 0':(3225,865,1370,1280,23,11,3*5**9),'proxy 2^26.5, layer 1 top':(835,271,477,408,23,9,4*5**9),'proxy 2^26.5, layer 2':(172,67,131,160,27,6,1<<26),
'aggregate, two hidden, middle layer top':(550,181,319,288,23,9,3*5**9),'aggregate, two hidden, last layer':(175,69,135,141,24,7,1<<24),'aggregate, one hidden, last layer':(200,78,151,181,24,7,1<<24)}
for nm,(k,e,s0,r,L,q,n) in rows.items():
    a=2*k-2+s0; G=lambda a:log2(comb(a,q))-log2(comb(n,q)); g=G(a)+132+log2(16/15)
    o=[nm,'eps1-17 %.1f'%(eps1(n,k,e,s0,L,2,r)-17),'epsR %.2f gR %.2f'%(G(a),g)]
    if 'top' in nm:
        S=log2(1.25*n/2**17+30/2**12)
        for m in (3,4,6):
            a2=m*a; e2=a2//3; ok=a2>=max(a+1+e2,k+2*s0+2*e2)
            o.append('| a=%d ok %s tail %.0f query term %.0f quadratic %.1f linear %.1f time %.1f'%(a2,ok,tail(a2,16/60,e2),4+G(a2)-g,(123.5-S/2)/1.5,59.5-S/2,(127-log2(4*a2)+g)/2))
    print(*o)
