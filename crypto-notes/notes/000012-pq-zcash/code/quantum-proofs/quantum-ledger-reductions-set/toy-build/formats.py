#!/usr/bin/env python3
# formats.py : exact round errors of the block-proof formats at the Johnson radius, coins in GF(2^256), target 2^-LAM a call (K = 256)
# A least with (2mA)^2 >= (2m+1)^2 k n; list size L = n(A-k+1) div (A^2 - n(k-1)); bad fold coins (m+1/2)^7 n^2 / (3 (k/n)^1.5) + 2L
# points: t least; zeta: L(L-1)/2 a variable
# front: the rounds before the folds, in GF(2^128), have error 3 L_0 / 2^(128+X), with the X grinding bits that the rule of Section S16 gives
from math import isqrt,log2
from fractions import Fraction as Fr
LAM=134; Q=2**128
lg=lambda x:log2(x.numerator)-log2(x.denominator)
def jl(n,k,m): a=-(-(isqrt((2*m+1)**2*k*n-1)+1)//(2*m)); return a,n*(a-k+1)//(a*a-n*(k-1))
qerr=lambda a,n,t:((a-1)*(Fr(1,n)+Fr(1,2**64)))**t
# slots: (k and lg of the coset size at level 0, levels (cosets, ground bits at points, m)); each level above 0 folds three variables
F={16:(18176,13,[(39,18,3),(112,16,48),(448,16,32)]),
   32:(36352,13,[(69,18,7),(288,17,96),(896,16,32),(4064,16,256)]),
   64:(72704,13,[(137,20,7),(512,18,32),(1952,18,32),(7376,18,48)]),
   128:(144896,14,[(284,22,12),(1136,19,64),(9088,20,24),(36352,21,16)]),
   256:(290816,15,[(108,20,16),(464,20,256),(1472,20,96),(5552,18,256),(28000,18,64)]),
   512:(581632,16,[(108,22,32),(464,20,256),(1776,20,48),(8112,21,256),(28000,18,64)]),
   1024:(1159168,17,[(114,23,32),(432,22,256),(1600,22,48),(8080,21,256),(23056,21,32)])}
def levels(s):      # X, and for each level (R, k, n, A, L, t, ground bits at points, m)
    k0,l0,lv=F[s]; d=[(nc<<l0-3*l,k0>>3*l,m) for l,(nc,g,m) in enumerate(lv)]; X=max(4,LAM-128+(3*jl(*d[0])[1]-1).bit_length()); o=[]
    for l,(n,k,m) in enumerate(d):
        a,L=jl(n,k,m); g=lv[l][1]; up=Fr(jl(*d[l+1])[1] if l+1<len(d) else 1,Q*Q); t=1
        while qerr(a,n,t)+up>Fr(2**g,2**LAM): t+=1
        o.append((3 if l else 7,k,n,a,L,t,g,m))
    return X,o
if __name__=='__main__':
    W=999
    for s in F:
        print('slots',s); X,lv=levels(s)
        for l,(R,k,n,a,L,t,g,m) in enumerate(lv):
            up=Fr(lv[l+1][4] if l+1<len(lv) else 1,Q*Q); E=isqrt((2*m+1)**14*n**7//(9*2**14*k**3))+1+2*L; z=Fr(max(1,L*(L-1)//2*(F[s][1]-3*l+7)),Q*Q) if l else Fr(3*L,Q<<X)
            assert a<=n and m>2 and max(Fr(E,Q*Q),z)<=Fr(1,2**LAM); B=g-lg(qerr(a,n,t)+up),256-log2(E),-lg(z); W=min(W,*B)
            print(' level %d k %d n %d rate 2^%.2f A %d t %d m %d L %d: query bits %.2f, fold %.2f, %s %.2f'%(l,k,n,log2(k/n),a,t,m,L,B[0],B[1],'zeta' if l else 'front (X %d)'%X,B[2]))
    print('least %.2f'%W)
