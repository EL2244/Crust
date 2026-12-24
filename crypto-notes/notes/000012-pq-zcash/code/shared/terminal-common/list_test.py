# Errors of the list test, list parsing and an irreducibility test, for list_test_bits.py and the round_errors.py scripts
import math
from functools import lru_cache
from math import log2
import numpy as np
def lst(s,part=0):
    if not s: return []
    p=s.split('/'); o=[]
    for t in p[part%len(p)].split(','):
        a,_,n=t.partition('x'); o+=[int(a)]*int(n or 1)
    return o
def lse(v):
    m=max(v); return m+log2(sum(2**(x-m) for x in v))
# Logarithms are integers in units of 2^-32 bit, rounded in the direction that enlarges the error.
U=1<<32
def lg(x,up):
    """log2 of a positive integer x, rounded up (up=1) or down (up=0), by repeated squaring of its leading 96 bits."""
    e=x.bit_length()-1; cut=lambda v,s:(v+up*((1<<s)-1))>>s
    m=cut(x,e-96) if e>96 else x<<96-e; r=e
    for _ in range(32):
        m=cut(m*m,96); r*=2
        if m>>97: m=cut(m,1); r+=1
    return r+up
_fac=[[0],[0],1]
def lgfac(top):
    """Tables of log2(i!) for i < top, rounded down and up."""
    while len(_fac[0])<top:
        _fac[2]*=len(_fac[0]); _fac[0].append(lg(_fac[2],0)); _fac[1].append(lg(_fac[2],1))
    return np.array(_fac[0][:top]),np.array(_fac[1][:top])
def _root(j,bits):   # 2^(-j/2^bits), rounded up, as a double
    v=1<<200
    for i in range(bits):
        if j>>i&1: v=(v*_R[bits-i]>>200)+1
    return float((v>>150)+1)/2.**50
_R=[1<<199]
for _ in range(22): _R.append(math.isqrt(_R[-1]<<200)+1)   # _R[i] >= 2^(200 - 2^-i)
_T=[np.array([_root(j,b) for j in range(2048)]) for b in (11,22)]
def lgsum(v):
    """log2 of the sum of 2^v, rounded up. The doubles that it adds are positive, so a factor 1 + 2^-28 covers their rounding."""
    v=np.asarray(v,np.int64).ravel(); top=int(v.max()); z=top-v; assert v.size<1<<22
    s=float(np.ldexp(_T[0][z>>21&2047]*_T[1][z>>10&2047],-np.minimum(z>>32,900).astype(np.int32)).sum())
    return top+lg(int(s*2.**60)*((1<<28)+1)+(1<<29),1)-88*U
@lru_cache(None)
def epsdp(n,k,L,eta,D,t,t0,a,lw0,sig0):
    """log2 of eps_1 and eps_2 in Theorem 1 of notes/short-proofs/recursive-backend-block-proof.md, rounded up.
    Q = 2^L, mu = 2^-lw0, alpha = 2 mu, s_0 = sig0, and the sample is drawn from all generators of the field of degree t.
    There are at least Q^t (1 - 2 Q^(-t/2)) of those, which one more unit in the first term covers. The free parameter mu is taken to the nearest unit."""
    d=k-1; m=a-d; assert 1<=t0<=m and max(t0,2)<=t and n<=2**(eta*L) and sig0<D and L>=8 and t*L>=256
    lo,hi=lgfac(a+3); cn=[0]; c=1
    for j in range(1,a+3): c=c*(n-j+1)//j; cn.append(lg(c,1))
    cn=np.array(cn); C=lambda x,y:np.maximum(lo[x]-hi[y]-hi[x-y],0); b=lambda r:cn[d+r]-C(a-r,d)
    L*=U; mu=-round(lw0*U); al=mu+U; q=-(-2*U*U>>L//U+32); e=-(-3*n*U>>eta*L//U+1)   # q >= lg Q/(Q-1), e >= lg exp(n/Q^eta)
    s,u=np.meshgrid(np.arange(t0),np.arange(t0),indexing='ij'); J=np.minimum(2*s+1,m-u); ok=(s+u<t0)&(J>s); s,u,J=s[ok],u[ok],J[ok]
    La=np.minimum(*(L*(2*s+1-j)+q+cn[d+j]-C(a-u,d+j) for j in (s+1,J)))
    w=np.minimum(mu,e-eta*L*(s+u)+u*lg(n,1)-lo[u]); r=np.arange(min(t0,m-1))
    e1=[2*lgsum(La+w)-2*mu+lg(d+2*t0-1,1)+1-t*L]+([2*q-t*L-al+lgsum((2-eta)*r*L+b(r+2))] if len(r) else [])
    e2=[b(t0)-eta*t0*L,al,mu,e-eta*min(sig0+1,D)*L]
    return lgsum(e1)/U,lgsum(e2)/U
def irr(t,taps):   # Rabin test over GF(2)
    m=1<<t|1|sum(1<<x for x in taps)
    def red(a,m):
        d=m.bit_length()
        while a.bit_length()>=d: a^=m<<(a.bit_length()-d)
        return a
    def sq(a):
        a=int('0'.join(bin(a)[2:]),2)
        while a>>t:
            h=a>>t; a=(a&((1<<t)-1))^h
            for x in taps: a^=h<<x
        return a
    a=2
    for i in range(1,t+1):
        a=sq(a)
        if i<t and (t%i==0 or i<12):
            x,y=m,a^2
            while y: x,y=y,red(x,y)
            if x!=1: return False
    return a==2
