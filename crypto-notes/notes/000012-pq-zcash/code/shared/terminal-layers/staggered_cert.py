#!/usr/bin/env python3
# Errors of the staggered list test, every term summed in double-precision logs (total error < 1e-3 bit; 0.1 bit in hand on eps1). mu = 2^-(l2+2); need2 = 100 x bits wanted at gamma_2 (default l2); rej=1: V refuses gamma_1j = 0. All three errors are asserted
# usage: staggered_cert.py n k a L tp Dp l0 l1 l2 [h3=1] [t=given] [D=4 w=140]   no D: one sample of degree t, uniform phi (prints t); with D, w: an estimate for samples of degree D on two-wise seeds (prints samples)
import sys, numpy as np
from math import log2, log, ceil, gcd
from scipy.special import gammaln
lf=lambda x:gammaln(np.asarray(x,float)+1)/log(2); N=-1e12
def lC(a,b): return lf(a)-lf(b)-lf(np.asarray(a)-b)
def lse(x,ax=None):
    x=np.asarray(x,float)
    if x.size==0: return N
    m=np.max(x,axis=ax,keepdims=True); return np.squeeze(m,ax)+np.log2(np.sum(np.exp2(x-m),axis=ax))
class ST:
  def __init__(S,n,k,a,L,tp,Dp,l0,l1,l2,h3=0,rej=0,GX=300):
    S.__dict__.update(locals()); d=S.d=k-1; m=S.m=a-d; C=S.C=np.r_[0,np.cumsum(np.log2(n-np.arange(3*a))-np.log2(np.arange(1,3*a+1)))]
    S.lmu=l2+2; S.le=l1+3.2; lb=S.lb=S.lmu+S.le; e=S.e=n/2**L/log(2); S.t0=None   # mu, eps, beta = eps mu
    r=np.arange(1,m+1); ok=np.nonzero(C[d+r]-lC(a-r,d)-2*L*r<=-lb)[0]
    if not len(ok): return
    t0=int(r[ok[0]]); e1=C[d+t0]-lC(a-t0,d)-2*L*t0; e2=C[a]-(2*m-tp)*L if m-tp<t0 else N
    S.Bo=N
    if e2>-lb:
        rB=min(t0,ceil((C[a]+lb)/L)-m); ro=np.arange(m-tp,rB); S.Bo=2*(C[a]+lse(L*np.maximum(0,2*ro+1-m)+2.0**(1-L)-L*(ro+m)))+2*lb; e2=lse([-lb,C[a]-(m+rB)*L if rB<t0 else N])
    S.t0=t0; g=np.logaddexp2.accumulate(C[:2*a])-L*np.arange(2*a); g=np.logaddexp2.accumulate(g[::-1])[::-1]; r1=S.r1=int(np.nonzero(g<=-S.le-2)[0][0]); S.g=(e1,e2,g[r1]); assert S.Bo==N or m-tp>=r1
    ro=np.arange(min(r1,t0)); S.S0=lse(C[d+ro]-lC(a-ro,d))+C[2]+lb
    ro=np.arange(r1,min(t0,m-1)); cn=C[d+ro+2]-lC(a-ro-2,d); S.S2=lse(cn+np.logaddexp2.accumulate((cn-L*ro)[::-1])[::-1])+1.01+2*lb
    s=S.s=np.arange(t0)[:,None]; u=S.u=np.arange(t0)[None,:]; S.ok=s+u<t0; mp=S.mp=np.where(S.ok,np.minimum(2*s+1,m-u),1); S.ph=L*(2*s+1-mp)+(mp<2*s+1)*2.0**(1-L)
    S.nu=u*log2(n)-lf(u); S.G=np.where(S.ok,S.La(0)-2*L*(s+u)+S.nu+1e-3,N); S.cache={}
  def La(S,x,a0=None,b0=None):
    sl=(slice(0,a0),slice(0,b0)); j=np.maximum(S.d+S.mp[sl]-x,0); return S.ph[sl]+S.C[j]-lC(np.maximum(S.a-S.u[:,sl[1]]-x,j),j)
  def pairs(S,low):   # returns lg sum_high La w2, max w2, V[omega]
    H=lse(S.G[S.ok&~low]); top=np.max(np.where(S.ok&~low,-2*S.L*(S.s+S.u)+S.nu,N))+1e-3
    a0=int(np.nonzero(low.any(1))[0].max())+1; b0=int(np.nonzero(low.any(0))[0].max())+1; low=low[:a0,:b0]; s,u=S.s[:a0],S.u[:,:b0]; d,a,C=S.d,S.a,S.C
    w1=-S.L*(s+u)+S.nu[:,:b0]+S.e; xs=np.unique(np.linspace(0,d+a0-1,S.GX).astype(int)); B0=np.where(low,S.La(0,a0,b0)+w1,N)
    LF=lf(np.arange(3*a)); sg=s+u; near={}; M={}; V=[]
    for x in xs:   # near[x][s,u]: partners with s'+u' <= s+u, s' >= x-d
        z=np.where(low&(s>=x-d),S.La(x,a0,b0)+w1,N); t=np.full(a0+b0,N); np.logaddexp2.at(t,sg.ravel(),z.ravel())
        near[x]=C[x]+z+np.logaddexp2.accumulate(t)[sg]+1+2*S.lmu; M[x]=B0-LF[np.maximum(a-x+1-sg,0)]+S.lmu
    for om in range(d+2*a0-1):
        c=min(om,a0-1)+1; j=2*om-s[:c]+1; base=C[j]+LF[j]; xe=np.maximum(d+s[:c]+np.minimum(sg[:c],c-1)-om+1,0); g=a-xe-2*om-u
        best=np.where(xe==0,N,np.minimum(near[0][:c],np.where(g>=0,B0[:c]+S.lmu+base-LF[np.maximum(j+g,0)]+LF[np.maximum(g,0)],-N)))   # x = xe: no near pair
        for x in xs[(xs>0)&(xs<=a-2*om)]:
            g=a-x-2*om-u; best=np.minimum(best,np.where(g>=0,np.maximum(near[x][:c],base+M[x][:c]+LF[np.maximum(g,0)])+1,-N))
        V.append(lse(best))
    return H,top,np.array(V)+S.le,(a0,b0)
  def err(S,l,D,w):   # l samples of degree D; w = 0: uniform
    ka=S.L*D
    if w:
        b=l.bit_length(); h=1<<(b-1); big=sum(1 for j in range(1,h) if j+h>l); tot=(2*big+l-big)/2**b; den=-(big*(b-1)+(l-big)*b); c0=w-1; wt=max(1,c0)
    else: tot,den,c0,wt=1,-1e-6,1,1
    E=lambda de,c:l*(np.log2((de+c*tot)/l)-ka)-den; p0=l*(log2(c0)-ka)
    def cut(G,tg):
        f=G.ravel(); o=np.argsort(f); i=np.searchsorted(np.logaddexp2.accumulate(f[o]),tg-1e-6); z=np.zeros(f.size,bool); z[o[i:]]=True; z[0]=True; return S.ok&z.reshape(G.shape)
    if S.h3 and not w:
        Eh=p0+E(2*S.d+3*S.t0,c0)+1+3*S.lb; hm=3; jj=np.maximum(0,S.d+2*S.s-D+1)+0*S.u; fe=jj<=S.a-S.u; jj=np.where(fe,jj,0)
        G2=np.where(S.ok,np.where(fe,S.C[jj]-lC(S.a-S.u,jj)-2*S.L*(S.s+S.u)+S.nu+1e-3,-N),N); low=cut(S.G,(-Eh-S.l0-3)/3)|cut(G2,-S.lb-1)|(S.ok&(-S.L*(S.s+S.u)+S.nu+S.e>min(-S.lmu-6,-S.le-2-log2(S.t0))))
        assert lse(G2[S.ok&~low])<=-S.lb-1 and np.max(np.where(S.ok&~low,-S.L*(S.s+S.u)+S.nu+S.e,N))<=-S.lmu-6
    else: Eh=E(S.d+2*S.t0-2,c0)+2*S.lb; hm=2; low=cut(S.G,(-Eh-S.l0-3)/2)
    th=low.tobytes()
    if th not in S.cache: S.cache[th]=S.pairs(low)
    H,top,V,sz=S.cache[th]; om=np.arange(len(V)); P=lse(V+p0+np.logaddexp2(1-S.L*om,np.where(om>0,l*log2(wt)+E(np.maximum(om-1,0),c0/wt),N)))
    T=[S.S0+E(S.r1,c0),S.S2+p0+E(S.d+2*S.t0-1,c0),hm*H+Eh,P,S.Bo+E(S.d+2*S.t0-2,c0),N if w else 1-ka/2]; S.dbg=(int(np.argmax(V-S.L*om)),round(-np.max(V+p0+1-S.L*om)),int(np.argmax(V)))
    g1=lse([N if S.rej else log2(l)-ka,S.g[2]+(S.Bo>N),-S.le-2 if hm==3 else N,-S.le,lse([S.g[0],S.g[1],log2(3)-S.lb,top])+S.lmu])
    return -lse(T),-g1,[round(-x) for x in T],sz
  def least(S,D,w):
    f=lambda x:S.err(x,D,w) if D else S.err(1,x,0); T=S.C[S.k]-lC(S.a,S.k); u=S.L*(D or 1); lo,hi=int(1.05*T/u),int(1.7*T/u)
    while f(hi)[0]<S.l0+.1: lo,hi=hi,int(hi*1.3)
    while hi-lo>1:
        mid=(lo+hi)//2
        if f(mid)[0]>=S.l0+.1: hi=mid
        else: lo=mid
    return hi,f(hi)
if __name__=='__main__':
    v=[float(x) if '.' in x else int(x) for x in sys.argv[1:] if '=' not in x]; o={x.split('=')[0]:int(x.split('=')[1]) for x in sys.argv[1:] if '=' in x}
    l2c=o.pop('need2',100*v[8])/100; S=ST(*v,h3=o.pop('h3',0),rej=o.pop('rej',0))
    if S.t0 is None: sys.exit('a too small')
    lg=lambda z:(lambda b:b+log2(z>>b))(max(0,z.bit_length()-60)); f=c=1; dv=0   # tables against exact integers
    for i in range(1,3*S.a): f*=i; c=c*(S.n-i+1)//i; dv=max(dv,abs(lg(f)-float(lf(i))),abs(lg(c)-S.C[i]))
    assert dv<1e-7   # a term adds < 20 table entries below 2^18, a sum has < 2^20 terms: total error < 1e-3 bit
    if 't' in o:     # check a given t (one sample) or number of samples
        z=o.pop('t'); S.least=lambda D,w:(z,S.err(z,D,w) if D else S.err(1,z,0))
    x,(b0,b1,T,sz)=S.least(o.get('D',0),o.get('w',0)); s0=min(ceil((S.l2+4+ceil(S.e))/S.L),S.Dp)-1; b2=-log2(3.02*2.0**-S.lmu+2**(S.e-S.L*(s0+1)))
    print(f"t0 {S.t0} rho1 {S.r1} {'samples' if o else 't'} {x} bits/k {x*S.L*o.get('D',1)/S.k:.2f} eps1 {b0:.1f} (S0,S2,H,P,B {T}, low {sz}, {S.dbg}) gamma1 {b1:.2f} gamma2 {b2:.2f} s0 {s0}")
    if b0<S.l0+.1 or b1<S.l1 or b2<l2c: sys.exit('FAIL: below target')
    if not o and gcd(x,S.L)>1: sys.exit('holds, but the layer needs gcd(t,L)=1: round t up (safe)')
