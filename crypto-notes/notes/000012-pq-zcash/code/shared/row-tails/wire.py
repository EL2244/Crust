#!/usr/bin/env python3
# wire.py < shapes : long form and exact law of the short wire (32-byte nodes, 942-byte accumulator), by dynamic programming over trees; chance over the cap
import sys,re
from math import comb,log2
from functools import lru_cache
import numpy as np
lgc=lambda x:(x-1).bit_length()
def conv(a,b): return np.convolve(a,b)
def add(a,b):
    if len(a)<len(b): a,b=b,a
    a=a.copy(); a[:len(b)]+=b; return a
def shift(a,k): return np.concatenate([np.zeros(k),a])
@lru_cache(None)
def sub(m,q):  # law of siblings sent inside a subtree with m leaves present (left filled), q>=1 uniform points in it
    if m==1: return np.array([1.])
    h=lgc(m); L=1<<(h-1); Rr=m-L; p=L/m; out=np.zeros(1)
    if q==1 and Rr==L: return shift(np.array([1.]),h)
    for a in range(q+1):
        w=comb(q,a)*p**a*(1-p)**(q-a)
        if w<1e-30: continue
        if a==0: x=shift(sub(Rr,q),1)
        elif a==q: x=shift(sub(L,q),1)
        else: x=conv(sub(L,a),sub(Rr,q-a))
        out=add(out,w*x)
    return out
@lru_cache(None)
def grp(tops,hh,q):  # tops nodes of height hh, all sent unless met
    if q==0: return shift(np.array([1.]),tops)
    if tops==1: return sub(1<<hh,q)
    out=np.zeros(1)
    for a in range(q+1): out=add(out,comb(q,a)*.5**q*conv(grp(tops//2,hh,a),grp(tops//2,hh,q-a)))
    return out
def model(s):
    cap=None
    if '=' in s: cap,s=s.split('='); cap=int(cap)
    s=s[2:] if s.startswith('3:') else s
    m=re.match(r'^([\d,]+)(?:/([\d,]+))?(?:~([\d,]+))?(?:!([\d,]+))?(?:\^[\d,:]+)?(?:%([\d,]+))?',s); L=lambda x:list(map(int,x.split(','))) if x else None
    a=L(m[1]); b,Rw,zk,salt,k1=a[0],a[1],a[3],a[4],a[6]; lv=[a[i:i+4] for i in range(7,len(a),4)]; pin,ns,ge,row=L(m[2]),L(m[3]),L(m[4]),L(m[5])
    w=4+3*(63+2*(b+8)+6+16+64+2*lv[0][0])+(Rw+10+15 if zk else 0)+lv[0][2]*(Rw+(3+salt if zk else 0)); t1=lv[-1][2]; ka=lv[-1][0]
    c,e,tau=3,4,5; H=lambda k,lm:3*(c*tau+2*lm+-(-k>>lm))
    if row:
        w+=H(row[0],row[1])+5+6*ka+(t1<<ka)
        if len(row)==3: N=k1+c*(1<<row[2])+e-1; w+=3+H(k1,row[2])+N+1+6*lgc(N); drop=t1
        elif len(pin)==4: el,A,mm,_=pin; k2=k1+(3<<mm)-1; w+=3*el+6*mm+3*(k1>>mm)+k2+1+2*t1+6*max(ka,lgc(k2)-mm); drop=3*t1
        else: rho,A,mm=pin; k2=k1+(3<<mm)-1; g=k1+rho-1; w+=g+6*mm+3*(k1>>mm)+k2+1+6*(ka+lgc(max(g,k2))-mm); drop=2*t1
    else:
        for v in lv[1:]: w+=5+6*v[0]+v[2]*(3<<v[0])
        w+=3*(len(lv)-2)
        if pin: rho,A,mm=pin; k2=k1+(3<<mm)-1; g=k1+rho-1; w+=g+6*mm+3*(k1>>mm)+k2+1+6*(lgc(3<<ka)+lgc(max(g,k2))-mm); drop=2*t1
        else: w+=3+3*k1+1+6*lgc(k1); drop=3*t1
    lng=w; law=np.array([1.])
    for l,(k,d,t,g) in enumerate(lv):
        if not ns: lng+=4*t*d; law=shift(law,t*d)
        elif not ge: n=ns[l]<<d; lng+=4*t*lgc(n); law=conv(law,sub(n,t))
        else:
            G=ns[l]>>ge[l]; cs=[0]*G
            for j in range(t): cs[((j+1)*G-1)//t]+=1
            lng+=4*(t*(d-1)+2*ns[l])
            for x in cs: law=conv(law,grp(2<<ge[l],d-1,x))
    base=8*(w-drop)+17*54+24; by=base+32*np.arange(len(law)); mean=(law*by).sum(); sd=((law*(by-mean)**2).sum())**.5; cum=np.cumsum(law); q99=by[np.searchsorted(cum,.99)]
    r='long %d mean %.0f sd %.0f q99 %d (+%.0f)'%(8*lng+1320,mean,sd,q99,q99-mean)
    if cap: p=law[by>cap].sum(); r+=' cap %d over %.4f eight tries 2^%.1f'%(cap,p,8*log2(p))
    return r
if __name__=='__main__':
    for ln in sys.stdin:
        name,s=ln.split()
        if '~' in s: print(name,model(s))
