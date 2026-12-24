#!/usr/bin/env python3
# Row counts, code parameters, bytes, verifier hash calls and round errors of the seven-round wallet proof (S1), whose multipliers are polynomials with products of three challenges as coefficients.
# eps lists the round errors in bits. The first can exceed its target by far (175.2 in one line) where the condition A >= k + 3r, and not the target, sets A.
from math import lgamma,log,log2,ceil
from functools import lru_cache
lC=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
dep=lambda t,ln:[ln-((t+q).bit_length()-1) for q in range(t)]      # strata = heap nodes t..2t-1
qb=lambda t,a,ln=16:sum(dep(t,ln))-t*log2(a/t)
cl=lambda b:b//136+1
dN,dF=29,28      # depths of an era's note tree and of a file
def counts(n,K):
    cell=2+n*(11+10+dN)+n+(n+2)+1+126; rd=n*K*(4*(3+dF)+1); sig=770*122+413*8+1
    blocks=13+(n>=8)+ceil(n*K/64)      # twelve for chains, one (two from n = 8) for all else but reads, 64 reads a block
    return cell,rd,sig,4*cell+2*n+ceil((3*n+4)/8)+rd+sig,blocks
@lru_cache(None)
def front(k,mu,lam,g1=16,g=20):
    n=1<<16;out={};bits=32-log2(3)
    for rho in range(64,2*k,16):
        r=rho-1;A0=k+2*r+1;lo=max(A0,k+3*r);hi=int(n*.7)
        if lo>=hi:break
        base=-bits*rho+lC(n,A0);lo0=lo
        if base-lC(hi-rho,k+r)>-(lam-g1):continue
        while lo<hi:
            m=(lo+hi)//2
            if base-lC(m-rho,k+r)<=-(lam-g1):hi=m
            else:lo=m+1
        th=max(lo,k+r+128*mu)-1;t=8
        while qb(t,th)+g<lam:t+=1
        out.setdefault(t,(rho,lo,th,-(base-lC(lo-rho,k+r))))
        if lo==lo0:break
    return sorted((t,)+v for t,v in out.items())[:12]
def shape(G,n,lam,mus,port=None):
    # G groups of 64 rows
    best=None;port=17088+64*(2*n+1)+32*(n+1) if port is None else port
    for mu in mus:
        m2=32 if G/32+1<=256 else 64;m3=ceil(G/m2)+1;el=[316,5*(m2-1)+1,5*(m3-1)+1];Gp=m2*(m3-1);fix=9+(30 if m3<=256 else 80)+9
        for k0 in (1664,1728):
            k=k0*mu
            for t,rho,A,th,e1 in front(k,mu,lam):
                if ceil(t/mu)+fix>k0-1600:continue
                R=ceil(64*Gp/(16*mu))+ceil(8/(mu-1))+4
                w=[4*(k+rho-1)]+[16*(e-1) for e in el]+[16*k0,2*(k+128*mu)]
                pa=sum(dep(t,16));body=32+port+sum(w)+t*(2*R+32)+64*pa+4*(len(w)+1)
                calls=cl(64+port+64*t)+sum(cl(x+4) for x in w)+t*cl(2*R+36)+pa+2*n+1
                eps=[e1,128-3]+[128-log2(e) for e in el]+[128-log2(k0+16*(rho-1)),qb(t,th)]
                x=(body,calls,dict(mu=mu,k0=k0,t=t,rho=rho,A=A,th=th,R=R,m3=m3,encMB=round(2*R*65536/1e6),eps=[round(e,1) for e in eps]))
                if best is None or x[0]<best[0]:best=x
    return best
if __name__=='__main__':
    print('# counts n K: cell calls, read rows, signature rows, rows, blocks; calls laid')
    for n in(2,4,8,16):
        for K in(64,128,256,512):
            c=counts(n,K);print(n,K,c,c[4]*2048)
    print('# bits, blocks: bytes, calls, parameters at packing 4, then at the best packing')
    for lam in(114,102):
        for B in(15,17,21,29,45,78,142):
            for mus in((4,),(2,4,8)):print(lam,B,shape(128*B,{45:4,78:8,142:16}.get(B,2),lam,mus))
    print('# at 114 bits, K = 128, 256, 512: blocks')
    for nm,Bs,port in(('no signature',(5,9,17),416),('SHAKE256',(21,29,45),None)):
        for B in Bs:
            for mus in((4,),(2,4,8)):print(nm,B,shape(128*B,2,114,mus,port))
