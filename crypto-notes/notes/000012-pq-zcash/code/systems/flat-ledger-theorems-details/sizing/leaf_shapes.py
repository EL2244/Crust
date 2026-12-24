#!/usr/bin/env python3
# Size model of the six-round wallet proof, used by signer_prices.py. Decoding bounds: U = unique decoding, C = the cube-root bound.
# The fields s (proving, seconds) and chk (Check, ms) are estimates from assumed unit costs. The page quotes neither.
from math import log2,ceil,sqrt,floor
Q=128
def line(reg,n,k,a):
    "log2 of the number of bad challenges on a line at agreement a, or None; L = list size"
    D=k-1
    if a*a<=n*D: return None
    L=n*(a-D)//(a*a-n*D)
    if reg=='U': return (log2(n),1) if 2*a>=n+k else None
    if reg=='C':
        rho=D/n; eta=(a/n)**3-rho
        if eta<=0: return None
        s=rho+eta; return (log2(n*(1-sqrt(s))/eta+2/(eta*(s**(1/3)-sqrt(s)))),L)
l,j,sb,lgn,b,bl,m1,m2=3,1,16,16,16,20,64,32   # sumcheck stages, tables, bits per symbol, log2 of the length, grinding bits (rounds, last), strips, places
def shape(calls,reg,mu,lam,ports,x0):
    cb={'U':112,'C':128}[reg]   # bits of a proximity coefficient (s = cb/sb combinations)
    b1=18 if reg=='U' and lam>112 else b
    rows=4*calls; M=ceil(rows/j/m1)
    ms=[m1,m2,ceil(M/m2)+1]
    cells=j*m1*m2*(ms[2]-1); Dm=sum(m-1 for m in ms)
    for t in range(20,400):
        tp=ceil(t/mu); k0=x0+tp; k=mu*k0; s=mu*((1<<lgn)//(t*mu)); n=s*t
        if Dm>k0 or t>k0-128 or k+128*mu>n: return None
        a=floor(n*2**(-(lam-bl)/t))+1          # ((a-1)/n)^t <= 2^-(lam-bl)
        if a<k+128*mu: continue
        r=line(reg,n,k,a)
        if r is None: continue
        e1=-log2(2**(r[0]-cb)+r[1]*5*2.0**-Q)
        if e1+b1<lam-.01: continue
        break
    else: return None
    pk=cb//sb; By=sb//8
    w=ceil(cells/(sb*mu))+ceil((j+1+5*l)*128/(sb*(mu-1)))+2+pk
    if reg=='U': a=(n+k+1)//2
    dep=ceil(log2(s)); P=[16*(5*(m-1)+1) for m in ms]
    wd=[ports+64+32,cb//8*k+P[0]]+P[1:]+[16*(j*k0+Dm),By*(k+128*mu)]
    col=By*w+32; body=sum(wd)+t*(col+64*dep)
    cc=sum(ceil((x+9)/136)+1 for x in wd)+t*(ceil((col+5)/136)+dep)+t-1
    eps=[e1]+[Q-log2(5*(m-1)) for m in ms]+[Q-log2(k0-1+j),t*log2(n/(a-1))]
    c=cells/4
    ms_=1.1*(c*(2.12+2.04+.83+.25+.52*cb/128)/1e3+5*j*ms[-1]/90+.33e-6*n*w*By+.045e-3*t*w*By)+36e-6*((l+1)*2**b+2**b1+2**bl)
    chk=.11e-3*cc+.029e-3*c+20e-9*By/2*w*128*mu*t+.03*pk*By/2*n/65536+.2*j+.5
    return dict(B=body,b1=b1,reg=reg,mu=mu,n=n,k=k,k0=k0,a=a,t=t,L=r[1],w=w,ms=ms,eps=[round(x,2) for x in eps],KB=round(body/1e3),calls=cc,s=round(ms_/1e3,2),MB=round((n*w*By+1500*c)/1e6),chk=round(chk,1))
