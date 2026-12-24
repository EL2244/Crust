#!/usr/bin/env python3
"""Figures of proofs/adaptive-graupel.md: the Renyi cost of Lemma 2(d).

Run: python3 adaptive-graupel-cost.py
Two controls must fail: the whole shift paid at each corruption, and rounded centres against the factor for exact ones.
"""
from math import log2, exp, pi, sqrt, comb, log
def sm(s): return 2*sum(exp(-2*pi*pi*s*s*j*j) for j in range(1,6))
def lg(x): return log2(x) if x>0 else float('-inf')
a=4096; K=128; N=2.0**60
def chi_conv(s,k):   # real sum of k draws against one Gaussian density (Sum)
    x=k*sm(s)+sum(sm(s*sqrt(i/(i+1))) for i in range(1,k)); return x
def leg1(s,order):   # real -> conditional chain at width s, per value, worst k<=K: total step + each reveal
    best=0
    for k in range(1,K+1):
        c=(chi_conv(s,k)+sm(s*sqrt(k)))**2
        for m in range(k,1,-1):
            c+=(sm(s)+chi_conv(s,m-1)+chi_conv(s,m)+sm(s*sqrt((m-1)/m)))**2
        best=max(best,c)
    return order*best/2*1.001
def leg3(s,v,order,extra):  # chain with no hidden part -> chain with a hidden normal part of deviation v
    best=0
    sk=lambda m: sqrt(m*s*s-v*v)
    for k in range(1,K+1):
        cum=sm(sk(k))+sm(s*sqrt(k))+extra; c=cum**2
        for m in range(k,1,-1):
            new=cum+sm(s*sk(m-1)/sk(m))+sm(s*sqrt((m-1)/m)); c+=(cum+new)**2; cum=new
        best=max(best,c)
    return order*best/2*1.001
def shift(s,err,L,order):  # telescoped shift; the chain draws and updates at one centre, and each rounded centre is off by at most 2/L
    best=(err+2/L)**2+4*(K-1)/L**2
    w=s/sqrt(2); corr=1+w*w*(2*pi)**2*2*sm(w)*1.01
    return order*best/(2*s*s)*corr
def total(p, telescope=True):
    q=p/(p-1); o1=p*a; a2=q*(a-1/p); o2=q*a2; o3=p*(a2-1/q)
    c1=(a-1/p)/(a-1); c2=(a2-1/q)/(a2-1)
    vals=[('y1',7887.62,2**-98.5,2.0**43,1280*N),('y2',1315.04,2**-98.5,2.0**45,1536*N),
          ('v',2.00172,2**-55.14,2.0**55,N),('z',2.00172,2**-114.82,2.0**55,1280*N),('lock',4.250945,2**-43.63,2.0**54,2**14*N)]
    t1=t2=t3=0; rows=[]
    for n,s,e,L,cnt in vals:
        l1=leg1(s,o1)*cnt; l2=shift(s,e,L,o2)*cnt
        if not telescope: l2=o2*K*(e+2/L)**2/(2*s*s)*cnt   # control: pay the full shift at each of K steps
        l3=leg3(s,1.5*2**11/769,o3,sm(1.5))*cnt if n=='lock' else 0
        rows.append((n,round(lg(l1),2),round(lg(l2),2),round(lg(l3),2))); t1+=l1;t2+=l2;t3+=l3
    theta=2**-99*2**81.3*(o1/(o1-1))
    tot=c1*(t1+theta)+c2*t2+t3
    return rows,lg(tot)
if __name__=='__main__':
    r,t=total(16); print('rows (log2: ratio leg, shift leg, hidden-part leg)',r); print('ln F1 <= 2^%.3f'%t, 'PASS' if t<-5.42 else 'FAIL')
    r,t=total(16,False); print('control, no telescoping: 2^%.3f'%t, 'PASS' if t<-5.42 else 'FAIL')
    print('static lock shift at order 2a: 2^%.3f (static proof: under -5.43)'%lg(2*a*2**74*(2**-43.63)**2/(2*4.250945**2)))
    s=4.250945; v=1.5*2**11/769; s1=sqrt(s*s-v*v); s2=sqrt(2*s*s-v*v); print('lock widths s1 %.4f last reveal %.4f log2 sm %.2f'%(s1,s*s1/s2,lg(sm(s*s1/s2))))
    print('T, N, log2 binom(N,T-1), log2 of the sum of binom(N,j) over j < T, log2 T, bytes of the gate for one session')
    for T,n in [(2,3),(3,5),(7,10),(17,25),(67,100)]:
        print(T,n,'%.1f %.1f %.1f'%(log2(comb(n,T-1)),log2(sum(comb(n,j) for j in range(T))),log2(T)),32*(T-1))
    print('true shares after late corruption: T, N, log2 binom(N,T), bound with 5, 6, 8, 10 claims, resharing term over Q_h')
    for T,n in [(17,25),(67,100),(64,128),(65,128)]:
        k=log2(comb(n,T)); p=log2(231024641)
        print(T,n,'%.1f'%k,' '.join('%.2f'%(k-c*p) for c in (5,6,8,10)),'%.1f'%(k-237.7))
    # the terms of Theorem A that are no advantage, at Q_h = 2^128
    Qh=2.0**128; e0=2**-130.9+Qh*Qh*2.0**-511+2**-250.9; e1=Qh*(2.0**-256+2.0**-316)+Qh*Qh*2.0**-513+2**-256.9
    inner=(exp(2**-5.42)*(e1+2**0.115*(2.0**-199)**(449/450)+2**-136.7))**(1-1/4096); seeded=Qh*2.0**-256/0.9924
    ad=Qh*(2*2.0**-256+2.0**-315)+2.0**-376; st=Qh*2.0**-256
    print('Theorem A at Q_h = 2^128: 2^%.2f, static with one key search 2^%.2f; with a seeded dealer 2^%.2f and 2^%.2f'%(lg(e0+inner+ad),lg(e0+inner+st),lg(e0+inner+ad+seeded),lg(e0+inner+st+seeded)))
    # the prices of the three theorems on whole runs in lean/Graupel/Adaptive, at orders 65536, 4682 and 65536
    n=65536; mid=4682; gap=lambda s: 2*sm(s)/(1-sm(s)); sec=lambda g: n*(n-1)/2*g*g*exp(n*g)   # a ratio 1+g, and its moment less 1
    slope=lambda w: 4*pi*sum(j*exp(-2*pi*pi*w*w*j*j) for j in range(1,6))/(1-sm(w))
    legs=[0,0,0]; rounded=0
    for s,e,M,cnt in [(7887.62,2**-98.5,2.0**43,1280*N),(1315.04,2**-98.5,2.0**45,1536*N),(2.00172,2**-55.14,2.0**55,N),(2.00172,2**-114.82,2.0**55,1280*N),(4.250945,2**-43.63,2.0**54,2**14*N)]:
        legs[0]+=cnt*K*sec(2*sum(gap(s*sqrt(i/(i+1))) for i in range(1,K)))/(n-1)
        legs[1]+=cnt*(mid*(mid-1)*e*e/(2*s*s)+K*2*mid*e*slope(s/sqrt(2)))/(mid-1)
        r=e+2*K/M; rounded+=cnt*(mid*(mid-1)*r*r/(2*s*s)+K*2*mid*r*slope(s/sqrt(2)))/(mid-1)
    s=4.250945; v=1.5*2**11/769; L=lambda m: sqrt(m*s*s-v*v); kap=2.0**-59
    drift=lambda m: sum(gap(L(j))+gap(L(j+1))+gap(s*L(j)/L(j+1)) for j in range(m,K))
    legs[2]=2**14*N*(sec(kap)+sum(sec(2*(drift(m)+kap)) for m in range(1,K)))/(n-1)
    print('prices in Lean, exact Gaussians: legs 2^%.1f, 2^%.2f, 2^%.1f; power %.6f against %.6f'%(lg(legs[0]),lg(legs[1]),lg(legs[2]),(1-1/n)**2*(1-1/mid),1-1/4096))
    for name,x,F in [('exact',sum(legs),1.014),('rounded',legs[0]+rounded+legs[2],1.02),('control, rounded',legs[0]+rounded+legs[2],1.014)]:
        print('sum of the legs, %s centres: 2^%.2f, factor %.4f against %.3f'%(name,lg(x),exp(x),F),'PASS' if exp(x)<F else 'FAIL')
