# Round errors and security bits: state leaf (S), row leaf (R) by K, and query rounds of the batch proof's opening.
from math import comb, log2, e
def bits(eps,b,l,K,lW,seal,r=4,inner=0):
    # Q=T=2^x before normalisation; T counted r times
    # inner=1 adds a 256-bit hash inside the statement, attacked for the extractor's time at t_E=T
    def kap(x):
        s=4*K*sum(2**(x-eps[i]-b[i]) for i in range(r))
        T=r*2**x; M1=4*(K*l+1); Mi=8*(r-1)*K-1
        t1=T*(1+M1*2**(x-b[0])); t2=T*(1+2**(x-b[0])+sum(Mi*2**(x-b[i]) for i in range(1,r)))
        return s+(t1+8*t2)*sum(2**-w for w in lW)+2**(x-seal)+4*2**(2*x-256)+inner*(t1+M1*2**(2*x))*2**-126.5
    lo,hi=10,140
    for _ in range(60):
        m=(lo+hi)/2
        if kap(m)>.5: hi=m
        else: lo=m
    return round(lo,2)
def S(t,SZ,K1,s,words,g):
    D=108+t;M=t*SZ;a=D-1+s;nb=-(-(words-72)//72)
    ep=[1152-log2(nb)-log2(comb(M,D+1))+log2(comb(a,D)),128-log2(127),128-log2(2*K1+128),-t*log2(a/M)]
    print('S',t,M,a,nb,[round(x,2) for x in ep],[round(x+y,2) for x,y in zip(ep,g)],'bits',bits(ep,g,M,1,[126.5],128),'with a 256-bit statement hash',bits(ep,g,M,1,[126.5],128,inner=1))
S(16,1024,516,8,800,[0,8,11,17]); S(14,4096,1032,128,1312,[0,8,12,19])
n=65536;k=512;r=93;w=376;a=861
e1=-(94*(log2(w)-64)+log2(comb(n,k+2*r+1))-log2(comb(a-94,k+r)))
ep=[e1,128-log2(max(16*r+156+26+1,156+179+256+2*r+2,52+1599)),128-log2(64*r+512+2*r+2),-16*log2((a-1)/n)]
print('R',[round(x,2) for x in ep])
for K in (1,11,15):
    kk=K+1; Wk=log2(kk/e)+256*(1-1/kk)-1-1/kk if K>1 else 126.5
    print(K,round(Wk,2),[bits(ep,[0,0,0,16],n,K,[254.5,Wk],s) for s in (128,122.7,112)],'ext',round(log2(4*4*(K*n+1)),2),'with a 256-bit statement hash',bits(ep,[0,0,0,16],n,K,[254.5,Wk],128,inner=1))
for rate,nn,t,g in ((.5,327680,266,18),(.25,40960,166,16),(.125,10240,135,16)):
    print(rate,round(-t*log2((1+rate)/2+1/nn)+g,2),round(128-log2(nn+3),2))
