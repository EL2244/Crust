#!/usr/bin/env python3
# Cost model of the checked reads: one-word rule, one geometry a table. V = several entries a pass, VB = one entry a pass.
# Tables: F files, Lf note leaves, Ix index, Bd bundles. The server's rates, for 32 queries a scan, are read from reads/server_rates.out
# A day row gives notes held and costs at 1 and 3 sessions; near: Lf and Ix cover 1.5 gaps between sessions; first x: server work of the first session of an epoch over a later one
# Where private reads would move more bytes than the table holds, the wallet downloads the table and the server does no PIR work.
# This is why, at 1 payment a second, 1,000 notes cost the server less than 128.
import os,re
from math import sqrt,ceil,log2
AC=int(os.environ.get('AC',4)); LB=32*(AC+1); IB=8.33*AC   # actions a payment; leaf and index bytes
RATE,PK,BYTE,BLK=map(float,re.search(r'rates: scan (\S+) bytes/s, packing (\S+) bytes.*build (\S+) s/byte and (\S+) s/block',open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'reads','server_rates.out')).read()).groups())
n=2048; KEY=98304; EP=3.556; YR=102.7; BB=60+32+64*AC+64   # BB: bytes of a bundle with a 64-byte memo
def geo(S,m,edge):
    f=8/7 if S/(m-edge)>2**18.3 else 1
    return max(ceil(S/(m-edge)),2**15),m*f
def V(S,m,edge,g,G,ro=0,first=1,cap=16e3):
    if g==0: return (0,0)
    N,mm=geo(S,m,edge); by=wk=0; r=g
    while r>0:
        K=ceil(min(r,G)*mm/n); by+=N*3.375+ceil(K/64)*KEY+K*n*1.5; wk+=K*(N*n+PK); r-=G
    by+=first*(ceil(min(g,G)*mm/n)*n*4+N*ro+cap)
    return (by,wk) if by<S else (S*first,0)
def VB(S,m,edge,g,G,ro=0,first=1,cap=16e3): return V(S,m,edge,g,1,ro,first,cap)
def best(f,S,edge,g,G,ro,ms): return min(ms,key=lambda m:sum(a*b for a,b in zip(f(S,m,edge,g,G,ro),(1,1e-5))))
add=lambda *x:tuple(map(sum,zip(*x))); mul=lambda k,x:(k*x[0],k*x[1]); F=lambda x:'%.2fMB %.2fs'%(x[0]/1e6,x[1]/RATE)
if __name__=='__main__':
  for tps in (1,100,50000):
    E=4096*75*tps; nk=AC*E; w=(258-log2(nk))/8; SF=nk*w
    for f,nm in ((V,'V'),(VB,'VB')):
        mF=best(f,SF,1250,8,4,1.25,[3*w*2**k+1250 for k in range(3,16)]); mL=best(f,E*LB/2,256,4,4,0,[32*2**k+256 for k in range(4,16)])
        mI=lambda S:best(f,S,200,8,8,1.25,[8.3*2**(k/2)+200 for k in range(10,36)])
        fi=lambda g,first=1:f(SF,mF,1250,g,4,1.25,first); lf=lambda tx,g,first=1,m=mL:f(tx*LB,m,256,g,4,0,first,0); ixx=lambda tx,g,first=1:f(tx*IB,mI(tx*IB),200,g,8,1.25,first)
        print('==',tps,nm,'F m %d N %d; Lf m %d N %d; Ix m %d N %d'%(mF,geo(SF,mF,1250)[0],mL,geo(E*LB,mL,256)[0],mI(E*IB),geo(E*IB,mI(E*IB),200)[0]),'file',[(g,F(fi(g))) for g in(1,4,8,16,128)])
        def day(s,u,gF,r0,near=0):
            ph=[E*(i+.5)/16 for i in range(16)] if not near else [86400*tps/s*1.5]
            mm=mL if not near else best(f,ph[0]*LB,256,4,4,0,[32*2**k+256 for k in range(4,16)])
            ses=mul(1/len(ph),add(*[add(ixx(t,u),lf(t,4,1,mm),ixx(t,4,0),mul(r0-1,add(lf(t,4,0,mm),ixx(t,4,0))),(70e3 if not near else 40e3/s,0)) for t in ph]))
            cl=add(fi(gF),mul(r0-1,fi(4,0)))
            if not near: cl=add(cl,ixx(E,u),lf(E,4),mul(r0-1,add(ixx(E,4,0),lf(E,4,0))),(140e3,0))
            lag=(0,0) if near else add(mul(min(1,.444*s),ixx(E,4,0)),mul(.111*s,add(ixx(E,u),lf(E,4),ixx(E,4,0),(140e3,0))))  # look-ups during the lag
            return add(mul(s,ses),mul(1/EP,add(cl,lag))),ses,cl
        for lab,a in (('8',(8,8,1)),('8 near',(8,8,1,1)),('8, 16 file reads, 2 turns',(8,16,2)),('32',(32,32,1)),('128',(128,128,1)),('1000',(1000,1000,1))):
            d=[day(s,*a) for s in(1,3)]; print('  day',lab,F(d[0][0]),F(d[1][0]),'session',F(d[0][1]),'padded year',F(mul(YR,d[0][2])),'first x%.1f'%(1+d[0][2][1]/max(d[0][1][1],1)))
        bd=lambda tx:f(tx*BB,best(f,tx*BB,400,2,2,0,[BB*2**k+400 for k in range(0,14)]),400,2,2,0,1,0)
        own=lambda s:add(mul(s/16,add(*[bd(E*(i+.5)/16) for i in range(16)])),mul(1/EP,bd(E)))
        print('  day 8 with 2 bundles a turn',*[F(add(day(s,8,8,1)[0],own(s))) for s in(1,3)],'padded year',F(mul(YR,add(day(1,8,8,1)[2],bd(E)))))
        print('  sleep-year files',[(g,F(mul(YR,fi(g)))) for g in(1,8,16,128)],'F8+Lf4',F(mul(YR,add(fi(8),lf(E,4),(140e3,0)))),'Lf1',F(lf(E,1)),'Ix1',F(ixx(E,1)))
        for t,S,m,e,G in (('F',SF,mF,1250,4),('Lf',E*LB,mL,256,4),('Ix',E*IB,mI(E*IB),200,8)):
            G=G if nm=='V' else 1; N,mm=geo(S,m,e); K=ceil(G*mm/n); print('  build',t,'K',K,'%.0f s %.2f us; store/y %.0f GB'%(K*(N*n*BYTE+BLK),K*(N*n*BYTE+BLK)/E*1e6,YR*K*(N*n+67e6)/1e9),end=';')
        b=0
        for i in range(16):
            t=E*(i+.5)/16
            for S,m,e,G in ((t*LB,mL,256,4),(t*IB,mI(t*IB),200,8)):
                G=G if nm=='V' else 1; N,mm=geo(S,m,e); b+=ceil(G*mm/n)*(N*n*BYTE+BLK)/16
        print('\n  snapshot %.1f s: every 8 blocks %.0f us (%.2f cores); every 64 blocks %.0f us'%(b,b/(600*tps)*1e6,b/600,b/(4800*tps)*1e6))
