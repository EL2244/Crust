"""Round errors, verifier calls, bytes, survival under defectors and break-even sizes of the batch proof."""
from math import ceil, comb, floor, lgamma, log, log2, sqrt
lb=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
k=kap=2**14; m=25; t2=101; e2=6; g1=20; nmax=2048; gmax=128; glue=12096
rows=lambda n,G,s:[ceil(n*(k+s)/kap)]+[ceil(n*l/kap) for l in (64,512,128,64,192,64)]+[ceil(G*k/kap)]
def bits(t,cp,e,g,s,seeded):
    """log2 of the round errors at n = nmax slots and gmax groups; g ground bits beyond log2 of the group count"""
    N=t*cp*3**e; N2=t2*3**e2; D=kap-1
    print('N',N,'bits/query %.3f'%log2(N/(k+2*s)),'Johnson %.3f'%(log2(N/k)/2),'salt MB %.1f'%(88*N/1e6))
    pin=(log2(nmax)+(s+1)*log2(m+3) if seeded else nmax)+lb(N,k+2*s+1)-64*(s+1)
    A=floor(N2*2**(-(128.1-g1)/t2)); a=A/N2; rm=D/N2; eta=a-sqrt(rm); mm=max(ceil(sqrt(rm)/(2*eta)),3); E=8/3*N2*(mm+.5)**3/rm  # after 2026/2056
    L=N2*(A-D)//(A*A-N2*D); print('oracle length',N2,'agreement',A,'varsigma %.4f'%eta,'multiplicity',mm,'log2 exceptions %.2f'%log2(E),'list',L)
    R=rows(nmax,gmax,s); nu=ceil(log2(nmax))
    er=dict(ood=L*(L-1)/2*(max(R)+kap),tau=19*nmax,z=nmax*L*512,sigma=nmax*L*max(196,glue),r=nmax*(2*m*L+m*N),gamma=gmax*nu*L,mu=L*(nu+2),d=L*(66+t+gmax),fold=E+2*L)
    print('pin %.1f'%pin,{x:round(log2(v)-192,2) for x,v in er.items()},'positions %.2f'%(-g-t*log2(N/(k+2*s))),'oracle positions %.2f'%(-g1+t2*log2(a)),'largest oracle',max(R))
def cost(n,G,s,seeded,t=20,cp=205,e=5,other=246):
    """verifier calls and bytes; other = shared transcript and cap-path calls, as counted by the prover (calls.out)"""
    R=rows(n,G,s); w=[R[0]]+[3*x for x in R[1:]]
    orc=t2*sum(max(1,ceil((x-4)/8))+e2 for x in w)+8*ceil((t2-1)/2)
    f=0
    while 3**f<cp:f+=1
    per=t*(5+e+.5)+1/2+1/64+6/8; xof=ceil((s+1)/4) if seeded else 4*(s+1)
    pb=t*(232+64+64*e)+32+48+1
    sh=t2*(8*sum(w)+8*64*e2)+24*kap+t*64*f+9*32+24*(66+2*ceil(log2(sum(R))))+80
    up=32*t*cp+8*(k+s)+24*(768+192+51+k)+(t+3)*(232+64+64*e)
    return dict(slot=per,oracles=orc,final=3*kap//8,pin=xof,calls=per*n+orc+3*kap//8+xof+other,slot_bytes=pb,shared_bytes=sh,bytes=pb*n+sh,upload=up)
if __name__=='__main__':
    for a in ((20,205,5,17,2350,0),(20,205,5,18,2530,1),(30,108,4,17,1605,0)): print('t, caps, height, ground, s, seeded',a); bits(*a)
    for a in ((128,16,2350,0),(128,128,2350,0),(128,128,2530,1),(16,16,2530,1,20,205,5,236),(256,32,1605,0,30,108,4,308)):
        c=cost(*a); print('n, G, s, seeded',a[:4],{x:round(v,1) for x,v in c.items()},'per slot: calls',round(c['calls']/a[0]),'bytes',round(c['bytes']/a[0]))
    print('survival, n=128, groups of 8:',[(d,round(comb(127-d,7)/comb(127,7),2)) for d in (8,16)],'independent 1%% loss %.2f'%.99**7)
    for nm,G,s,sd in (('groups of 8, full pin',lambda n:ceil(n/8),2350,0),('groups of 1, seeded pin',lambda n:n,2530,1)):
        print('break-even against separate proofs of 1263 calls, 76344 bytes;',nm,[next(n for n in range(2,129) if cost(n,G(n),s,sd)[x]/n<y) for x,y in (('calls',1263),('bytes',76344))])
    c0,c1,dead=cost(128,16,2350,0),cost(2048,16,2350,0),2048-128
    calls=c1['calls']-dead*20*(5+5); size=c1['bytes']-dead*20*(232+64+64*5-32)  # a dead slot shows one cap per position, and no leaf or path
    print('flooding, 128 live slots of 2048: per live slot: calls',round(calls/128),'bytes',round(size/128),'per dead slot: calls %.1f'%((calls-c0['calls'])/dead),'bytes',round((size-c0['bytes'])/dead))
    o0=t2*(ceil((rows(128,16,2350)[0]-4)/8)+e2)+ceil((t2-1)/2); print('opening O_0 at n=128: calls per slot',round(o0/128))
    for G in (16,128):  # a cost count only: 38 positions, and no O_0 or expansion
        c=cost(128,G,2350,0,38,108); print('without the pin, n=128, G',G,'calls per slot',round((c['calls']-o0-c['pin'])/128))
    print('span test: a failure rate of 2^-16 passes 10^6 trials with probability 2^%.1f'%(10**6*log2(1-2**-16)))
