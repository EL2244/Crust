# Computed figures of the 128-bit set. Exact integers or 600-bit floats.
# Labels: fixed = Theorem A, random = Theorem B, compressing = Theorem C.
# Bits are log2 of the work at which a bound reaches 1.
# "wider" marks the wider hypotheses of Section 8, under which the terms PRF, UD and DSPR have 165 bits.
# That is a hypothesis of the calculation: a term that is multiplied by 2^30 keys needs at least 30 bits more than 128. The PRF's key has 256 bits.
from mpmath import mp, mpf, log, sqrt
from math import comb
from functools import lru_cache
import cover
mp.prec=600
mom=lru_cache(None)(lambda lq,k,j=1: cover.mom(lq,64,8,k,j,900 if lq>66 else 300))
lg=lambda x: round(float(log(x,2)),6); two=lambda x: mpf(2)**x
def lvl(f):
    lo,hi=mpf(0),mpf(200)
    for _ in range(60):
        m=(lo+hi)/2
        if f(two(m))>1: hi=m
        else: lo=m
    return round(float(lo),6)
v,d,k,hs=64,71,23,[4,6,6,6,6,6,5,5,5,5,5,5]; N=two(30); CR=lambda t: t*t/two(257)
base=lambda j: max(0,min((2*j+1)*v//(2*d)-7,v-15))
def count(win):
    f={0:1}
    for i in range(v):
        g={}
        for s,c in f.items():
            for x in range(4):
                if s+x<=d and not(win and x and not 0<=i-base(s+x-1)<15): g[s+x]=g.get(s+x,0)+c
        f=g
    return f[d]
pD,pi=count(0)/two(128),count(1)/two(128)
ots=sum(2**sum(hs[:l+1]) for l in range(12)); trees=sum(2**sum(hs[:l]) for l in range(12)); no=sum(2**h for h in hs)
adr=lambda k: 2**64*(k*511+1)+ots*195+ots-trees; ev=lambda k: adr(k)+ots*(1/pi-1)
calls=lambda k,st: 3+9*k+-(-(2+2*k)//8)+sum(st+18+h for h in hs); size=lambda k,b: 64+k*(144+b)+sum(4+1024+b*d+16*h for h in hs)
sg=no*226+no-12+k*576+6+12/pi+4
print('scheme: sum, window, no counter<2^24',lg(pD),lg(pi),float(two(24)*log(1-pi,2)),'bytes',size(k,0),'calls',calls(k,d),'evaluations',2+9*k+sum(d+3+h for h in hs),'addresses',lg(adr(k)),lg(ev(k)),'sign',lg(sg),'table bytes',lg(16*adr(k)))
X,X2,X3=mom(64,23),mom(64,23,2),mom(64,30); x=X*two(128)
A=lambda u,n=1: lvl(lambda t: CR(t)+n*(u+x)*t/two(128))
print('fixed: X',lg(X),'bracket',float(11+x),'bits, one key and 2^30',A(11),A(11,N),'TCR at 2',A(14),'six games',A(16),'floors',lg((11+x)*ev(k))-128,lg((11+x)*sg)-64,'vacuous past',98-lg((11+x)*sg))
Q=lambda n: lvl(lambda t: n*(8*32*t*t/two(128)+24*t/two(64)+X*t*t+36*t/two(128)))
print('fixed: quantum one key, 2^30',Q(1),Q(N))
def B(lq,k=23,th=two(-127),e1=two(-192)):
    Xq,V=mom(lq,k),N*mom(lq,k,2)/two(64); t=max(th,Xq+sqrt(V)/2); e2=t+V/(4*(t-Xq)); return -lg(e1+e2),-lg(2*(sqrt(e1)+sqrt(e2))),lg(e2-t)
print('random: X2',lg(X2),'bits',B(64),'phi',lg(5*N*N/two(257)),'128-bit seeds',B(64,e1=N/two(128))[:2],'past',[B(z)[:2] for z in (65,66,68,70)])
print('baselines: unrouted',calls(k,192),'one-step chains: search',128-lg(comb(122,61)),'calls',3+207+6+64+11*155,'bytes',64+3312+1024+11*(4+16*122),'window cost',lg(pD/pi),'derived',A(13),A(14))
# Theorem C with a setup value: 8 PRF + 6 UD + 3 DSPR, and 3 PRF from Lemma 8(b), at p bits; I is the value of ITSR per call.
C=lambda p,I: lvl(lambda t: CR(t)+3*t/two(128)+N*(20*t/two(p)+I*t))
print('compressing: at 128',C(128,two(-128)),'wider',C(165,X3),'no setup value',lvl(lambda t: CR(t)+N*(3*t/two(128)+20*t/two(165)+X3*t)),'X(k 30)',lg(X3),'calls',calls(30,d),'bytes',size(30,8),'fixed, wider',A(8,N))
print('compressing: quantum',lvl(lambda t: 96*t*t/two(128)+N*(X3*t*t+17*12*t/two(128))),'search for a chaining value among 2^69',256-69)
# Calls to sign with k FORS trees when each chain step sheds b bytes. A stream yields 64 bytes per call.
sgv=lambda k,b: no*(1+(16+3*b)+192+17)+no-12+k*(1+4*(16+b)+511)+-(-(2+2*k)//8)+12/pi+4
assert sgv(k,0)==sg
# Theorem C under the wider hypotheses, when the time is that of 2^64 honest signatures on each of N keys.
load=N*two(64)*sgv(30,8)*(3/two(128)+N*(20/two(165)+X3))
print('guessed counter 2^18, 2^24',128-lg(2**18+10+x),128-lg(2**24+10+x),'larger counter',lg(ots)+float(two(18)*log(1-pi,2)),'compressing at full load',lg(load),'first stages: calls',lg(N*ev(30)),'fixed, guessed counter, compressing',[lg(c*ev(kk))-98 for c,kk in ((11+x,23),(2**18,23),(3,30))])
h11=[4]+[6]*10; n11=sum(2**h for h in h11); p11=comb(122,61)/two(128)
print('derived, 2^30 keys',A(13,N),A(14,N),' one-step set, heights 4,6^10: sign',lg(n11*(1+31+122+32)+n11-11+k*576+6+11/p11+4))
print('one of four, 59 groups, leaf 62 calls: calls',3+207+6+64+12*(1+59+62),'bytes',64+3312+1024+12*(4+64*59),'signing factor',float((no*(1+59+236+62)+no-12+k*576+6+12*2**10+4)/sg))
e1,e2=two(-128),two(-127)+X2/two(64)/(4*(two(-127)-X))
print('random, one key, 128-bit seed: classical, quantum',-lg(e1+e2),-lg(2*(sqrt(e1)+sqrt(e2))))
# The targets of the games in Theorem A, and the store of (o, m, R), 8 + 32 + 32 bytes for each of 2^64 requests.
print('targets: FORS leaves',lg(k*256*two(64)),'chains',lg(v*ots),'store of randomizers, bytes',lg(72*two(64)))
