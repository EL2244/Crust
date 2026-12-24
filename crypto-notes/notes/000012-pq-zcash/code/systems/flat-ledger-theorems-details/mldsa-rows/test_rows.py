# Tests the rows against a library verifier: honest and false signatures, flipped bits, the edges of the norm and weight tests,
# every word u and W, and the widths of the heaps. It also counts the rows.
from rows import *
import os,random
from cryptography.hazmat.primitives.asymmetric import mldsa
PK,SK=getattr(mldsa,f'MLDSA{SET}PublicKey'),getattr(mldsa,f'MLDSA{SET}PrivateKey'); print(f'ML-DSA-{SET}')
random.seed(1)
def ver(pk,m,sig,ctx):
    if sig is None: return False
    try: PK.from_public_bytes(pk).verify(sig,m,ctx); return True
    except Exception: return False
ok=0
for it in range(12):
    sk=SK.generate(); pk=sk.public_key().public_bytes_raw(); ctx=os.urandom(31); m=os.urandom(32); sig=sk.sign(m,ctx)
    tr,B=expand(pk); Mp=bytes([0,31])+ctx+m; ct,u,h=decode(sig); assert encode(ct,u,h)==sig
    S=rows(Sys(),tr,B,Mp,ct,u,h); ok+=not S.bad
for bad in (sig[:-1],sig[:-1]+b'\xff',sig[:-K-OM]+bytes([1,0])+bytes(OM-2)+bytes([2]*K)):   # short, count above omega, indices out of order
    try: decode(bad)
    except ValueError: continue
    raise AssertionError('a malformed signature was decoded')
print('honest',ok,'/12',S.bad); tot=0;mul=0
for n,r in S.rows.items(): print(n,r.N,'bits',len(r.bits),'mul',r.mul,'pub',r.pub); tot+=r.N; mul+=r.N*r.mul
print('rows',tot,'products',mul,'products of the kinds',sum(r.mul for n,r in S.rows.items() if n[:3]!='ntt' or n=='ntt0'))
# with the calls: 8 rows a SHAKE256 call, 4 a call of the ledger's hash (64 key hashes on four indices, 64 tree nodes, squeezes of the mask)
cl=lambda b:b//136+1; mask=CB+32*ZB*L+32*K; sh=1+cl(64+32*WB*K)+2; kc=cl(12*K*L1); sq=-(-mask//136)
print('mask bytes',mask,'SHAKE256 calls',sh,'calls a key hash',kc,'squeezes',sq,'rows with calls',tot+8*sh+4*(64*kc+64+sq))
# false signatures, refilled
dis=0;acc=0;n=0
for it in range(60):
    c2,u2,h2,M2=bytearray(ct),u.copy(),h.copy(),bytearray(Mp)
    k=it%4
    if k==0: c2[random.randrange(CB)]^=1<<random.randrange(8)
    if k==1: u2[random.randrange(L),random.randrange(256)]^=1<<random.randrange(ZB)
    if k==2: h2[random.randrange(K),random.randrange(256)]^=1
    if k==3: M2[random.randrange(33,65)]^=1
    a=not rows(Sys(),tr,B,bytes(M2),bytes(c2),u2,h2).bad; b=ver(pk,bytes(M2[33:]),encode(bytes(c2),u2,h2),ctx); dis+=a!=b; acc+=a; n+=1
print('false',n,'taken',acc,'disagree',dis)
# single flips of stored bits
st={k:r.bits for k,r in S.rows.items()}; miss=[];n=0
for name,r in S.rows.items():
    if name[:3]=='ntt' and name not in('ntt0','ntt7'): continue
    for i in random.sample(range(len(r.bits)),22):
        n+=1
        if not rows(Sys(st,(name,i,random.randrange(r.N))),tr,B,Mp,ct,u,h).bad: miss.append((name,i))
print('flips',n,'passed',miss)
# Edges of the norm and weight tests, on a degenerate test key with t1 = 0, which is not an output of key generation.
# Its secret is zero, so the challenge drops out of the verification equation and we can build test vectors with a chosen z and hint.
# Each vector outside the bounds should be refused by one family of equations alone.
pk0=os.urandom(32)+bytes(320*K); tr0,D0=expand(pk0); A0=((2*D0-(1<<24)+1)*inv(MD))%q; g2=(q-1)//(2*MD)
def use(h,r):
    r0=r%(2*g2); r0=np.where(r0>g2,r0-2*g2,r0); e=r-r0==q-1; r1=np.where(e,0,(r-r0)//(2*g2)); r0=r0-e
    return np.where(h==1,np.where(r0>0,r1+1,r1-1)%MD,r1)
def free(u,h):
    w=intt((A0[:,:L]*ntt(((1<<G1)-u)%q)[None]%q).sum(1)%q); w1=use(h,w).flatten()
    return hashlib.shake_256(hashlib.shake_256(tr0+Mp).digest(64)+pack(w1,WB)).digest(CB)
for nm,uv,wt in(('in',BETA+1,OM),('in',(1<<ZB)-BETA-1,0),('lo',BETA,10),('lo',0,10),('hi',(1<<ZB)-BETA,10),('hi',(1<<ZB)-1,10),('wt',500,OM+1),('wt',500,128),('wt',500,OM+128)):
    u2=u.copy(); u2[3,77]=uv; h2=np.zeros(256*K,dtype=np.int64); h2[random.sample(range(256*K),wt)]=1; h2=h2.reshape(K,256); c2=free(u2,h2)
    print(nm,uv,wt,'rows',sorted(rows(Sys(),tr0,D0,Mp,c2,u2,h2).bad),'library',ver(pk0,m,encode(c2,u2,h2),ctx))
# a wrong committed bit, refilled below it: which families object
from collections import Counter
cnt=Counter()
for name,r in S.rows.items():
    if name[:3]=='ntt' and name!='ntt7': continue
    for i in random.sample(range(len(r.bits)),10): cnt[tuple(sorted(rows(Sys({},(name,i,random.randrange(r.N))),tr,B,Mp,ct,u,h).bad))]+=1
print('families that refuse a flipped bit',cnt)
# exhaustive words
bad=0
for s in range(0,1<<24,1<<21):
    x=np.arange(s,s+(1<<21)); S1=Sys(); E={}; S1.err=lambda f,v:E.__setitem__(f,E.get(f,0)|v); r=R(S1,'vin',len(x)); w,hh,w1=vrow(r,x); inr=x<2*q
    bad+=np.sum(E.pop('vin.rng')!=~inr)+sum(np.sum(v) for v in E.values()); wp=(-x*inv(MD))%q; bad+=np.sum(inr&(val(w1)!=use(hh.v,wp)))
    bad+=np.sum((x<q)&(hh.v==((x+q<(q+1)//2)|(x+q>(3*q-1)//2))))
x=np.arange(1<<ZB); S1=Sys(); E={}; S1.err=lambda f,v:E.__setitem__(f,v); r=R(S1,'zin',len(x)); w,o=zrow(r,x); z=(1<<G1)-x
bad2=np.sum((E['zin.lo']|E['zin.hi'])!=(abs(z)>=(1<<G1)-BETA))+np.sum(val(o)!=z+q)
print('exhaustive v',int(bad),'z',bad2)
# exact bounds on the heaps; 'misfit' is log2 of the probability that SampleInBall needs more than 8 + 264 bytes of a uniform stream
a=2*q
for l in range(8): assert a<=1<<30 and 16*((1<<23)-1)<=MM; a+=MM
print('out <',a,'bounds on the heaps of the transforms',a<1<<31, (1<<31)+H24+(255<<13)<1<<32, (1<<24)+255+(255<<23)<1<<32,(a+H24)//q<256, 3*(1<<24)+2*q+(7<<13)<1<<27,(3*q+2*q)//q<8)
pp=NP*((1<<24)-1)*((4**12-1)//3); print('bounds on the heaps of the products',pp+(1<<31)+q<1<<50,(1<<50)+pp+(1<<41)<1<<52,(1<<51)+(1<<28)<1<<52,(NH*pp+(1<<31)+q)//q<1<<28,44*((1<<19)-1)+63<1<<25,((1<<24)+43)//44<1<<19)
from fractions import Fraction as F
import math
nb=264
d=[F(0)]*(TAU+1); d[0]=F(1)
for _ in range(nb):
    e=[F(0)]*(TAU+1); e[TAU]=d[TAU]
    for t in range(TAU): p=F(B0+1+t,256); e[t+1]+=d[t]*p; e[t]+=d[t]*(1-p)
    d=e
f=1-d[TAU]; print('misfit',nb,math.log2(f.numerator)-math.log2(f.denominator))
