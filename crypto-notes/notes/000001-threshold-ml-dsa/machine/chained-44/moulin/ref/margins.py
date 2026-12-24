
"""Responses with more than 80 hints at f = 8, in the clear, by offsets (2^13, 2^14, 2^15) and margin (230 .. 390); arguments: nonces, seed. Prints (over, all) by cell."""
import sys
from moulin import *
from numba import njit
MG=np.array([230,280,331,360,390],dtype=np.int64)
@njit(cache=True,fastmath=True)
def costs(t0,tb,base,C):
    out=np.zeros((5,tb.shape[0]*512),np.int64)
    for e in range(tb.shape[0]):
        b=(base+tb[e])
        for a in range(512):
            s0=0;s1=0;s2=0;s3=0;s4=0
            for n in range(1024):
                x=np.int32((t0[a,n]+b[n])&1023); x=min(x,np.int32(1024)-x)
                y=max(x-230,0); s0+=y*y; y=max(x-280,0); s1+=y*y; y=max(x-331,0); s2+=y*y; y=max(x-360,0); s3+=y*y; y=max(x-390,0); s4+=y*y
            k=512*e+a; out[0,k]=s0;out[1,k]=s1;out[2,k]=s2;out[3,k]=s3;out[4,k]=s4
    return out
f=8; L=float(row.L); g=(2*f+1)/(f+1)
S1,S2=(L/18*(1+float(row.AL1)*g))**.5,(L/36*(1+float(row.AL2)*g))**.5
r=np.random.default_rng(int(sys.argv[2])); n=int(sys.argv[1])
rho=r.bytes(32); s=r.integers(-2,3,2048); t=mldsa.img(rho,s%Q); t1=mldsa.unpack(10,mldsa.pk_encode(rho,t)[32:])
t0,_=mldsa.pick_tables(rho)
def off(k):
    o=np.zeros(1024,I64); a,b=k%512,k//512
    o[a%256]=1-2*(a//256); o[256+b]=1
    return o
tb=np.array([mldsa.rd14(mldsa.mul_a(rho,np.eye(1,1024,256+b,dtype=I64)[0])) for b in range(64)]).astype(np.uint16)
t0i,tbi=t0.astype(np.int32),tb.astype(np.int32)
res=np.zeros((3,5,2),I64)
for _ in range(n):
    y=cat(np.rint(r.normal(0,S1,1024)),np.rint(r.normal(0,S2,1024)))
    base=mldsa.rd14(mldsa.img(rho,y%Q)).astype(np.int32)
    c_=costs(t0i,tbi,base,0)
    ch=[]; seen=[]; got=None
    for j in range(32):
        c=arr(mldsa.sample_in_ball(r.bytes(32)))
        if (auto2(c)[1:128]**2).sum()>930: continue
        got=next(((x,(j,c)) for x in seen if pairs(x[1],c)),None)
        if got: break
        seen.append((j,c))
    if not got: continue
    for li,lg in enumerate((16,32,64)):
        for m in range(5):
            o=np.argsort(c_[m,:512*lg],kind='stable')[:32]
            for j,c in got:
                k=int(o[j]); w1=(base.astype(I64)+t0[k%512]+tb[k//512]+512)%45056//1024
                z=(y[:1024]+off(k)+mldsa.mul_c(c,s[:1024]))%Q
                h=mldsa.decompose((mldsa.mul_a(rho,z)-mldsa.mul_c(c,t1<<13))%Q)[0]!=w1
                res[li,m,0]+=h.sum()>80; res[li,m,1]+=1
print(res.reshape(-1).tolist())
