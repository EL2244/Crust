# test_field.py: field, interpolation and symbol identities of checker.py
from checker import *
import random; rb=random.Random(1).randbytes
a,b,c=K(rb(48)); print((M(M(a,b),c)==M(a,M(b,c))).all(),(M(a,inv(a))==ONE).all(),WB[[1,2,4,128,256]],len(set(WB)))
L=lagr(a,64); print((dot(L,kb(bm(WB[:64],WB[:64])))==M(a,a)).all(), hex(RC[12]),hex(RC[23]))
x=K(rb(16*1600)).reshape(25,64,8); print((lini(lin(x))==x).all())
# bits: the 12-round call from symbols
d=rb(128); s=np.frombuffer(d+le(5|TAG['nf']<<51|0x9f<<56)+bytes(64),np.uint8); A=kb(bits(s).reshape(25,64)); x=chi(lin(A))
rc=lambda s:np.array([kb(bits(np.frombuffer(le(RC[12+3*s+j]),np.uint8))) for j in range(3)])
y=syms(np.concatenate([0*x[:1],x]),rc(0)); print((y[8]==pk(A,range(8))).all())
for s in range(4):
    a=x.copy()
    for j in range(3): a[0]^=rc(s)[j]; b=a; a=chi(lin(a))
    x=a
print(np.packbits(b[:8,:,0].astype(np.uint8),bitorder='little').tobytes()==h('nf',d[:64],d[64:],5))
print(xr(xs(WB[:64],64,bm,np.ones(64,U)),1)[-3:])
