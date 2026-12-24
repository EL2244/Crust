# Proposition 2(a): long lists for a page whose code points lie in a subfield, following ePrint 2026/1463, Proposition 8.1.
# Prints the balanced threshold at full size, an exhaustive toy, and the cost of a page at two prices of a product.
from math import *
import itertools,collections
l=lambda n,k:log2(comb(n,k))
n,k=16384,1024
for j in range(k//32,2*k//32):
    v=32*l(n//32,j)-(32*j-k)*16
    if v<257: print(n,k,'balanced a',32*(j-1),'t',ceil(134/log2(n/(32*(j-1)))),'err at t=34',-1-34*log2(n/(32*(j-1))));break
# toy: F=GF(256), domain GF(16), k=6,a=7,s=1
E=[0]*510;L=[0]*256;x=1
for i in range(255):
    E[i]=E[i+255]=x;L[x]=i;x^=x<<1
    if x&256:x^=0x11b
mul=lambda a,b:0 if a==0 or b==0 else E[L[a]+L[b]]
def run(D,k,a):
    B=collections.defaultdict(list)
    for S in itertools.combinations(D,a):
        p=[1]
        for u in S: p=[x^mul(u,y) for x,y in zip([0]+p,p+[0])]
        B[tuple(p[k:])].append(p[:k])
    Ls=max(B.values(),key=len); fail=[0]*len(Ls)
    for z in range(256):
        ev=[]
        for p in Ls:
            r=0
            for c in reversed(p): r=mul(r,z)^c
            ev.append(r)
        C=collections.Counter(ev)
        for i,e in enumerate(ev): fail[i]+=C[e]>1
    return len(Ls),comb(len(D),a)/16**(a-k),max(fail)/256,sum(fail)/256/len(Ls)
sub=[0]+[E[17*i] for i in range(15)]
print('toy: list, pigeonhole bound, largest and mean pin failure',run(sub,6,7))
# bits of a product: load, store, and the squarings if they are priced as products:
# 12 for each of the 24 pin points, and in a load 9 more for each of the 34 opened rows
for pr in (512,6561): print(pr, 465+7.2+128+1698*pr/16384, 27+128+672*pr/16384, 'sq store', 24*12*pr/16384, 'sq load', (24*12+34*9)*pr/16384)
