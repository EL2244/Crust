# faults.py: our own sets after one one-time key has signed two or three digests, as in the fault attack of Castelnovi, Martinelli and Prest (ePrint 2018/102).
# Prints -log2 of the share of digests that the released values can sign, sampled over ideal digits with no window.
# Two builds on one message: the least over layers, with the cost of landing on that layer's key (heights, the first with the zero bits of the digest).
import random,numpy as np; from math import log2
def conv(m):
    f=np.array([1.0])
    for x in m: f=np.convolve(f,np.ones(x+1))
    return f
def fixed(v,d,n):   # v digits of sum d, digest of n bits; no window
    F=[conv([3]*j) for j in range(v+1)]
    def draw(rg):
        r=d;a=[]
        for i in range(v,0,-1): x=rg.choices(range(4),[F[i-1][r-x] if 0<=r-x<len(F[i-1]) else 0 for x in range(4)])[0];a.append(x);r-=x
        return a
    return draw,lambda m:n-log2(conv(m)[d])
def plain(v):   # v digits and a checksum of four
    def draw(rg): a=[rg.randrange(4) for _ in range(v)];c=3*v-sum(a);return a+[c>>2*i&3 for i in range(4)]
    return draw,lambda m:2*v-log2(sum(p for s,p in enumerate(conv(m[:v])) if all((3*v-s>>2*i&3)<=m[v+i] for i in range(4))))
N=23400
for nm,(draw,bits),hs in(('wide',fixed(77,84,152),[16,5,6]+[5,5,6]*3),('narrow',fixed(65,70,128),[13,5,6]+[5,5,6]*3),('R13',fixed(64,72,128),[5]*13),('A18',fixed(70,105,144),[5]*13),('S0, P0, F21',plain(64),0),('S18',plain(72),0)):
    rg=random.Random(2);o=[]
    for j in(2,3):
        x=[bits([max(y) for y in zip(*[draw(rg) for _ in range(j)])]) for _ in range(N)];s=sorted(x);o.append('%d digests: median %.1f, mean chance %.1f, range %.1f %.1f'%(j,s[N//2],-log2(sum(2**-y for y in x)/N),s[0],s[-1]))
        if hs and j==2: L=len(hs);o.append('two builds %.1f'%sorted(min(log2(2**sum(hs[:l+1])+2**x[L*i+l]) for l in range(L)) for i in range(N//L))[N//L//2])
    print(nm,*o,sep=' | ',flush=True)
