#!/usr/bin/env python3
"""A toy of the two searches after Proposition 8.4 of proofs/aggregate-precomputation.md, at small sizes.

Command: python3 recursion-sponge-toy.py        (about one minute)
A. A joint collision of a sponge and an independent hash: two inputs of one length with one value under both. Rate 24,
capacity 24, absorption by XOR. An input has six whole blocks and 16 bits, to which the sponge adds 8 bits of padding.
The permutation of 48 bits is a Feistel network of eight rounds on BLAKE2b, and stands for a uniform one. The second
hash is BLAKE2b on the whole input, cut to 24 bits. A birthday search on both outputs (24 + 24 bits) takes about 2^24.3
inputs. Forward and inverse calls, with memory for their lists, give many inputs with one state, and a birthday search
on the second hash follows. With forward calls only, an input has too few blocks for that many.
B. Pairs of values that collide in turn in a chain of 20 bits, where each pair keeps its place in a sorted list.
No property of any real hash is used."""
import hashlib, random, itertools
from math import log2, pi, sqrt
R=C=24; FREE=16; PAD=0x9f<<FREE; calls=[0]
def rf(i,x): return int.from_bytes(hashlib.blake2b(bytes([i])+x.to_bytes(3,'little'),digest_size=3).digest(),'little')
def p(a,b):
    calls[0]+=1
    for i in range(8): a,b=b,a^rf(i,b)
    return a,b
def pinv(a,b):
    calls[0]+=1
    for i in range(7,-1,-1): a,b=b^rf(i,a),a
    return a,b
def sponge(m):
    assert len(m)==7 and m[-1]<1<<FREE
    r=c=0
    for x in m[:-1]+[m[-1]|PAD]: r,c=p(r^x,c)
    return r,c
def second(m): return hashlib.blake2b(b''.join(x.to_bytes(3,'little') for x in m),digest_size=3).digest()
def link(k,rnd,inverse=True):
    """About k paths over two calls from capacity 0 back to 0: (v, rate after call 1, v', rate after call 2, which is zero where the padding lies)"""
    n=int((k<<C)**.5*1.2); fw={}
    for v in rnd.sample(range(1<<R),n): r1,c1=p(v,0); fw.setdefault(c1,(v,r1))
    out=[]
    for w in rnd.sample(range(1<<FREE),n):
        v2,c1=pinv(w,0) if inverse else (rnd.getrandbits(R),rnd.getrandbits(C))
        if c1 in fw: out.append(fw[c1]+(v2,w))
    return out
def birthday(L,end=0):
    """L holds, for each stretch of blocks, paths (rate before a call, rate after it, ...). Gives the calls of the second hash and the verdict."""
    seen={}
    for n,ch in enumerate(itertools.product(*L),1):
        r=0; m=[]
        for path in ch:
            for v,after in zip(path[::2],path[1::2]): m.append(r^v); r=after
        m.append(r^end)
        d=second(m)
        if d in seen: return n,m!=seen[d] and sponge(m)==sponge(seen[d]) and second(m)==second(seen[d])
        seen[d]=m
    return n,False
def attack(seed,k,inverse=True):
    """One link serves all three stretches. Each value of the free bits of the last block gives a new set of inputs with one state."""
    calls[0]=0; l=link(k,random.Random(seed),inverse); search=calls[0]; n=0
    for end in range(1<<FREE if inverse else 50):
        t,found=birthday([l]*3,end); n+=t
        if found: break
    return search,len(l)**3,end+1,n,found
def forward(seed):
    """Forward calls only: one collision of the capacity at each of five blocks, and then common ends."""
    rnd=random.Random(seed); calls[0]=0; c=0; L=[]
    for _ in range(5):
        by={}
        for v in rnd.sample(range(1<<R),1<<16):
            r1,c1=p(v,c)
            if c1 in by: break
            by[c1]=v,r1
        L.append([by[c1],(v,r1)]); c=c1
    search=calls[0]; n=0
    for v in range(1<<R):
        t,found=birthday(L+[[(v,0)]]); n+=t
        if found: return search,32,v+1,n,found
def in_turn(seed,pool,bits=20,places=32):
    """A value is a hash of a message. With no pool, a trial hashes messages until the first bits of the value name the place.
    The pool holds 1.25 times the mean need of all places, is sorted once and is used up in rising order."""
    h=lambda *x: int.from_bytes(hashlib.blake2b(repr(x).encode(),digest_size=8).digest(),'big')
    n=int(1.25*places*sqrt(pi/2*2**bits)) if pool else 0; at=seed; pairs=[]
    values=iter(sorted(h('mu',seed,i) for i in range(n))) if pool else (h('mu',seed,i) for i in itertools.count())
    for place in range(places):
        seen={}
        for mu in values:
            n+=not pool
            if not pool and mu*places>>64!=place: continue
            v=h('md',at,mu)%2**bits; n+=1
            if v in seen: break
            seen[v]=mu
        pairs.append((seen[v],mu)); at=v
    rnd=random.Random(seed); lists={tuple(rnd.choice(x) for x in pairs) for _ in range(20)}; ends=set()
    for x in lists:
        at=seed
        for mu in x: at=h('md',at,mu)%2**bits
        ends.add(at)
    return log2(n),len(lists),all(list(x)==sorted(x) for x in lists),len(ends)
line='permutation calls %d, inputs with one state %d, sets %d, calls of the second hash %d, joint collision %s'
print('A. A joint collision')
for k in (32,8):
    for s in range(5):
        r=attack(s,k); print('  '+line%r); assert r[4]
c=attack(9,32,False)[4]; print('  control, backward list not from the inverse:',c); assert not c
for s in range(3):
    r=forward(s); print('  forward calls only: '+line%r); assert r[4]
blocks,rest=divmod(1952,136)
assert blocks==2*7 and 7*32==448//2 and 8*rest>=(32+512)//2
print('  two lists of sqrt(paths * 2^capacity) calls: 2^%.1f at 32 paths (the runs take lists 1.2 times as long), against 2^%d with forward calls only and 2^24.3 on functions'%(1+(5+C)/2,24-5+1))
print('  a key of 1,952 bytes has %d whole blocks and %d more bits: at capacity 512, 2^32 paths used 7 times take 2^%.1f calls'%(blocks,8*rest,1+(32+512)/2))
print('  with many sets, at 16 calls for a digest of 448 bits: 2^%.1f calls, at 2^%.1f paths'%min((log2(2*2**((b+512)/2)+16*2**(449-7*b)),b) for b in (x/10 for x in range(200,321))))
print('  one collision at each of 13 blocks, with forward calls only: 2^%d digests; on functions 2^%d'%(448-13+1,(512+448)//2))
print('B. Pairs that collide in turn, at 32 places')
for pool in (False,True):
    for s in range(2):
        r=in_turn(s,pool); print('  %s: 2^%.1f calls; %d lists, sorted: %s, digests: %d'%(('one pool for all places' if pool else 'no pool',)+r)); assert r[2] and r[3]==1
cost=lambda places,bits,each: log2(places*each*sqrt(pi/2))+bits/2
print('  counts: 2^%.1f with no pool, 2^%.1f with a pool of the mean need'%(cost(32,20,33),cost(32,20,2)))
at=[(8+15*i)%16 for i in range(16)]   # a list's digest reads its length and then 7 + 8 words for each entry, 16 words at a call
alone=[i for i in range(16) if 0<at[i]<8]
print('  of 16 places in a row, %d have mu alone in one call, and every other one of the %d that share calls serves: 270 pairs take %d entries'%(len(alone),16-len(alone),270*16//(len(alone)+(17-len(alone))//2)))
print('  270 pairs at capacity 512: 2^%.1f calls with no pool, 2^%.1f with one, where 3 of 12 places take two calls of the chain'%(cost(270,512,256),cost(270,512,2.25)))
