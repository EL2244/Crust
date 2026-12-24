#!/usr/bin/env python3
# log2 of the query count t at which the summed layer errors reach 1/2, and storage against verification time per block.
from math import *
import os, re, summary
def half(b,a): return 128+log2((-b+sqrt(b*b+2*a))/(2*a))  # root of a x^2 + b x = 1/2, x = t/2^128
for lam in (128,132):
    e=15/16*2**(128-lam)
    print(lam,'bits, 0 to 3 hidden layers',[round(half((L+1)*e,1.5+2.01*L),2) for L in range(4)])
    for c in (2,128): print(' overhead',c,'per level, 1 to 3 hidden layers',[round(half(e*sum(c**i for i in range(L+1)),1.5+2.01*sum(c**(2*i) for i in range(1,L+1))),2) for L in (1,2,3)])
print('eps=0',[round(half(1e-12,1.5+2.01*L),2) for L in range(3)])
inner=10*2**(128-132.2)  # ten inner levels at 132.2 bits
for n,cs,l in (("128",128.023,128.093),("132",132.023,132.093)):  # bits of the seed rounds and of the tower rounds
    for L in (1,2):
        b=inner+2**(128-cs)+(L+1)*2**(128-l); a=1.5+2.01*L
        print(n,'bits,',L,'hidden: linear term',round(b,2),'bits',round(128-log2(b),2),'1/2 at',round(half(b,a),2),'with t^2/2^257 per inner level',round(half(b,a+5),2))
# 132 bits, two hidden layers: last, middle and base at o^0..o^2, table rounds at o^3, inner levels at o^3..o^12
for o in (1, 2):
    b = 2 ** (128 - 132.093) * (1 + o + o**2) + 2 ** (128 - 132.023) * o**3
    b += sum(2 ** (128 - 132.2) * o**j for j in range(3, 13))
    a = 1.5 + 2.01 * (o**2 + o**4) + sum(0.5 * o ** (2 * j) for j in range(3, 13))
    print('132 bits, 2 hidden, all levels, overhead', o, 'per level: 1/2 at', round(half(b, a), 2))
for lam, c in ((128, 1), (132, 1), (132, 2), (132, 128)):  # the table again, with 2 in place of 1.5 in the last layer
    e, row = 15 / 16 * 2 ** (128 - lam), []
    for L in range(4):
        b, a = e * sum(c**i for i in range(L + 1)), 2.01 * sum(c ** (2 * i) for i in range(1, L + 1))
        row.append((round(half(b, 2 + a), 3), round(half(b, 1.5 + a) - half(b, 2 + a), 3)))
    print('iterated challenge hash,', lam, 'bits, overhead', c, ': bits and fall, 0 to 3 hidden layers', row)
N=365.25*86400/75  # blocks a year at 75 s spacing
m=re.search(r'wrap \[(\d+).*to prove ([\d.]+), to verify ([\d.]+)',open(os.path.dirname(os.path.abspath(__file__))+'/base-layer/wrap.out').read())
WRAP,w=int(m[1]),float(m[3])  # bytes and verifier seconds of the wrap
for n in ('c1','c2','d1','d2'):  # the four towers: mean bytes and verifier seconds
    r=summary.read('aggregate-'+n); B,v=round(r['bytes']),r['verifier']; s=WRAP-B; print(B,'saved',s,'break-even Mbit/s %.2f GB/year %.1f core-hours/year %.0f'%(s*8/(v-w)/1e6,s*N/1e9,(v-w)*N/3600))
print('blocks a year',int(N),'new block within 2, 6, 15, 30 s',[round(1-exp(-x/75),3) for x in (2,6,15,30)])
print('bytes hashed to bind the generated system above a layer of 2^23 bits: rows',8*3*440*3,'challenges',(11+9+4+2+11+9+1+1)*15)
