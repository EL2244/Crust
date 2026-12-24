#!/usr/bin/env python3
# Round errors of level lists for the block proof (S2), by the formulas of Theorem S2.2, in bits with grinding included.
# A level is (R, k, l, t, grinding bits at folds, grinding bits at points), and A = (l + k)/2. A unit holds 2^21 bits, which is 2^9 coefficients at R = 7.
from math import log2,ceil
fold=lambda l,g:g+128-log2(l+2)
points=lambda k,l,t,g:g-log2((((l+k)//2-1)*(1/l+2.0**-64))**t+2.0**-128)
def errors(levels):
    assert all(a[1]==b[1]<<b[0] for a,b in zip(levels,levels[1:])) and all(l<=2**32 for _,_,l,*_ in levels)
    return [(fold(l,gf),points(k,l,t,gp)) for R,k,l,t,gf,gp in levels]
def entry(units):
    "Rate 1/8 at level 0 and 1/16 later, 21 bits of grinding at points, and the least grinding at folds and number of points that reach 116 bits"
    o=[];R,k=7,units<<9
    while True:
        l=k*(16 if o else 8);t=next(t for t in range(1,999) if points(k,l,t,21)>=116);o.append((R,k,l,t,max(0,ceil(116-fold(l,0))),21))
        if k<=1024: return o
        R,k=4,k>>4
LEVELS={16:[(7,35328,589824,104,8,21),(3,4416,65536,106,5,20),(3,552,4096,118,4,20)],
        128:[(7,281600,2359296,114,10,21),(4,17600,294912,104,7,21),(4,1100,18432,105,4,20)],
        1024:[(7,2252800,18874368,110,13,24),(4,140800,2359296,101,10,24),(4,8800,147456,101,6,24),(3,1100,8192,113,4,24)]}
if __name__=='__main__':
    for slots,levels in LEVELS.items():
        bits=errors(levels)
        print(slots,'slots: (folds, points) by level',[(round(f,2),round(p,2)) for f,p in bits],'least %.2f'%min(map(min,bits)))
    print('A whole list, by units:')
    for j in range(4,18): e=entry(1<<j);print(' 2^%d'%j,e,'least %.2f'%min(map(min,errors(e))))
    # A call has at most 25 places, and a unit holds 2^11 places of 16 slots. A block has at most 2^14 inputs. The calls are those of Check and Tie, which grow with K, and 1,406 for an approval proof.
    # A list of up to eight types has at most the units of the densest class on a full block, plus one group of 16 slots for each type.
    from payment_proof import six
    for K in (512,1024):
        full,group=[],[]
        for n,ex in ((2,0),(4,0),(8,1),(16,1)):
            c=six(13+ex+n*K//64,n,8,128,m2=32)['calls']+1406;group.append(ceil(25*c/2048));full.append(group[-1]*(2**14//n//16))
            print('K',K,'class',n,'calls at most',c,'units for a full block at most',full[-1])
        print('K',K,'units for a list of up to eight types at most',max(full)+8*max(group),'of',2**17)
    print('other rounds: degree up to 4096 gives',128-log2(4096),'bits with no grinding')
