# Rough model of the cost of verifying one proof inside a circuit. It supplies the verifier costs that Section I assumes.
# The base IOP is modeled as a WHIR-style proof over GF(2^256): each round folds a Reed-Solomon codeword and opens a Merkle tree.
# Unit: one 64-byte compression.
from math import log2, ceil
from model import P1
LAM,DIG,F,BLK,BITS=(P1[x] for x in('lam','dig','F','blk','bits'))
def opening(t,d,leafB):
    "in-circuit calls of t paths of depth d, with the best flat-hashed cap"
    return min(t*(ceil(leafB/BLK)+d-c)+ceil(2**c*DIG/BLK) for c in range(0,d+1))
def jb(r): return -log2(2**(-r/2)*1.05)   # bits of one query at rate 2^-r, 5% above the Johnson agreement
def best(logbits,r0,grind):
    "least price for 2^logbits committed bits, first rate 2^-r0: calls plus products; also the calls alone"
    price=lambda c,m:c+m*16*F/BITS
    def rec(v,dom,depth):  # v vars left, previous domain log size in bytes; the two cheapest (calls, products)
        out=[(ceil(2**v*F/BLK),2**v)] if v<=10 else []
        if v>5 and depth<4:
            r=int(dom-1-log2(F)-v+1e-9)
            if r>=1:
                t=ceil((LAM-grind)/jb(r))
                for k in (2,3,4,5):
                    if v-k<3: continue
                    c=opening(t,v-k+r,F*2**k)
                    out+=[(c+c2+3,m2+t*(2**k+v-k)) for c2,m2 in rec(v-k,v+r+log2(F),depth+1)]
        out.sort(key=lambda o:price(*o)); return out[:2]
    el=8*F+8*logbits+60   # field elements sent in the clear
    t=ceil((LAM-grind)/jb(r0)); o=[]
    for lB in range(6,12):       # log leaf bytes of first oracle
        rows=logbits-3-lB; c0=opening(t,rows+r0,2**lB); mul0=t*(2**lB//8+rows)
        for c,m in rec(rows,logbits-3+r0,0):
            calls=c0+c+ceil(el*F/BLK)+4*logbits
            o.append((round(price(calls,mul0+m+40*logbits+1500+2*8*F*(logbits-8)+6000)),calls))  # the terms after mul0+m are allowances for other arithmetic, including ring switching (Diamond and Posen, ePrint 2024/504) and selections in the caps
    return min(o)
def units(logbits,r0,grind): return best(logbits,r0,grind)[0]
