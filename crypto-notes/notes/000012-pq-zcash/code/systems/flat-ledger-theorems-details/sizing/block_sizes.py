#!/usr/bin/env python3
# Block proof sizes (kB) by the length of the list, at K = 256, from the model in block_proof.py; writes block_sizes.json.
# A line gives the wallet proof (P = six rounds, L = seven), the decoding bound (U = unique decoding, P = the cube-root bound, O = polynomial multipliers),
# the slots, and the sizes at five budgets for the prover's coding work. S2 and S4 use the first budget, which is the smallest.
import json,os
import block_proof as S
from multiprocessing import Pool
# Hash calls of Check and Tie as signer_prices.py counts them (about 1% above S1's count on six rounds), node calls among them, and table entries (assumed, about 50 per call).
LE={'P':(6013,1279,300e3),'L':(2615,388,135e3)}
def one(a):
    leaf,reg,n=a; c,nd,E=LE[leaf]
    tb=S.table(c,nd)*n; f=S.front(max(n,2),c,int(E),12,(4000,4000)); r=S.commit(reg,tb,116,32); o=[]
    for extra in (300,1000,3000,10000):
        x=[y for y in r if y[0]<=.5*c*S.LAY*n+extra]
        o.append(round((f+x[-1][1])/1e3,1) if x else None)
    x=[y for y in r if y[0]<=2*c*S.LAY*n+300]; o.append(round((f+x[-1][1])/1e3,1))
    return (leaf,reg,n,o)
if __name__=='__main__':
    J=[(l,r,n) for l,r in (('P','U'),('P','P'),('P','O'),('L','O')) for n in (1,2,4,16,80,128,160,304,608,912,1024,1200,2048,4096)]
    with Pool() as p: R=p.map(one,J,chunksize=1)
    for x in R: print(*x,flush=True)
    json.dump(R,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'block_sizes.json'),'w'))
