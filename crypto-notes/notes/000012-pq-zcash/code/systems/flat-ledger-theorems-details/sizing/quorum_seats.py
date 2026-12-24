#!/usr/bin/env python3
# Costs when every payment proves R signatures (S6). Each signer's row blocks and encrypted bytes are inputs.
# A line gives the signer, R, K and the row blocks; kB, hash calls and MB at mu = 8; the least kB and its mu; and then:
#   s       the wallet's seconds, estimated by a line in the row blocks that gives 0.44, 0.50 and 0.64 at 17, 21 and 29 (measured in flat-ledger-theorems.md: 0.44, 0.52, 0.66)
#   bits    log2 of the work at which the bound on supply integrity reaches 1/2, for ideal oracles
#   closer  the block prover's ms per payment, estimated in proportion to hash calls from an assumed 33 to 51 ms at K = 256 (shared/keccak-block-proof/times.out has 50 for the base set at 910 payments)
#   kept    (K = 128 and 512) on-chain bytes per payment at 910 per block, with unique decoding and on the cube-root bound, assuming 480 table entries per kB of body
from math import ceil,log2
import payment_proof as bits,block_proof as seal
def kept(x):
    nd=x['t']*ceil(log2(x['l']//x['t']));c=x['calls'];n=1024
    tb=seal.table(c,nd)*n;f=seal.front(n,c,x['KB']*480,12,(4000,4000));o=[]
    for reg in 'UP':
        r=seal.commit(reg,tb,116,32);y=[y for y in r if y[0]<=.5*c*seal.LAY*n+300];o.append(round(566+(f+y[-1][1])/910) if y else None)
    return o
for nm,sg,bl in(('SLH',17088,lambda R:12*R+ceil((43*R+8)/64)),('ML44',2464,lambda R:R),('ML65',3440,lambda R:2*R),('ML87',4800,lambda R:2*R)):
    for R in(1,2,3,4):
        for K in(128,256,512):
            be=bl(R)+K//32;x=bits.six(be,2,8,128,'U',None,sg*R);y=bits.best(be,2,93.8,sig=sg*R)
            print(nm,R,K,'blocks',be,'mu8',x['KB'],x['calls'],x['MB'],'best',y['KB'],y['mu'],'s',round(.152+.0167*be,2),'bits',bits.bits(x['eps'],[19,18,18,18,18,20],[52]*6,57,x['l'],116,'L'),'closer',round(x['calls']*33/5944),round(x['calls']*51/5944),*(['kept',kept(x)] if K!=256 else []),flush=True)
