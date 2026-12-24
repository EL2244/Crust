# Counts for the key proof of Section 9: errors of the rounds, refusals, symbols, bytes, hash calls and layers.
import json,os
from math import comb,log2,e,ceil
P=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../row/prog/chain.json')))
d,t,w,m,rho,gq,x=5,34,5,41,5,9,4        # the shape that row/verify_keccak.py is run with
lg=lambda n:(n-1).bit_length()
n=t<<d; H=t+1; k=H+m; r=rho-1; A=k+3*r+1; nu=6+lg(-(-P['NR']//64)); LR=lg(w)
print('words',P['NW'],'constraints',P['NR'],'columns',n,'opened',t,'coefficients',k,'and',k+r,'threshold',A)
data=P['NW']//2; pads=1+2*LR+2*(nu+13)+3+14
print('symbols: data',data,'of',w*m,'| pads',pads,'of which',m,'in the sixth polynomial and',pads-m,'in the fifth | spare',w*m-data-(pads-m))
# rounds after the first challenge: (count, symbols sent, bad values, grinding bits)
R=[(1,k+r,nu-1,x+3),(nu,2,2,x+1),(6,2,2,x+1),(1,2,2,x+1),(7,2,2,x+1),(7,1,1,x),(LR,2,2,x+1),(1,3,3,x+2)]
print('multipliers: error 2^-%.1f'%(rho*(128-log2(w+2))-log2(comb(n,k+2*r+1))+log2(comb(A-rho,k+r))))
print('field challenges',sum(c for c,*_ in R),'worst error 2^-%.2f'%min(128+g-log2(b) for _,_,b,g in R),'| sumcheck rounds',nu+6+7+7+LR)
print('openings: error 2^-%.2f'%(gq-t*log2((A-1)/n)))
G=[g for c,_,_,g in R for _ in range(c)]+[gq]
cap=sum((1-2.0**-g)**(2**(g+7)) for g in G); stop=24/2**128   # the count in Lemma 8
print('refusals: test 2^%.1f, nonces 2^%.1f, together 2^%.2f'%(log2(stop),log2(cap),log2(stop+cap)))
sent=sum(c*s for c,s,_,_ in R)+k; free=sent-1+t*(w+1)
print('symbols in messages',sent,'| free symbols of a view',free,'=',16*free,'bytes | free bits of a column',128*(w+1))
roots=t<<(d&1); path=3*(d//2)+(d&1)
print('proof bytes',32+16*sent+4*len(G)+t*(128+32*path))
nodes=sum(n>>(2*j) for j in range(1,d//2+1)); side=ceil(32*rho/160); pieces=lambda s:ceil(s/8)
masks=ceil((4*((w+1)*m+3>>2)+4+8*(k+r))/8)   # as the Lean prover reads them
inner=1+roots//4+sum(c*(pieces(s)-1) for c,s,_,_ in R)+pieces(k)-1; tries=sum(2**g for g in G)
tot=masks+n+nodes+inner+side+tries
print('calls of one pass: masks',masks,'columns',n,'nodes',nodes,'roots',roots,'steps without a nonce',inner,'side',side,'nonces tried',tries,'on average | total',tot,'= 2^%.1f'%log2(tot),'| with every nonce at its cap 2^%.1f'%log2(tot+127*tries))
print('calls of the verifier',t*(1+d//2)+inner+side+len(G))
print('layers',2+d//2+inner+side+len(G))
