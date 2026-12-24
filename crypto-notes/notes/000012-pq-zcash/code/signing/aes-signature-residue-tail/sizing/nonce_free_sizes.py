# nonce-free suite, (N, height, openings, masks): bytes, permutations to verify, bits of the test round and of the opening round, log2 of signer calls, the counted constant lambda
from math import log2,comb
def S(N,ht,l,eta,k=8,rows=16):
  d=k+l-1;B=32+8*eta*(d+1)+16*(23+1+6+d)+16+8*rows*l+32*l*ht
  p=lambda w:(8*w+8)//136+1
  o=lambda w:-(-8*w//136)-1
  ms=[12,eta*(d+1),6]+[4]*5+[2,10,2,2,2,2,2]+[4]*3+[2*(d+1)];cs=[rows+1+eta,14,2]+[2]*5+[2,2,2,12,2,2,2]+[2]*3+[6]
  V=p(12)+p(4+4*l)+sum(p(4+m)+o(4+c) for m,c in zip(ms,cs))+l*p(4+rows+2+eta)+l*ht
  return B,V,round(64*eta-log2(comb(N,d+2)),1),ht*l-(k-1),round(log2(2*N+50),1),l*(1+ht)+l*ht+20
print('(N, height, openings, masks) (bytes, permutations to verify, bits of the test round, bits of the opening round, log2 of signer calls, lambda)')
for a in((864,5,27,6),(1472,6,23,6),(4352,8,17,6),(1408,6,22,6),(2432,7,19,6),(2304,7,18,6),(832,5,26,6),(4096,8,16,6),(1408,6,22,5),(2432,7,19,5),(4096,8,16,5)):print(a,S(*a))
