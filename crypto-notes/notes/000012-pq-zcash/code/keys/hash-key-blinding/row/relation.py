# Word programs of the row: key = H_key(a), u = H_blind(alpha, key). The low 32-bit halves run the key call, the high halves the blinding call;
# the key is a hint checked at the end and u is a public input.
# blind: tagged blinding call. chain: u = compress(c_in; alpha|key), c_in public. close: the same as the last block of a hash.
import struct,os,json,hashlib,compiler as cc
from compiler import V,P,C,F,LO,HI,IV,L63
TK,TB_=201,202
CHAIN=bytes(32)   # the ledger's chain identifier
pre=lambda t,net=1,chain=None:b'pq-hash\0'+struct.pack('<3Q',0,t,net)+(chain or CHAIN)
IVW=[x>>32 for x in IV]
cv0=lambda t:struct.unpack('<8I',cc.b3c(IVW,struct.unpack('<16I',pre(t)),64,1))
def nm(x):
  d={}
  for i,a,M in x.t:d[i,a]=d.get((i,a),0)^M
  return V({(i,a,M) for (i,a),M in d.items() if M},x.c)
r32=lambda x,r:nm(x.ror(r).msk((LO>>r)*(LO+2))^x.ror(r+32).msk(F^(LO>>r)*(LO+2)))
GI=[(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]
def b3(cv,m,ln,fl,L):  # yields (p,q,other); gets u = (p+q)^other
  K=lambda c:C(c<<32*L);v=list(cv)+[K(x) for x in IVW[:4]+[0,0,ln,fl]]
  for r in range(7):
    for g,(a,b,c,d) in enumerate(GI):
      for j,(x,y) in enumerate(((16,12),(8,7))):
        t=yield v[a],v[b],V();u=yield t,m[2*g+j],v[d];v[a]=v[d]^u;v[d]=r32(u,x);u=yield v[d],v[c],v[b];v[c]=v[b]^u;v[b]=r32(u,y)
    m=[m[i] for i in (2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
  return [v[i]^v[i+8] for i in range(8)]
def zipl(s,G):
  R=[None,None];q=[next(g) for g in G]
  while None in R:
    p,r,o=[nm(q[0][i]^q[1][i]) for i in range(3)]
    if p.t or r.t or o.t:u=s.new();s.row(u,[(15,o),(14,p),(13,r)],L63^1<<31,F)
    else:u=C(((p.c&LO)+(r.c&LO)&LO|(p.c&HI)+(r.c&HI)&HI)^o.c)
    for i in(0,1):
      if R[i] is None:
        try:q[i]=G[i].send(u.msk((LO,HI)[i]))
        except StopIteration as e:R[i]=e.value;q[i]=(V(),V(),V())
  return R
def st(name):
  s=P(name);x=s.sec(16);ci=s.pub(4*(name[0]=='c'));u=s.pub(4);lo=[w.msk(LO) for w in x]
  g=b3([C(c) for c in cv0(TK)],lo,64,10,0)
  k,o=zipl(s,[g,b3([ci[i//2].rol(32-32*(i&1)).msk(HI) if ci else C(c<<32) for i,c in enumerate(cv0(TB_))],[w.msk(HI) for w in x],64,0 if name[:5]=='chain' else 10,1)])
  for i in range(8):s.row(None,[(15,nm(k[i]^o[i]^x[8+i].rol(32).msk(LO))),(15 if ci else 8,u[i//2].rol(32-32*(i&1)).msk(HI))],L63^1<<31,F)  # the row says ror(z+u,1) = 0
  s.build()
def pidk(n):  # chain of kind-8 calls over the program's numbers
  j=json.load(open('prog/%s.json'%n));t=iter(j['terms']);a=[j['NW'],j['NPI'],len(j['consts']),*j['consts'],len(j['kinds'])]+sum(([len(k)]+sum(k,[]) for k in j['kinds']),[])+[len(j['hd'])]+sum(([h]+sum((next(t) for _ in range(h)),[]) for h in j['hd']),[]);b=struct.pack('<%dQ'%len(a),*a);c=bytes(32)
  for i in range(0,len(b),128):c=hashlib.shake_128(c+b[i:i+128].ljust(128,b'\0')+struct.pack('<IBH',i>>7,8,0)).digest(32)
  return c
def cid(n,sh,H):return H(7,1,0,H(7,0,0,pidk(n),b'row\0'+struct.pack('<7I',*sh))[:32],bytes(32))[:32]
if __name__=='__main__':
  os.makedirs('prog',exist_ok=True)
  for n in('blind','chain'):st(n)
