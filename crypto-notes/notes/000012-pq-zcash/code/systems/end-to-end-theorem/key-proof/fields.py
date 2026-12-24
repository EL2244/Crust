# The fields and constants of the key proof, on Python integers.
# K = GF(2)[X]/(X^64+X^4+X^3+X+1); F = K[z]/(z^2+z+X^61), an element being a + b*2^64; B = GF(2^16) in the coordinates of e_0..e_15, with e_0 = 1, e_u^2+e_u = e_(u-1).
from blake3 import blake3
M64=(1<<64)-1
def clmul(a,b):
  r=0
  while b: l=b&-b; r^=a*l; b^=l
  return r
def km(a,b): p=clmul(a,b); h=p>>64; h^=h>>60^h>>61^h>>63; return (p^h^h<<1^h<<3^h<<4)&M64
def fm(x,y): a,b,c,d=x&M64,x>>64,y&M64,y>>64; u=km(a,c); return u^km(km(b,d),1<<61)|(km(a^b,c^d)^u)<<64
def fpow(a,n,m=fm):
  r=1
  while n:
    if n&1: r=m(r,a)
    a=m(a,a); n>>=1
  return r
def finv(x): c=(x^x>>64)&M64|x>>64<<64; return fm(c,fpow(fm(x,c),M64-1,km))
def comb(rows,x):
  r=0
  while x: l=x&-x; r^=rows[l.bit_length()-1]; x^=l
  return r
def solver(rows):
  """A function that writes a vector of the span as a sum of rows."""
  piv={}
  for i,v in enumerate(rows):
    c=1<<i
    while v and v.bit_length() in piv: p,q=piv[v.bit_length()]; v^=p; c^=q
    if v: piv[v.bit_length()]=v,c
  def f(v):
    c=0
    while v: p,q=piv[v.bit_length()]; v^=p; c^=q
    return c
  return f
_as=solver([km(1<<i,1<<i)^1<<i for i in range(64)]); CB=[1]
for u in range(15): CB.append(_as(CB[-1]))
emb=lambda b:comb(CB,b); back=solver(CB)
_g=next(g for g in range(256,999) if all(fpow(emb(g),65535//p,km)!=1 for p in(3,5,17,257))); EXP=[1]; _m=[back(km(emb(_g),c)) for c in CB]
for _ in range(65534): EXP.append(comb(_m,EXP[-1]))
LOG=[0]*65536
for i,v in enumerate(EXP): LOG[v]=i
bm=lambda a,b:EXP[(LOG[a]+LOG[b])%65535] if a and b else 0
binv=lambda a:EXP[-LOG[a]%65535]
_tr=solver([sum((bm(1<<i,1<<v)>>15)<<v for v in range(16)) for i in range(16)]); DUAL=[_tr(1<<u) for u in range(16)]   # the trace is coordinate 15
# Keccak
RC=[];R=1
for r in range(24):
  v=0
  for j in range(7): v|=(R&1)<<(1<<j)-1; R=(R<<1^(R>>7)*0x71)&255
  RC.append(v)
RC=RC[12:]; ROT={(0,0):0}; x,y=1,0
for t in range(24): ROT[x,y]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
rol=lambda a,n:(a<<n|a>>64-n)&M64
def theta_effect(p): return [p[(x-1)%5]^rol(p[(x+1)%5],1) for x in range(5)]
_s=solver([sum(w<<64*i for i,w in enumerate([a^b for a,b in zip(p,theta_effect(p))])) for k in range(320) for p in[[(1<<k>>64*i)&M64 for i in range(5)]]])
J=theta_effect([_s(1)>>64*i&M64 for i in range(5)])   # theta^-1(u)[x,y,z] = u[x,y,z] + the sum, over bits dz of J[dx], of the parity of u at (x-dx, z-dz)
# parameter sets: columns opened, degree r, grinding bits, digest bytes
SETS={100:(23,18,(0,0,0,8),(51,51,51,49)),112:(25,19,(6,6,9,10),(55,55,55,54)),120:(26,19,(6,6,8,10),(59,59,59,58)),124:(27,19,(13,13,13,13),(60,60,60,60)),127:(27,19,(14,12,14,12),(62,64,64,64)),128:(27,19,(16,11,13,12),(61,62,62,62))}
ident=lambda s:blake3(b'key proof 1, TurboSHAKE256, least nonce '+repr(SETS[s]).encode()).digest()
WORD=lambda tag:tag<<51|0x9f<<56; TAG_KEY,TAG_BLIND=1,9
LEAF,NODE,TOP,MSG,LINK,RAND=2,3,4,5,6,7
point=lambda q,i:i&127|i>>7<<8|(q&3)<<9|q>>2<<12|1<<15
