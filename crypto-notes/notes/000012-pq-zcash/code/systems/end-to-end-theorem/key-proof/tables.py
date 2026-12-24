# Writes tables.h for prover.c.
from fields import *
def lag(pts,l,p):
  r=1
  for k in pts:
    if k!=l: r=bm(r,bm(p^k,binv(l^k)))
  return r
def prod(v):
  r=1
  for x in v: r=bm(r,x)
  return r
# a polynomial basis of B for products of sliced values: t^16 = t^5+t^3+t^2+1
pw=lambda t,n:EXP[LOG[t]*n%65535]; t=next(t for t in range(2,65536) if pw(t,16)==pw(t,5)^pw(t,3)^pw(t,2)^1); TOC=[pw(t,k) for k in range(16)]; poly=solver(TOC)
ETA,EXT=range(24),range(24,49); Z=lambda p:prod(p^k for k in ETA)
def coeffs(p):   # the Lagrange polynomial of p among EXT, divided by Z(p)
  c=[binv(bm(Z(p),prod(p^k for k in EXT if k!=p)))]
  for k in EXT:
    if k!=p: c=[a^bm(b,k) for a,b in zip([0]+c,c+[0])]
  return c
MI=list(zip(*map(coeffs,EXT)))
tw=lambda c:[sum(sum((bm(c,1<<4*q+b)>>r&1)<<b for b in range(4))<<8*q+4 for q in range(4)) for r in range(16)]
il=lambda w:[sum((w>>2*i+h&1)<<i for i in range(32)) for h in(0,1)]
row=lambda n,v:'static const %s={%s};\n'%(n,','.join(hex(x) for x in v))
o='// written by tables.py\n'+row('u64 CB[16]',CB)+row('u64 LC[24]',[emb(binv(prod(l^k for k in ETA if k!=l))) for l in ETA])+row('u64 ETA[24]',map(emb,ETA))
o+=row('u32 TW[64][16]',[x for q in range(4) for n in range(16) for x in tw(n<<4*q)])+row('u16 LP[25][25]',[poly(x) for p in EXT for x in [lag(ETA,l,p) for l in ETA]+[Z(p)]])+row('u16 MI[25][25]',[poly(x) for r in MI for x in r])
o+=row('u16 BETA[10]',[poly(1<<g) for g in range(10)])+row('u16 TOC[16]',TOC)+row('u16 DUAL[12][16]',[bm(DUAL[c],1<<u) for c in range(4,16) for u in range(16)])+row('u16 PW[16][16]',[bm(1<<a,1<<b) for a in range(16) for b in range(16)])
wire=solver([km(CB[u],1<<h) for h in range(4) for u in range(16)]); o+=row('u64 WIRE[64]',[wire(1<<k) for k in range(64)])   # K over B, in the basis 1, X, X^2, X^3
o+=row('u32 RC[12][2]',[x for c in RC for x in il(c)])+row('u8 ROT[5][5]',[ROT[x,y] for x in range(5) for y in range(5)])+row('u32 WORD16[2][2]',il(WORD(TAG_KEY))+il(WORD(TAG_BLIND)))
for s,(t,r,g,d) in SETS.items(): o+='#if SET==%d\nenum{NT=%d,NR=%d};\n'%(s,t,r)+row('u8 GRIND[4]',g)+row('u8 DIG[4]',d)+row('u8 ID[32] __attribute__((aligned(4)))',ident(s))+'#endif\n'
open('tables.h','w').write(o)
