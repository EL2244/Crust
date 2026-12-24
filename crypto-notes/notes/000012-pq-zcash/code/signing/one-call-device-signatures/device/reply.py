# What the host can read from a reply: the chain, the challenges, the opened columns, and the key once enough columns share their masks.
import struct
from functools import reduce
from blake3 import blake3
from kernels import mul,inv,tr,omega,basis,emul,KAPPA,PAD,M0
W=lambda b:list(struct.unpack('<%dQ'%(len(b)//8),b)); B=lambda w:struct.pack('<%dQ'%len(w),*w)
call=lambda tweak,key,block,n=32:blake3(block,key=key).digest(n,seek=64*tweak)
tweak=lambda t,cls,level,step,i:(11<<22|44<<12|level<<10|step<<8|cls<<6|t-20<<3|1)<<32|i
fixed=lambda t,k,n:blake3(b'',derive_key_context='pq shielded testap.%d.%d.%d'%(t,k,n)).digest()
def messages(t,std):
  """(long words, grinding bits) of the 34 messages."""
  a,r,h,s,z=(10,5,7,4,12 if t==23 else 8) if std else (9,3,5,3,10)
  return [(7*(t+19),a)]+[(4,r)]*13+[(4,h)]+[(4,r)]*7+[(2,s)]*6+[(4,r)]*5+[(2*(t+27),z)]
class Chain:
  def __init__(c,t,std): c.t,c.std,c.n=t,std,0; c.s=b'' if std else B([0x5041<<16|6|t<<32])+PAD[8:]; c.inputs=[]
  def step(c,w,nonce=None):
    """The value after the words w, and the chain after all but the last call."""
    if c.std:
      while len(c.s)//8+len(w)>128: k=128-len(c.s)//8; c.inputs.append(w[:k]); c.s=call(0,fixed(c.t,2,c.n),c.s+B(w[:k])); c.n+=1; w=w[k:]
      h=blake3(c.s+B(w),key=fixed(c.t,2,c.n)); f=lambda i:h.digest(32,seek=64*i)
    else:
      while len(w)>(8 if nonce is None else 7): c.inputs.append(w[:8]); c.s=call(tweak(c.t,1,0,0,c.n),c.s,B(w[:8])); c.n+=1; w=w[8:]
      s,n=c.s,c.n; f=lambda i:call(tweak(c.t,1,0,0,n),s,B(w+[i]*(nonce is not None)).ljust(64,b'\0'))
    c.inputs.append(w); return f
  def absorb(c,w,nonce=None): c.last=c.step(w,nonce); c.s=c.last(nonce or 0); c.n+=1
  def squeeze(c): return call(0,fixed(c.t,3,c.n-1),c.s) if c.std else call(tweak(c.t,1,0,1,c.n-1),c.s,PAD+PAD)
  def copy(c): d=Chain(c.t,c.std); d.n,d.s=c.n,c.s; return d
def cap(t,std,low):
  if std:
    for l in (3,4): low=[call(0,fixed(t,1,l),low[i]+low[i+1]) for i in range(0,len(low),2)]
    return low
  node=lambda s,h,a,b,c:call(tweak(t,3,1,h,s),a,b+c)
  return [node(s,3,*[node(s,h,*[(low[8*s:8*s+8]+[PAD])[i] for i in g]) for h,g in enumerate(((0,1,4),(2,3,5),(6,7,8)))]) for s in range(t)]
def tries(f,g):
  i=0
  while W(f(i))[3]&(1<<g)-1: i+=1
  return i
def read(t,std,ak,m,p):
  """The messages with nonce, chain before them and challenge; whether all are live and least; the opened points with rows 0 to 15."""
  if len(p)<256*t: return dict(msg=[],open=[])
  w=W(p[:len(p)//8*8]); c=Chain(t,std); top=W(b''.join(cap(t,std,[p[32*i:32*i+32] for i in range(8*t)])))
  if std: c.absorb(top+W(ak+m))
  else: c.absorb(W(ak+m)); c.absorb(top)
  r=dict(gamma=W(c.s+c.squeeze()),msg=[],live=True,least=True,open=[]); i=32*t
  for n,g in messages(t,std):
    if i+n+1>len(w): return r
    before=c.copy(); c.absorb(w[i:i+n],w[i+n]); v=W(c.s); r['msg'].append((w[i:i+n],w[i+n],before,v[0]|v[1]<<64)); r['live']&=not v[3]&(1<<g)-1; r['least']&=tries(c.last,g)==w[i+n] if r['live'] else False; i+=n+1
  v,q=W(c.s),W(c.squeeze()); bits=(v[3]|v[2]<<64|q[3]<<128)>>g; r['inputs']=c.inputs; n=28 if std else 32
  r['open']=[(64*s+(bits>>6*s&63),w[i+n*s:i+n*s+16]) for s in range(t) if i+n*s+16<=len(w)]; return r
rol=lambda x,n:(x<<n|x>>32-n)&2**32-1
def key_from_slots(x): return struct.pack('<8I',*[x[g][0]^rol(x[g][2],8) for g in range(4)],*[x[(g-1)%4][3] for g in range(4)])
def key_from_columns(t,cols):
  """Proposition 2: t + 19 distinct columns of one commitment give the trace. None if there are too few."""
  k=t+19; cols=sorted(dict(cols).items())[:k]
  if len(cols)<k: return None
  m=[basis(y,k)+list(v) for y,v in cols]
  for c in range(k):
    p=next(r for r in range(c,k) if m[r][c]); m[c],m[p]=m[p],m[c]; u=inv(m[c][c]); m[c]=[mul(x,u) for x in m[c]]
    for r in range(k):
      if r!=c and (r>c or t+1<=r<t+9) and m[r][c]: g=m[r][c]; m[r]=[x^mul(g,y) if y else x for x,y in zip(m[r],m[c])]
  T=sum(tr(1<<j)<<j for j in range(64)); bit=lambda i,j:bin(mul(mul(KAPPA,1<<i),m[t+1+j//16][k+j%16])&T).count('1')&1
  return key_from_slots([[sum(bit(i,32*w+l)<<l for l in range(32)) for w in range(4)] for i in range(4)])
# The verifier's public weights
P=[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]; prod=lambda v:reduce(emul,v,1); E=lambda w:[w[i]|w[i+1]<<64 for i in range(0,len(w),2)]
def power(a,n): r=1; [r:=emul(emul(r,r),a if b=='1' else 1) for b in bin(n)[2:]]; return r
def eq(r):
  v=[1]
  for x in r: p=[emul(a,x) for a in v]; v=[a^b for a,b in zip(v,p)]+p
  return v
def pad_weights(r):
  """The weights e_n after step 6."""
  c=[m[3] for m in r['msg']]; a,b=E(r['msg'][14][0]); e=[0]*80
  for i in range(6): x=power(c[0],2**i); e[2*i],e[2*i+1]=x^c[1+i],x^emul(c[1+i],c[1+i])
  for i in range(14):
    x=c[7+i+(i>6)]
    if i==7: e[52:55]=b^c[14],a^emul(c[14],c[14]),1
    e=[emul(w,x) for w in e]; e[12+2*i],e[13+2*i]=1,x^emul(x,x)
  for i in range(6): e[40+i],e[46+i]=1,c[22+i]
  return e
