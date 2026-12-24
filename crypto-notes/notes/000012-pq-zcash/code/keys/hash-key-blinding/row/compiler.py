# compiler: word programs -> prog/<name>.json.  Row: (xor A terms)&(xor B terms) = xor C terms
# Flags of a term: 1, 2, 4 for the sides A, B, C under mask M1; 8 for side C, rotated by one bit, under mask M2.
import json,struct
F=(1<<64)-1; L63=F>>1; LO=F>>32; HI=F^LO
rol=lambda x,r:((x<<(r%64))|(x>>((64-r)%64)))&F if r%64 else x
class V:  # xor of rol(word,r)&M, plus a constant
  def __init__(s,t=(),c=0): s.t=frozenset(t); s.c=c
  def __xor__(s,o): o=o if isinstance(o,V) else V((),o); return V(s.t^o.t,s.c^o.c)
  def rol(s,r): return V({(i,(a+r)%64,rol(M,r)) for i,a,M in s.t},rol(s.c,r))
  def ror(s,r): return s.rol(64-r)
  def msk(s,m): return V({(i,a,M&m) for i,a,M in s.t if M&m},s.c&m)
class P:
  def __init__(s,name): s.name=name; s.n=0; s.rows=[]; s.ins=[]; s.pin=[]
  def new(s,l=None):
    s.n+=1
    if l is not None: l.append(s.n-1)
    return V({(s.n-1,0,F)})
  def sec(s,k): return [s.new(s.ins) for _ in range(k)]
  def pub(s,k): return [s.new(s.pin) for _ in range(k)]
  def row(s,u,ops,M1,M2): s.rows.append((next(iter(u.t))[0] if u else None,ops,M1,M2))   # u: the word that the row defines; None: a check
  def build(s):
    live=set(); rows=[]
    for r in reversed(s.rows):
      if r[0] is None or r[0] in live: rows.append(r); live|={i for _,o in r[1] for i,_,_ in o.t}
    rows.reverse(); ix={}
    for i in [r[0] for r in rows if r[0] is not None]+s.ins+s.pin: ix[i]=len(ix)   # defined words, secret inputs, public words, constants
    npb=len(s.pin); nw=len(ix)-npb; assert nw%2==0; consts=[]; kinds=[]; terms=[]; hd=[]
    def kind(k):
      if k not in kinds: kinds.append(k)
      return kinds.index(k)
    def cst(c):
      if c not in consts: consts.append(c)
      return nw+npb+consts.index(c)
    for u,ops,M1,M2 in rows:
      t=[] if u is None else [(ix[u],kind(((ops[0][0],0,F,M1,M2),)))]
      for f,o in ops:
        t+=sorted(((ix[i],kind(tuple(sorted((f,a,M,M1,M2) for j,a,M in o.t if j==i)))) for i in sorted({x[0] for x in o.t})),key=lambda x:(x[1],x[0]))
        if o.c: t.append((cst(o.c),kind(((f,0,F,M1,M2),))))
      terms.extend(t); hd.append(len(t))
    d=dict(name=s.name,NI=len(s.ins),NW=nw,NPI=npb,NR=len(rows))
    sk={k for i,k in terms if i<nw}; od=sorted(range(len(kinds)),key=lambda k:k not in sk); kinds=[kinds[k] for k in od]; terms=[(i,od.index(k)) for i,k in terms]
    d.update(NC=len(consts),NK=len(kinds),NTM=len(terms),consts=consts,kinds=kinds,terms=terms,hd=hd)
    ser=json.dumps(d,sort_keys=True,separators=(',',':')); open('prog/%s.json'%s.name,'w').write(ser)
    print(s.name,{k:v for k,v in d.items() if isinstance(v,int)})
def iroot(n,k):
  lo,hi=0,1<<200
  while lo<hi:
    m=(lo+hi+1)//2
    if m**k<=n: lo=m
    else: hi=m-1
  return lo
PR=[p for p in range(2,20) if all(p%q for q in range(2,p))]
IV=[iroot(p<<128,2)&F for p in PR[:8]]
C=lambda c:V((),c)
def b3c(cv,m,ln,fl):
  v=list(cv)+[x>>32 for x in IV[:4]]+[0,0,ln,fl]; m=list(m); R=lambda x,r:(x>>r|x<<32-r)&LO
  for r in range(7):
    for g,(a,b,c,d) in enumerate([(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]):
      for j,(r1,r2) in enumerate(((16,12),(8,7))): v[a]=v[a]+v[b]+m[2*g+j]&LO; v[d]=R(v[d]^v[a],r1); v[c]=v[c]+v[d]&LO; v[b]=R(v[b]^v[c],r2)
    m=[m[i] for i in (2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
  return struct.pack('<8I',*[v[i]^v[i+8] for i in range(8)])
