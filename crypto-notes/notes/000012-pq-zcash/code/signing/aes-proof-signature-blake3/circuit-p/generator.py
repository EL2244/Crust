# generator.py par.json g out : g verifiers of the signature with one shared appendix, op text with shadow (~) prover lines
import sys,json,struct,hashlib
P=json.load(open(sys.argv[1]));G_=int(sys.argv[2]);globals().update(P);M=2**64-1;WW=1<<61;MAT=3  # a weight of more than MAT terms gets a row of its own
def km(a,b):
  r=0
  while b:r^=a*(b&-b);b&=b-1
  h=r>>64;h^=h>>63^h>>61^h>>60;return (r^h^h<<1^h<<3^h<<4)&M
def kf(a,j):
  for _ in range(j):a=km(a,a)
  return a
zs=[(0,1)]
for _ in range(127):a,b=zs[-1];b=km(b,b);zs.append((km(a,a)^km(b,WW),b))
DJ=[DUAL]
for _ in range(63):DJ.append([km(a,a) for a in DJ[-1]])
IO7=[kf(a,7) for a in IO];pt=lambda p:__import__('functools').reduce(int.__xor__,[CB[i] for i in range(16) if p>>i&1],0);lg=lambda v:(v-1).bit_length()
L=[];ca={};ph='';st_={};sh=0;shr=set()
def op(*a):
  s=' '.join(map(str,a));q=sh and a[0]!='cst'
  if s in ca:return ca[s]
  if q:s='~'+s
  if s in ca:return ca[s]
  if a[0] not in('zero','pub','hv','hb'):ca[s]=len(L)
  L.append(s);k=st_.setdefault('~' if q else ph,{});k[a[0]]=k.get(a[0],0)+1;return len(L)-1
class Sh:
  def __enter__(s):global sh;sh+=1
  def __exit__(s,*a):global sh;sh-=1
SH=Sh();C=lambda c:op('cst','%x'%c);Z=C(0);O=C(1);kv=lambda a:int(L[a][4:],16) if L[a][:4]=='cst ' else None
def X(*a):a=[y for y in a if y!=Z];return op('xor',*a) if a[1:] else a[0] if a else Z
def S(c,a):return Z if c==0 or a==Z else a if c==1 else C(km(c,kv(a))) if kv(a) is not None else op('sc','%x'%c,a)
ad=lambda *e:(X(*[y[0] for y in e]),X(*[y[1] for y in e]));ez=lambda e:(S(WW,e[1]),X(*e));E0=(Z,Z);E1=(O,Z);ck=lambda c,e:(S(c,e[0]),S(c,e[1]));n1=lambda e:ad(e,E1)
fx=lambda e:e if sh else tuple(op('dot',y) if y!=Z else Z for y in e);hv=lambda e,t='':tuple(op('hv',y,*[t]*(t>'')) for y in e)
def dot(p,c=E0):
  q=[]
  for a,b in p:
    if b[1]==Z and (a[1]!=Z or kv(b[0]) is not None):a,b=b,a
    if E0 in(a,b):continue
    if a[1]==Z and kv(a[0]) is not None:c=ad(c,ck(kv(a[0]),b))
    else:q.append((a,b))
  k=[y for y in q if y[0][1]==Z];p=[y for y in q if y[0][1]!=Z]
  f=None
  while len(p)>4 or p and sh:
    g,p=p[:8],p[8:];q=op('fdot',*[v for a,b in g for v in(*a,Z,*b,Z)],*(f or (*c,Z)));f=[op('out',s,q) for s in range(3)];c=(X(f[0],S(WW,f[2])),X(f[1],f[2]))
  k=[(a[0],b) for a,b in k]+[y for a,b in p for y in((a[0],b),(a[1],ez(b)))]
  for i in range(0,len(k),8):c=tuple(op('dot',*[v for a,b in k[i:i+8] for v in(a,b[s])],c[s]) if any(b[s]!=Z for a,b in k[i:i+8]) else c[s] for s in(0,1))
  return c
mu=lambda a,b:dot([(a,b)])
def pr(q):
  while q[1:]:q=q[2:]+[mu(*q[:2])]
  return q[0] if q else E1
def sqs(v):
  r=[]
  for i in range(0,len(v),3):g=(v[i:i+3]+[Z,Z])[:3];q=op('fdot',*g,*g);f=[op('out',s,q) for s in range(3)];r+=[f[0],X(f[1],f[2]),f[1]]
  return r[:len(v)]
cj=lambda e,n:(X(e[0],S(zs[n][0],e[1])),S(zs[n][1],e[1]))
def chains(e,n):  # f(i,k) = e_i^(2^k), k <= n[i]; three word squarings a row, longest chains first
  r=[[y] for x in e for y in x];n=[y for y in n for _ in(0,1)]
  while 1:
    a=sorted([i for i in range(len(r)) if n[i]>=len(r[i])],key=lambda i:len(r[i])-n[i])[:3]
    if not a:break
    for i,y in zip(a,sqs([r[i][-1] for i in a])):r[i].append(y)
  return lambda i,k:cj((r[2*i][k],r[2*i+1][k]),k)
def eq(r,T=[E1]):
  for y in r:p=[mu(y,a) for a in T];T=[ad(a,b) for a,b in zip(T,p)]+p
  return T
def eqm(r):  # eq table from monomials
  T=[E1]
  for y in r:T=T+[mu(y,a) for a in T]
  for i in range(len(r)):T=[a if u>>i&1 else ad(a,T[u|1<<i]) for u,a in enumerate(T)]
  return T
def msk(a,b,n):  # sum_{v<n} eq(a,v) eq(b,v), and the full product
  if not a:return E1,E1
  h=1<<len(a)-1;m,f=msk(a[:-1],b[:-1],n if n<=h else n-h if n<2*h else h);t=ad(a[-1],b[-1],E1);F=mu(f,t)
  if n>=2*h:return F,F
  ab=mu(a[-1],b[-1]);return (mu(ad(t,ab),m) if n<=h else dot([(ab,ad(f,m))],F)),F
zero=lambda e,s:[op('zero',y,s) for y in e if y!=Z];AND=lambda a,c:op('out',2,op('alu',a,C(c),Z));es=lambda v:[*zip(v[::2],v[1::2])];fl=lambda e:[y for x in e for y in x]
def hc(T,k,v,hi=0,f=27,n=64):q=op('call',n,f,hi,T,*k,*(v+[Z]*8)[:8]);return [op('out',s,q) for s in range(4+4*hi)]
IV=[0xBB67AE856A09E667,0xA54FF53A3C6EF372,0x9B05688C510E527F,0x5BE0CD191F83D9AB]
def mid(w):  # BLAKE3 compression of a constant first block
  h=lambda q:[y>>s&0xffffffff for y in q for s in(0,32)];m=h(w);v=h(IV)+h(IV[:2])+[0,0,64,1]
  for r in range(7):
    for i,(a,b,c,d) in enumerate(((0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14))):
      for x,s,t in((m[2*i],16,12),(m[2*i+1],8,7)):v[a]=v[a]+v[b]+x&0xffffffff;y=v[d]^v[a];v[d]=(y>>s|y<<32-s)&0xffffffff;v[c]=v[c]+v[d]&0xffffffff;y=v[b]^v[c];v[b]=(y>>t|y<<32-t)&0xffffffff
    m=[m[i] for i in(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
  return [(v[i]^v[i+8])|(v[i+1]^v[i+9])<<32 for i in(0,2,4,6)]
def Hw(role,v,hd=[Z]*4):  # whole plain BLAKE3 on tag | head | v; gives (cv, block, length, flags) of the root compression
  t=('LS-AES P %d %s'%(FMT,role)).encode().ljust(32,b'\0');t=[int.from_bytes(t[i:i+8],'little') for i in(0,8,16,24)];v=list(v);assert 0<len(v)<=120 and len(t)==4
  k_=hc(Z,[*map(C,IV)],[*map(C,t)]+hd,0,1) if None in map(kv,hd) else [*map(C,mid(t+[*map(kv,hd)]))]
  while len(v)>8:k_=hc(Z,k_,v[:8],0,0);v=v[8:]
  return k_,(v+[Z]*8)[:8],8*len(v),10
out=lambda H,T,hi=0:hc(T,H[0],H[1],hi,H[3],H[2])
def coins(H,x,hi,gr,nc,nm,s=0):  # output blocks x + hi + 2^s f
  o=out(H,X(x,C(hi)),int(nc>2));c=o[:2]+o[4:];f=1
  if gr:zero([AND(o[3],(1<<gr)-1)],nm)
  while len(c)<nc:assert f<4;c+=out(H,X(x,C(hi|f<<s)),int(nc-len(c)>4));f+=1
  return o[:4],c[:nc]
def bits(w,pos):  # variables for the bits pos of w
  with SH:t=[op('tst',i,w) for i in pos]
  b=[op('hv',y,'bit') for y in t];zero([X(x,y) for x,y in zip(b,sqs(b))],'bit')
  zero([X(AND(w,sum(1<<i for i in pos)),*[S(1<<i,y) for i,y in zip(pos,b)])],'field');return b
def lroot(e,k):return tuple(op('lroot',j,k,*e) for j in(0,1))
n=nz+nt;gs=4<<nz;nr_=n-1-kap;ww=nw//8;pw_=npub//8+1;pr_=-(-pw_//k);NV=nw+npub+1;NH=kr+pr_;sym=lambda s:(s//k,s%k) if s<ww else (kr+(s-ww)//k,(s-ww)%k);by=[[] for _ in range(NV)]
gl_={}
for i in range(len(lin)//16):gl_.setdefault(json.dumps(lin[16*i:16*i+16]),[]).append((cl[i],mu_[i]))
lin=[y for q in gl_ for y in json.loads(q)];lw_=[*gl_.values()];nl=len(lw_)
for u,f in enumerate(x):
  for v,c in f:by[v].append((u,c))
def wiring(s0,s7,lw,tw,ka=(E1,E1),by=by,ex=lambda J,io:[]):  # weights s0 on x_u, s7 on sqrt x_u, lw on the linear claims -> {J: sum_s e_s^(2^J) X_sJ}
  o={}
  for j,sd,io in((0,s0,IO),(7,s7,IO7)):
    g=[ad(*[ck(io[c],sd[u]) for u,c in by[v]]) for v in range(NV)];g=[fx(y) if len(by[v])>MAT else y for v,y in enumerate(g)]+[E0]*8
    for J in range(j,64,8):
      ec,er=tw(J);z=[[] for _ in range(NH)]
      for s in range(ww+pw_):r,c=sym(s);z[r].append((ec[c],ad(*[ck(DJ[J][i],g[8*s+i]) for i in range(8)])))
      t=[(ka[j>0],dot([(er[r],dot(z[r])) for r in range(NH)]+ex(J,io)))]
      for q in range(nl*(j==0)):
        z=[[] for _ in range(NH)]
        for i in range(16):
          for v,c in lin[16*q+i]:r,cc=sym(v//8);y=ck(km(km(DJ[J][v%8],IO[c]),1<<i%8),ec[cc]);z[r].append(ez(y) if i&8 else y)
        t.append((lw[q],dot([(er[r],ad(*z[r])) for r in range(NH)])))
      o[J]=t
  return o
class R:pass
def front(g):
  global ph;w=R();w.o=0
  def rs(c):
    with SH:v=[op('rd',g,w.o+8*i,8) for i in range(c)]
    w.o+=8*c;return v
  rd=lambda c,t='':list(hv(rs(c),t));ph='hash';w.on=op('hb',rs(1)[0]);w.m=rd(4);w.pub=rd(4)
  gd=sid=[C(y) for y in gid];pb=w.pub
  if HID:  # riding words u, c; mu = H(u), w = h(u, mu, c)
    ph='blind';u=rd(HID,'u');pb=rd(2*ncl,'c');q=gd;u+=w.m[:20-HID];pb+=w.m[:20-HID]
    mv=out(Hw('pin',gd+u),Z,1)[:2*nmu];q=out(Hw('wrd',u[:HID]+mv+pb[:2*ncl]),Z)
    zero([X(a,b) for a,b in zip(q,w.pub)],'w');ph='hash'
  v=pb+(mv if HID else [])+w.m
  w.sid=out(Hw('sid',v,gd),Z);w.cap=rd(4*nc_,'cap');w.st=out(Hw('root',w.cap,w.sid),Z);w.e=0
  def rn(c,gr,nc,v=None,nb=1):
    global ph;p0=ph;ph='hash';v=rd(c,'msg%d'%w.e) if v is None else v;x=Z
    if gr:x=rd(1,'nonce')[0];zero([AND(x,M^(1<<8*nb)-1)],'nonce')
    q=116*(c>116)
    if q:w.st=out(Hw('abs',w.st+v[:q]),C(w.e))
    w.st,o=coins(Hw('round',w.st+v[q:]),S(4,x),w.e<<26,gr,nc,'grind');w.e+=1;ph=p0;return v,o
  _,w.G=rn(len(v)+4,g1,rows+1+eta,v=gd+v,nb=3)
  w.R,ta=rn(eta*(d+1),gt,2*n,nb=2);ta=es(ta);m0,r=rn(6,3,2,nb=2);r=tuple(r);Rz=[rn(4,1,2) for i in range(nz)];w.c=c=[tuple(y[1]) for y in Rz];cp,chi=map(tuple,rn(2,0,2))
  e0,d0=rn(2*T+2,0,2);o1,d1=rn(2,0,2);o2,co=rn(2,0,2*(1+T+ncl));co=es(co);Rd=[rn(2,0,2) for _ in range(3)];eps=es(e0)[:T];o=[es(e0)[T],tuple(o1),tuple(o2)]+[tuple(y[0]) for y in Rd];w.de=de=[tuple(d0),tuple(d1),co[0]]+[tuple(y[1]) for y in Rd]
  Rc=[rn(4,1,2) for _ in range(kap)];w.rho=rho=[tuple(y[1]) for y in Rc];V,w.J=rn(2*d,gq,-(-l//(64//hb)),nb=3);w.V=es(V)+[tuple(rd(2,'vtop'))]
  ph='twist1';f=chains([r]+c+rho+o,[2]+[1]*(nz+kap)+[1<<s for s in range(6)]);ph='front';p0=ad(f(0,2),r);zw=[p0,mu(r,p0),mu(f(0,1),p0)]+[y for i in range(nz) for y in(ad(ta[i],c[i]),ad(ta[i],f(1+i,1)))]
  r3=mu(r,f(0,1));w.Lh=[ad(r3,ck(pt(i),f(0,1)),ck(km(pt(i),pt(i)),r),E0 if i else E1) for i in range(4)];Sm=dot(zip(zw,es(m0)+[y for a in Rz for y in es(a[0])]));th=co[1:1+T];ce=eq(ta[nz:],[chi])[:T]
  y=dot([(chi,Sm),*zip(de,o),*zip(th,eps)],ad(cp,*[f(1+nz+kap+s,1<<s) for s in range(6)]))
  for s in range(kap):a=es(Rc[s][0]);y=dot([(rho[s],y),(ad(rho[s],f(1+nz+s,1)),a[1])],a[0])
  w.ka=[[eps[t],ce[t],mu(th[t],ce[t])] for t in range(T)];w.lw=[dot([(co[1+T+a],E1 if b<0 else es(mv)[b]) for a,b in q]) for q in lw_]
  E=eqm(rho);w.cols=[(rs(nr),rs(4*hh)) for _ in range(l)];w.a=es(rs(2*k*NH))
  with SH:h=[dot(zip(E,w.a[k*i:k*i+k])) for i in range(NH)];iv=tuple(op('linv',j,*E[-1]) for j in(0,1))
  w.h=h=[hv(y,'hint') for y in h];zero(dot([(E[-1],hv(iv))],E1),'rho');pv=[(y,Z) for y in pb+[O]]
  zero(dot([*zip(E,w.V[l:])]+[(h[kr+i],dot(zip(pv[k*i:k*i+k],E))) for i in range(pr_)],y),'vtop')
  ph='pads';gr={}
  for q in range(npad):a,b=divmod(pc[q],k);gr.setdefault((a,ps[q]),[[],[]])[q>=T+6].append(((th+de+zw)[q],E[b] if ps[q]>1 else ad(E[b],ez(E[b+1]))))
  w.at=at=[E0]*(rows-kr)+h[:kr]
  for (a,s),(u,v) in gr.items():
    y=dot(u+[(chi,dot(v))]);at[a]=ad(at[a],y)
    if s>1:at[a+1]=ez(y)
  at[-kr-2]=ad(*[ck(CB[i],rho[i]) for i in range(kap)]);at[-kr-1]=ez(at[-kr-2]);return w
def columns(w,psi):
  global ph;ph='merge';ri=(lambda e,i:e*(d+1)+i);U=[dot([((w.R[ri(e,i)],Z),psi[e]) for e in range(eta)],w.V[i]) for i in range(d+1)]
  rw=[dot([((w.G[e+r],Z),psi[e]) for e in range(eta)],(w.at+[E1,(Z,O)])[r]) for r in range(rows+2)]+psi;ph='bits';f=64//hb;B=[];xs=[]
  for i in range(0,l,f):q=min(f,l-i);b=bits(w.J[i//f],range(hb*q));B+=[b[hb*j:][:hb] for j in range(q)]
  for b,(cl,sb) in zip(B,w.cols):
    ph='hash';cl=hv(cl,'leaf');sb=hv(sb,'sib');ix=[Z]
    for v in range(hb-1,-1,-1):y=X(S(2,ix[0]),b[v]);a=C(v<<24);ix=[X(op('dot',X(y,a)),a) if v<=hh else y]+ix
    kk=out(Hw('leaf',cl,w.sid),ix[0])
    for v in range(hh):q=op('node',10,X(ix[v+1],C(v+1<<24)),*Hw('node',[Z],w.sid)[0],b[v],*kk,*sb[4*v:4*v+4]);kk=[op('out',s,q) for s in range(4)]
    ph='cap';t=[(y,Z) for y in b[hh:]];lo,hi=[fx(y) for y in eqm(t[:3])],eqm(t[3:]);q=len(lo)
    for j in range(5):zero(dot([(hi[a],dot([(lo[i],((w.cap[4*(q*a+i)+j] if j<4 else O),Z)) for i in range(q) if q*a+i<nc_])) for a in range(len(hi))],((kk+[O])[j],Z)),'cap' if j<4 else 'range') if j<4 or nc_&nc_-1 else 0
    ph='col';xf=[fx((X(*[S(CB[j-q],b[j]) for j in range(q,hb)]),Z)) for q in range(lg(d+1))];xs.append(xf[0])
    def te(v,c):
      T=[E1]
      for a in v:T+=[mu(a,y) for y in T[:c-len(T)]]
      return T
    xl=te(xf[:3],8);xh=te(xf[3:],d//8+1);zero(dot([*zip(xl,U)]+[(xh[a],dot(zip(xl,U[8*a:]))) for a in range(1,len(xh))]+[((a,Z),y) for a,y in zip(cl,rw)]),'col')
  ph='distinct';y=pr([ad(xs[i],xs[j]) for i in range(l) for j in range(i)])
  with SH:iv=op('kinv',y[0])
  zero(dot([(y,(op('hv',iv),Z))],E1),'distinct')
assert G_<64 and kr<=1<<nr_ and nl<=16 and gq>0 and gt>0 and hb<=16 and kap+n+11<64 and d<64 and not plain
W_=[front(g) for g in range(G_)];st=[C(y) for y in gid];an=0
def ar(v,gr,nc=1):  # a round of the shared appendix
  global st,an,ph;p0=ph;ph='apphash';v=fl(v);c=Z;hi=an<<26;i=0
  while len(v)>116:st=out(Hw('appabs %d'%G_,st+v[:116]),C(hi|i));v=v[116:];i+=1
  H=Hw('app %d'%G_,st+v)
  if gr:
    with SH:c=op('grind',H[2],H[3],3,'%x'%((1<<gr)-1),C(hi),*H[0],*H[1])
    c=op('hv',c,'anonce');zero([AND(c,M^0xffffff)],'anonce')
  st,o=coins(H,c,hi,gr,2*nc,'agrind',24)
  an+=1;ph=p0;return es(o)[:nc]
co=ar([y for w in W_ for y in es(w.st)+w.h],lg(nr_),eta+nr_+pr_);psi,p,pp=co[:eta],co[eta:eta+nr_],co[eta+nr_:]
for w in W_:columns(w,psi)
ph='shared';Er=eqm(p)[:kr]+pp;ph='app';q=[]
for w in W_:
  w.T=dot(zip(Er,w.h))
  with SH:w.f=[dot(zip(Er,w.a[j::k])) for j in range(k)]
for s in range(kap):
  for w in W_:
    with SH:w.d=[ad(a,b) for a,b in es(w.f)];m=dot(zip(eq(w.rho[s+1:]),w.d))
    w.x=hv(m,'acol')
  q+=ar([w.x for w in W_],0)
  for w in W_:
    w.T=dot([(ad(q[s],w.rho[s]),w.x)],w.T)
    with SH:w.f=[dot([(q[s],b)],a) for a,b in zip(w.f[::2],w.d)]
ph='chains';lt=q+p;fq=chains(lt+pp,[63]*(len(lt)+pr_));ph='shared';twc={J:([*map(fx,eqm([fq(i,J) for i in range(kap)]))],eqm([fq(kap+i,J) for i in range(nr_)])[:kr]+[fq(n-1+i,J) for i in range(pr_)]) for J in range(64) if J%8 in(0,7)};tw=twc.get
with SH:
  et=[eq([fq(nz-1+i,J) for i in range(nt)]) for J in range(64)]
  for w in W_:
    l8=eq(w.c[:1],w.Lh);w.la=eq(w.c[1:],l8);w.tb=[[mu(w.ka[u//gs][j],w.la[u%gs]) for u in range(ng)] for j in range(3)]+[w.lw+[E0]*ng];Y=wiring(w.tb[2],w.tb[1],w.lw,tw);w.Y=[];nn=[[ad(ck(D2[j],y[0]),ck(D1[j],y[1])) for y in w.ka] for j in range(8)]
    for J in range(64):a,b=msk([fq(i,J) for i in range(nz-1)],w.c[1:],(ng-(T-1)*gs)//8);w.Y.append(dot([(ad(*[ck(DJ[J][i],l8[i]) for i in range(8)]),dot([(b,dot(zip(et[J][:T-1],nn[J%8]))),(a,mu(et[J][T-1],nn[J%8][T-1]))]))]+Y.get(J,[])))
def ev(Y,de):
  if len(Y)==1:return Y[0]
  h=len(Y)//2;return dot([(de[lg(h)],lroot(ev(Y[h:],de),h))],ev(Y[:h],de))
fs={};sg={}
for s in range(5,-1,-1):
  for w in W_:
    with SH:m=lroot(ev(w.Y[1<<s:],w.de),1<<s)
    w.w=[hv(m,'adesc')]+getattr(w,'w',[])
  c=ar([w.w[0] for w in W_],lg(G_) if s==0 else 0,1+(s==0 and G_>1));sg[s]=c[0]
  with SH:
    f=chains(c[:1],[(1<<s)-1])
    for w in W_:w.Y=[dot([(f(0,j),w.Y[j+(1<<s)])],w.Y[j]) for j in range(1<<s)]
ga=c[-1];ph='chains';fs=chains([sg[s] for s in range(6)],[(1<<s)-1 for s in range(6)]);Tt=E0
for w in W_:ph='twist2';f=chains(w.w,[1<<s for s in range(6)]);ph='app';Tt=dot([*zip(w.de,w.w)]+[(sg[s],f(s,1<<s)) for s in range(6)]+[(ga,Tt)],w.T)
with SH:
  U=4<<n;Rt=[E0]*(4*U)
  for w in W_:Rt=[dot([(ga,Rt[i])],w.tb[i//U][i%U]) if i%U<ng else E0 for i in range(4*U)]
  SJ=[E1]
  for s in range(6):SJ+=[mu(fs(s,j),SJ[j]) for j in range(1<<s)]
  se=[];sp=[]
  for J in range(64):ec=eq([fq(i,J) for i in range(kap)],[SJ[J]]);se.append(eq([fq(kap+i,J) for i in range(nr_)],ec));sp.append([mu(fq(n-1+i//k,J),ec[i%k]) for i in range(pw_)] if J%8 in(0,7) else 0)
  kd=lambda c,e:tuple(op('dot',*[v for a,b in zip(c,e) for v in(C(a),b[s])]) for s in(0,1))
  hB=[[kd([DJ[J][u%8] for J in range(j,64,8)],[se[J][u//8] for J in range(j,64,8)]) for j in range(8)] for u in range(U)]
  hA={j:[hB[v][j] if v<nw else kd([DJ[J][v%8] for J in range(j,64,8)],[sp[J][v//8-ww] for J in range(j,64,8)]) for v in range(NV)] for j in(0,7)};fw=lambda f,j:ad(*[ck((IO7 if j else IO)[c],hA[j][v]) for v,c in f]);xx=x+[[]]*U
  fl_=[ad(*[(ez if i&8 else lambda y:y)(ck(1<<i%8,fw(lin[16*t+i],0))) for i in range(16)]) for t in range(nl)]+[E0]*U
  Ft=[kd(D2,hB[u]) for u in range(U)]+[ad(kd(D1,hB[u]),fw(xx[u],7)) for u in range(U)]+[fw(xx[u],0) for u in range(U)]+fl_[:U]
xi=[];ms=[]
for s in range(n+4):
  with SH:dr=[ad(a,b) for a,b in es(Rt)];df=[ad(a,b) for a,b in es(Ft)];m=[dot(zip(Rt[::2],Ft[::2])),dot(zip(dr,df))]
  m=[hv(y,'asum') for y in m];xi+=ar(m,1);ms.append(m)
  with SH:Rt=[dot([(xi[s],b)],a) for a,b in zip(Rt[::2],dr)];Ft=[dot([(xi[s],b)],a) for a,b in zip(Ft[::2],df)]
ph='shared';f=chains(xi,[1]*len(xi))
for s,m in enumerate(ms):Tt=dot([(xi[s],Tt),(ad(xi[s],f(s,1)),m[1])],m[0])
eh=eqm(xi[:2]);e_t=eqm(xi[2+nz:2+n]);ek=eqm(xi[2+n:]);etk=[[mu(a,b) for b in ek[:3]] for a in e_t[:T]]
ph='table';l8=eqm(xi[:3]);lo=[*map(fx,eqm(xi[:4]))];a=[*map(fx,eqm(xi[4:7]))];b=eqm(xi[7:2+n]);hi=[mu(b[i//8],a[i%8]) for i in range(ng//16)];pa={}
# the round pattern (16 wires -> the next 16 inputs) is a tensor; all other terms go through classes of equal rounds
for u,f in enumerate(x):
  for v,c in f:pa.setdefault((v//16,u//16),[]).append((v%16,u%16,c))
cm_=[*map(tuple,pa.values())];cm_=max(set(cm_),key=cm_.count);Hs={};cs={};b2=[[] for _ in by];la=[]
for (v,u),f in pa.items():
  if tuple(f)==cm_ and v<ng//16:Hs.setdefault(v,[]).append(hi[u])
for u in range(ng//16):cs.setdefault(tuple((16*v+i,j,c) for (v,t),f in sorted(pa.items()) if t==u and not(tuple(f)==cm_ and v<ng//16) for i,j,c in f),[]).append(hi[u])
for f,h in cs.items():
  for v,j,c in f:b2[v].append((len(la)+j,c))
  h=ad(*h) if len(h)<3 else fx(ad(*h));la+=[mu(h,lo[j]) if any(y[1]==j for y in f) else E0 for j in range(16)]
def ex(J,io):
  a=eqm([fq(i,J) for i in(1,2,3)]);b=eqm([fq(i,J) for i in range(4,n-1)]);f=[ad(*[ck(km(DJ[J][i%8],io[c]),lo[j]) for i,j,c in cm_ if i//8==t]) for t in(0,1)];a=[*map(fx,a)] if n>7 else a
  return [(dot([(y,dot([(a[i],ad(*Hs.get(8*r+i,[]))) for i in range(8)])) for r,y in enumerate(b)]),dot([(fq(0,J),ad(*f))],f[0]))]
ls=[mu(ek[3],y) for y in [mu(hi[0],y) for y in lo[:nl]]];ph='app';Rv=E0
for w in W_:a,b=msk(xi[2:2+nz],w.c,(ng-(T-1)*gs)//4);Rv=dot([(ga,Rv),*zip(ls,w.lw),(dot(zip(eh,w.Lh)),dot([(b,dot(zip(fl(etk[:-1]),fl(w.ka[:-1])))),(a,dot(zip(etk[-1],w.ka[-1])))]))])
ph='wiring';Y=wiring(la,la,ls,tw,(ek[2],ek[1]),b2,ex)
ph='twists';el=[[mu(e,y) for y in l8] for e in ek[:2]];F=[]
for J in range(64):
  t=[ad(fq(i,J),xi[3+i],E1) for i in range(n-1)]+[ad(*[ck(km(DJ[J][i],(D2,D1)[e][J%8]),el[e][i]) for e in(0,1) for i in range(8)])]
  while t[2:]:t=t[2:]+[mu(*t[:2])]
  F.append([tuple(t)]+Y.get(J,[]))
F=[dot(F[j]+[(fs(5,j),dot(F[j+32]))]) for j in range(32)]
for s in range(4,-1,-1):F=[dot([(fs(s,j),F[j+(1<<s)])],F[j]) for j in range(1<<s)]
zero(dot([(Rv,F[0])],Tt),'final');ph='list';kk=[Z]*4;cv=lambda s:[C(y) for y in struct.unpack('<4Q',hashlib.sha256(s).digest())]  # keys of the two list calls
for w in W_:kk=[X(a,op('gate',X(a,b),w.on)) for a,b in zip(kk,hc(Z,cv(b'pq-list'),kk+hc(Z,cv(b'pq-row'),w.m+w.pub,0,10),0,10))]
for i in range(4):op('pub',i+1,kk[i])
open(sys.argv[3],'w').write('# %d %d\n'%(G_,W_[0].o-72)+'\n'.join(L)+'\n')
for p,v in st_.items():print({'':'constants','~':'shadow'}.get(p,p),{a:b for a,b in v.items() if a in('dot','fdot','call','node','alu','hv','hb','lroot','sc')})
print('lines',len(L),'record',W_[0].o)
