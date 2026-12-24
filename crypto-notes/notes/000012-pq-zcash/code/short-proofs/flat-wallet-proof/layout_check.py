# layout_check.py circuit xdump defs id[,rank] [mutant 1-3] : soundness check of the loader of dials and three-trees (gates, bits, gated outputs, 2- and 3-way selectors; 4 or 8 forms). defs = untrusted hints. Row polynomials are compared at two random points over GF(2^64), mod b^2 = b for bits.
import sys,struct,random,collections as C
av=sys.argv[1:]
def load(p):
  b=open(p,'rb').read(); v=struct.unpack('%dQ'%(len(b)//8),b); o=8; M={}
  for t in range(2):
    for s in range(32):
      nr,ne=v[o],v[o+1]; p=(0,)+v[o+2:o+2+nr]; e=v[o+2+nr:o+2+nr+4*ne]; o+=2+nr+4*ne; M[t,s]=[[(e[4*i],e[4*i+1:4*i+4]) for i in range(p[r],p[r+1])] for r in range(nr)]
  return v[:8],M
def km(a,b):
  r=0
  if a<b:a,b=b,a
  while b:
    t=b&-b; r^=a*t; b^=t
  while r>>64: h=r>>64; r=(r&(1<<64)-1)^h^h<<1^h<<3^h<<4
  return r
def ki(a):
  u,v,x,y=a,(1<<64)|27,1,0
  while u!=1:
    j=u.bit_length()-v.bit_length()
    if j<0:u,v,x,y,j=v,u,y,x,-j
    u^=v<<j;x^=y<<j
  return km(x,1)
h,M=load(av[0]); zb,ne,nwd,kb,tb=h[1:6]; Cp=1<<kb; NB=ne-zb; idn,rank=map(int,(av[3]+',0').split(',')[:2]); mut=int(av[4]) if len(av)>4 else 0
b=open(av[1],'rb').read(); w=struct.unpack('%dQ'%(len(b)//8),b); nb,NI,RD,kb2,nrw,nrf,ncn=w[:7]; o=12
L=open(av[2]).read().split('\n'); Cn,R0,NX=map(int,L[0].split()); nlw,nrl,nbt,nrb,SEL=w[7:12]; ONE=Cn<<10; W=C.defaultdict(dict); bad=C.Counter(); st=C.Counter()
def add(f,c,x):
  if x:
    f[c]=f.get(c,0)^x
    if not f[c]: del f[c]
for i in range(nrf):
  x=w[o+i]; col,row=x>>24&0xffff,x>>40; assert col<Cn and R0<=row<RD; add(W[x&0xffff,x>>16&255],col<<10|row,1)
bad['RF twice']=nrf-len(set(w[o:o+nrf])); o+=nrf; LW=[]
for i in range(nlw): LW.append([x-(1<<32) if x>>31 and j<30 else x for j,x in enumerate(w[o:o+36])]); o+=36
RL=[]
for i in range(nrl): n=w[o]; RL.append([(w[o+1+4*e]>>11,w[o+1+4*e]>>10&1,w[o+1+4*e]&1023,w[o+2+4*e:o+5+4*e]) for e in range(n)]); o+=1+4*n
BT={w[o+6*i+3]:(w[o+6*i+4],w[o+6*i+5]) for i in range(nbt)}; o+=6*nbt; RB=[w[o+6*i:o+6*i+6] for i in range(nrb)]; o+=6*nrb; UN=list(w[o:o+NB]); o+=NB+2800
for x,(c,z) in BT.items(): assert x>>10>Cn and c>>10<Cn and R0<=c&1023<RD and z<60
def grp(x): bad['bit group']+=x in BT and any(BT.get(x+1024*y)!=(BT[x][0]+1024*y,BT[x][1]) or BT[x][0]>>10&Cp-1 for y in range(Cp))
VW=[56,57]+list(range(44,56))+[64,65,66,67,68,69,70,71,58,59,60,61,62]; S=set(x[:5] for x in RB)
for x in RB:
  assert x[3] in BT and x[4]>=44 and VW[x[4]-44]==x[1]; add(W[x[0],x[1]],x[3],x[2])
  if kb and x[0]%Cp==0 and x[3]//1024%Cp==0 and all((x[0]+y,x[1],x[2],x[3]+1024*y,x[4]) in S for y in range(Cp)): grp(x[3])
assert len(S)==len(RB)
bad['CN twice']=ncn-len(set(w[o:o+2*ncn:2])); bad['RB twice']=nrb-len(set((x[0],x[1],x[3]) for x in RB))
for i in range(ncn): add(W[w[o]&0xffff,w[o]>>16],ONE,w[o+1]); o+=2
al=lambda es,rep,I:bool(rep and I&Cp-1) or any(sh and (not rep or blk&Cp-1) for blk,sh,wd,c in es)
def ex(es,y):
  f=[{},{},{}]
  for blk,sh,wd,c in es:
    if sh and not y: grp(blk<<10|wd)
    for j in range(3): add(f[j],(blk+sh*y)<<10|wd,c[j])
  return f
R={}
for i in range(nrw):
  x=w[o]; kind,slot,rep,I,n=x&255,x>>8&255,x>>16&255,x>>24&0xfffff,x>>44; es=[(w[o+1+4*e]>>16,w[o+1+4*e]&1,(w[o+1+4*e]&0xffff)>>1,w[o+2+4*e:o+5+4*e]) for e in range(n)]; o+=1+4*n
  bad['align']+=al(es,rep,I)+(I+(Cp if rep else 1)>1<<NI)+(slot>(43 if kind==2 else NX-1 if kind==3 else 37) or kind>3 or kind==3 and (I or rep))
  if kind==3: bad['form twice']+=(0,slot,3) in R
  if mut==1 and i==nrw//3: es=es[1:]
  for y in range(Cp if rep else 1):
    f=ex(es,y); g=R.setdefault((I+y,slot,kind),[{},{},{}])
    for j in range(3):
      for k,a in f[j].items(): add(g[j],k,a)
Z=[{},{},{}]; rg=lambda *k:R.get(k,Z); random=random.SystemRandom(); bad['NB']=NB>1<<NI; val=C.defaultdict(lambda:(random.getrandbits(64),random.getrandbits(64))); val[ONE]=(1,1)
def ev(f):
  a=b=0
  for k,c in f.items():
    x,y=val[k]
    if c==1:a^=x;b^=y
    else:a^=km(c,x);b^=km(c,y)
  return a,b
TG=((0,),(1,),(2,),(0,1),(1,2))
def poly(P,c,um=None):
  r=[list(ev(x)) for x in c]
  for k,(a,b) in enumerate(P):
    eb=[ev(x) if x else 0 for x in b]
    for i in range(3):
      if a[i] and (um is None or um[k]>>i&1):
        ea=ev(a[i])
        for j in range(3):
          if eb[j]:
            z=[km(ea[0],eb[j][0]),km(ea[1],eb[j][1])]
            for v in a[i]:
              if v in BT and v in b[j]:
                t=km(a[i][v],b[j][v])
                for u in(0,1): z[u]^=km(t,km(val[v][u],val[v][u])^val[v][u])
            for t in TG[i+j]: r[t][0]^=z[0]; r[t][1]^=z[1]
  return r
fp=lambda z:km(z[1],ki(z[0])) if z[0] else ('z',z[1]!=0)
K=set([('z',False)]); gate={}; pos=set(); byc=C.defaultdict(list); fz=lambda f:tuple(sorted(f.items()))
for i,q in enumerate(LW):
  for y in range(Cp if q[2] else 1):
    for t in range(3):
      if q[33+t]: g=q[30+t]+1024*y; bad['gate twice']+=g in gate or g in BT or g>>10<=Cn; gate[g]=(q[0],i)
for i,q in enumerate(LW):
  l,I,rep,s0,np_=q[:5]; um=q[5:13]; r=q[13:30]; n=sum(bin(x).count('1') for x in um[:np_]); assert l<3 and (l>=0 or np_==0) and s0+n<=63
  bad['align']+=sum(al(RL[r[k]],rep,I) for k in range(17) if k%8<np_ or k>15)+any(rep and q[33+t] and q[30+t]>>10&Cp-1 for t in range(3))
  if mut==3 and i==max(j for j in range(nlw) if LW[j][4]): um=[0]*8
  for y in range(Cp if rep else 1):
    for s in range(s0,s0+n): bad['slot twice']+=(l,I+y,s) in pos or I+y>=1<<NI; pos.add((l,I+y,s))
    P=[(ex(RL[r[k]],y),ex(RL[r[8+k]],y)) for k in range(np_)]; c=ex(RL[r[16]],y)
    bad['level']+=any(gate.get(v,(-9,0))[0]>=l for ab in P for f in ab for x in f for v in x)+any(gate.get(v,(-9,0))>=(l,i) for x in c for v in x)
    z=poly(P,c,um)
    for t in range(3):
      if q[33+t]:
        g=val[q[30+t]+1024*y]; K.add(fp([km(z[t][u],q[33+t])^g[u] for u in(0,1)]))
        if all(um[k]==1 for k in range(np_)): cc=dict(c[t]); add(cc,q[30+t]+1024*y,ki(q[33+t])); byc[fz(cc)].append([(a[0],b_[t]) for a,b_ in P])
rows={}
for (I,s,k) in R:
  if k<3 and not 36<=s<39: rows[I,s if s>=32 else s//8*8]=1
for (I,s) in rows:
  P=[(rg(I,x,0),rg(I,x,1)) for x in (range(s,s+8) if s<32 else [s])]; c=rg(I,s,2); assert s<39 or not any(P[0][0]); assert all(not any(rg(I,x,2)) for x in range(s+1,s+8)) or s>=32
  for j,z in enumerate(poly(P,c)):
    K.add(fp(z))
    if s<36 and all(not a[1] and not a[2] for a,b in P): byc[fz(c[j])].append([(a[0],b[j]) for a,b in P])
for f in list(R.values())+[[x] for x in W.values()]:
  for x in f: bad['unknown cell']+=any(v not in gate and v not in BT if v>>10>Cn else v!=ONE and not(v>>10<Cn and R0<=v&1023<RD) for v in x)
bad['out row a']=sum(bool(f[1] or f[2]) if s<38 else any(map(bool,f)) for (I,s,k),f in R.items() if k==0 and 36<=s<39)
bad['gate in W']=sum(v in gate for x in W.values() for v in x)
D={}
for s in L[1:]:
  if s: v=list(map(int,s.split())); D[v[0]]={v[i]:v[i+1] for i in range(1,len(v),2)}
wid=lambda x:((x>>8)-zb)<<7|(x&255)-166+44; named=set(range(46,50+NX))
def form(row,t,y):
  f=[{},{},{}]
  for x,c in row:
    if t==0 and x>>8>=tb: x+=y<<8
    named.add(wid(x))
    for j in range(3):
      for k,a in (D[wid(x)].items() if c[j] else ()): add(f[j],k,km(a,c[j]))
  return f
base={s:len(M[0,s])<<kb for s in range(32)}; F={}
for t in (0,1):
  for s in range(32):
    for r,row in enumerate(M[t,s]):
      for y in range(Cp if t==0 else 1):
        if row: F[s,base[s]+r if t else (r<<kb)+y]=form(row,t,y)
for ty,r in set((0 if s<3 else 3 if s==3 else 8,r) for s,r in F):
  g=lambda s:F.get((s,r),Z); z=poly([(g(0),g(1))] if ty==0 else [] if ty==3 else [(g(16+i),g(24+i)) for i in range(8)],g(2 if ty==0 else ty))
  miss=[t for t in range(3) if fp(z[t]) not in K]
  if miss==[2] or miss==[1]: miss=[] if fp([z[1][0]^z[2][0],z[1][1]^z[2][1]]) in K else miss
  bad['row%d'%ty]+=len(miss)
assert D[46]=={ONE:1}
for i in range(NX): bad['pub']+=rg(0,i,3)!=[D[47+i+i//4*3],{},{}]
bad['pub']+=any(fp(ev({**D[51+i],**{ONE:D[51+i].get(ONE,0)^(idn,rank,0)[i]}})) not in K for i in range(3))
X=lambda a,b:{k:a.get(k,0)^b.get(k,0) for k in set(a)|set(b) if a.get(k,0)!=b.get(k,0)}
# product bits and two-valued words from kept rows
pd={}; tw={}
for (I,s) in rows:
  if s<36:
    P=[(rg(I,x,0),rg(I,x,1)) for x in (range(s,s+8) if s<32 else [s])]; c=rg(I,s,2); T=[[],[],[]]
    for a,b in P:
      for i in range(3):
        for j in range(3):
          if a[i] and b[j]:
            for t in TG[i+j]: T[t].append((a[i],b[j]))
    for t in range(3):
      if len(T[t])==1:
        a,b=T[t][0]; u=(set(a)|set(b)|set(c[t]))-{ONE}
        if all(v in BT for v in u):
          for v in set(c[t])-set(a)-set(b)-{ONE}: pd.setdefault(v,[]).append((a,b,c[t]))
        elif len(u)==1:
          u=u.pop(); b=dict(b); cc=c[t]
          if a==cc: add(b,ONE,1); cc={}
          if not cc and u in a and u in b: tw[u]=(km(a.get(ONE,0),ki(a[u])),km(b.get(ONE,0),ki(b[u])))
oc=lambda b,t,k:rg(b,36+t//3,k)[t%3]; fus={}; assert all(u in D for u in named); inrow=set(k for f in F.values() for x in f for k in x if k<0); bad['free word in a row']=len(inrow)
if mut==2: UN[next(b for b in range(NB) if (b<<7)+63 in named and not UN[b])]=1
for b in range(NB):
  B=b<<7; g=lambda i:D[B+44+i] if B+44+i in named else W[b,VW[i]]; real=any(B+44+i in named for i in(1,18,19,20,21)); ad=any(B+44+i in named for i in(24,25,26))
  for i in ([0]+list(range(2,14)))*real+[22,23,24,25,26]*ad: bad['read']+=g(i)!=W[b,VW[i]]
  for t in range(4*real):
    if B+62+t in named:
      f=D[B+62+t]; off=t and UN[b]>>(t>1)&1; a=rg(b,36+t//3,0)
      if any(k<0 for k in f): k=min(f); bad['fused']+=f!={k:1} or k in fus or bool(a[1] or a[2]); fus[k]=None if off else ([(a[0],oc(b,t,1))],oc(b,t,2))
      else: bad['out']+=off or oc(b,t,2)!=f or bool(any(a) and any(rg(b,36+t//3,1)) and (oc(b,t,1) or a[1] or a[2]))
def sub(f,x):
  o={}
  for k,c in f.items(): add(o,ONE if k in x else k,km(c,x[k]) if k in x else c)
  return o
MK=126<<56
for b in range(NB):
  B=b<<7; g=lambda i:D[B+44+i] if B+44+i in named else W[b,VW[i]]
  if not any(B+44+i in named for i in(1,18,19,20,21)): continue
  lf=g(1); wl=W[b,57]; cur=lambda t:D[B+58+t]
  if SEL and wl==lf and all(W[b,64+t]==g(14+t) and not oc(b,4+t,2) and not oc(b,4+t,1) for t in range(4)): st['selector rows']+=1; continue
  bad['cur view']+=any(W[b,64+t] for t in range(4)); vs=set(v for v in lf if v!=ONE and (v not in BT or lf[v]&MK or lf[v]>>63)); cons=[]
  if any(v not in BT for v in vs):
    if len(set(lf)-{ONE})!=1 or min(vs) not in tw: bad['lf form']+=1; continue
    A=[{min(vs):x} for x in tw[min(vs)]]
  else:
    todo=list(vs)
    while todo:
      for a,b_,c in pd.get(todo.pop(),[])[:1]:
        cons.append((a,b_,c))
        for v in (set(a)|set(b_)|set(c))-vs-{ONE}: vs.add(v); todo.append(v)
    vs=sorted(vs); assert len(vs)<17; A=[{v:x>>i&1 for i,v in enumerate(vs)} for x in range(1<<len(vs))]
    A=[x for x in A if all(km(sub(a,x).get(ONE,0),sub(b_,x).get(ONE,0))==sub(c,x).get(ONE,0) for a,b_,c in cons)]
  st['values %d'%len(set(sub(lf,x).get(ONE,0)&MK for x in A))]+=1
  for x in A:
    l=sub(lf,x); l0=l.get(ONE,0); bad['lf']+=X(l,{ONE:l0&MK})!=sub(wl,x)
    for t in range(4):
      if l0>>63: bad['hi']+=oc(b,4+t,2)!=cur(t) or bool(oc(b,4+t,1)) or any(k<0 for k in cur(t))
      for j in range(3):
        if l0>>57+2*j+t//2&1:
          s_=g((10,2,6)[j]+t); f=cur(t); fr=[k for k in f if k<0]
          if fr: cand=[fus.get(fr[0])] if f=={fr[0]:1} else []; f={}
          else: cand=[(P,X(g(z+t),f)) for z in(10,2,6) for P in byc.get(fz(X(g(z+t),f)),[])]
          ok=not fr and fp(ev(X(s_,f))) in K
          for y in cand:
            if y and not ok:
              e=sub(y[1],x); good=1
              for a,b_ in y[0]:
                a=sub(a,x); good&=not(set(a)-{ONE})
                for k,c in sub(b_,x).items(): add(e,k,km(c,a.get(ONE,0)))
              ok=good and e==sub(X(s_,f),x)
          bad['mux']+=not ok
print(av[0],'SEL',SEL,'gates',len(gate),'bits',len(BT),dict(st),'FAULTS',{k:v for k,v in bad.items() if v})
live=set(v for f in R.values() for x in f for v in x if v in gate)
for i in sorted(range(nlw),key=lambda i:(-LW[i][0],-i)):
  q=LW[i]
  for y in range(Cp if q[2] else 1):
    ts=[t for t in range(3) if q[33+t] and q[30+t]+1024*y in live]
    if ts:
      for k in list(range(q[4]))+[8+k for k in range(q[4])]: live|=set(v for x in ex(RL[q[13+k]],y) for v in x if v in gate)
      c=ex(RL[q[29]],y); live|=set(v for t in ts for v in c[t] if v in gate)
print('dead gates',len(gate)-len(live),'of',len(gate),'; rows whose first gate is dead',sum(q[30+min(t for t in range(3) if q[33+t])] not in live for q in LW),'of',nlw)
