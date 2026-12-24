# layout_check.py circuit xdump defs id [mutant 1-2] : soundness check of the loader output. defs = untrusted hints (word of the file -> form over cells)
import sys,struct,collections as C
av=sys.argv[1:]
def load(p):
  b=open(p,'rb').read(); v=struct.unpack('%dQ'%(len(b)//8),b); o=8; M={}
  for t in range(2):
    for s in range(32):
      nr,ne=v[o],v[o+1]; p=(0,)+v[o+2:o+2+nr]; e=v[o+2+nr:o+2+nr+4*ne]; o+=2+nr+4*ne; M[t,s]=[[(e[4*i],e[4*i+1:4*i+4]) for i in range(p[r],p[r+1])] for r in range(nr)]
  return v[:8],M
def km(a,b):
  r=0
  while b:
    t=b&-b; r^=a*t; b^=t
  while r>>64: h=r>>64; r=(r&(1<<64)-1)^h^h<<1^h<<3^h<<4
  return r
def ki(a):
  r=1
  for i in range(63): a=km(a,a); r=km(r,a)
  return r
h,M=load(av[0]); zb,ne,nwd,kb,tb=h[1:6]; Cp=1<<kb; NB=ne-zb; idn=int(av[3]); mut=int(av[4]) if len(av)>4 else 0
b=open(av[1],'rb').read(); w=struct.unpack('%dQ'%(len(b)//8),b); nb,NI,RD,kb2,nrw,nrf,ncn=w[:7]; o=7; assert nb==NB and kb2==kb
L=open(av[2]).read().split('\n'); Cn,SEL=map(int,L[0].split()); ONE=Cn<<10; W=C.defaultdict(dict)
def add(f,c,x):
  if x:
    f[c]=f.get(c,0)^x
    if not f[c]: del f[c]
for i in range(nrf):
  x=w[o+i]; col,row=x>>24&0xffff,x>>40; assert col<Cn and 4<=row<RD
  if mut!=1 or (x>>16&255)!=45 or (x&0xffff)!=NB//2: add(W[x&0xffff,x>>16&255],col<<10|row,1)
assert nrf==len(set(w[o:o+nrf])); o+=nrf+2800; assert ncn==len(set(w[o:o+2*ncn:2]))
for i in range(ncn): add(W[w[o]&0xffff,w[o]>>16],ONE,w[o+1]); o+=2
R=C.defaultdict(lambda:[{},{},{}]); pub={}
for i in range(nrw):
  x=w[o]; kind,slot,rep,I,n=x&255,x>>8&255,x>>16&255,x>>24&0xfffff,x>>44; o+=1
  assert not(rep and I&Cp-1) and all(not w[o+4*e]&1 or rep and not w[o+4*e]>>16&Cp-1 for e in range(n)) and I+(Cp if rep else 1)<=1<<NI
  for y in range(Cp if rep else 1):
    f=R[I+y,slot,kind]
    for e in range(n):
      z=w[o+4*e]
      for j in range(3):
        if not(mut==2 and i==nrw//2): add(f[j],((z>>16)+(z&1)*y)<<10|(z&0xffff)>>1,w[o+4*e+1+j])
  o+=4*n
D={}
for s in L[1:]:
  if s: v=list(map(int,s.split())); D[v[0]]={v[i]:v[i+1] for i in range(1,len(v),2)}   # negative key = word without cell
wid=lambda x:((x>>8)-zb)<<7|(x&255)-166+44
def form(row,t,y):
  f=[{},{},{}]
  for x,c in row:
    if t==0 and x>>8>=tb: x+=y<<8
    named.add(wid(x))
    for j in range(3):
      for k,a in (D[wid(x)].items() if c[j] else ()): add(f[j],k,km(a,c[j]))
  return f
named=set(range(46,54)); bad=C.Counter(); fz=lambda f:tuple(sorted(f.items())); assert D[46]=={ONE:1}
lin=set()
for (I,s,k),f in list(R.items()):
  if k==2 and s>=39:
    assert (I,s,0) not in R
    for x in f: lin.add(fz(x))
base={s:len(M[0,s])<<kb for s in range(32)}; used=set(); free=set()
for t in (0,1):
  for s in range(32):
    for r,row in enumerate(M[t,s]):
      for y in range(Cp if t==0 else 1):
        f=form(row,t,y); Rn=base[s]+r if t else (r<<kb)+y; q=Rn>>kb; I=(q>>2<<kb)+(Rn&Cp-1); lo=q&3
        free|=set(k for x in f for k in x if k<0)
        if s==3: bad['lin']+=any(x and fz(x) not in lin for x in f)
        else:
          key=(I,32+lo if s<3 else 8*lo+(s&7)*(s>8),s if s<3 else 2 if s<16 else int(s>=24)); used.add((I,key[1] if s<3 else 8*lo)); bad['prod']+=R[key]!=f; R[key+('ok',)]=1
for (I,s0) in used:   # a used row holds nothing else
  for s in range(s0,s0+(8 if s0<32 else 1)):
    for k in range(3): bad['extra']+=(I,s,k,'ok') not in R and any(R[I,s,k])
bad['free word in a kept row']=len(free)
for i in range(4): bad['pub']+=R[0,i,3]!=[D[47+i],{},{}]
bad['pub']+=[D[51],D[52],D[53]]!=[{ONE:idn} if idn else {},{},{}]
tw={}
for (I,s0) in used:
  if s0<32 and any(any(R[I,s,k]) for s in range(s0+1,s0+8) for k in(0,1)): continue
  a,b_,c=[R[I,s0,k] for k in range(3)]; u=set(k for x in a+b_+c for k in x)-{ONE}
  if len(u)!=1 or any(a[1:]+b_[1:]+c[1:]): continue
  u=u.pop(); a,b_,c=a[0],dict(b_[0]),c[0]
  if a==c: add(b_,ONE,1); c={}
  if not c and u in a and u in b_: tw[u]=(km(a.get(ONE,0),ki(a[u])),km(b_.get(ONE,0),ki(b_[u])))
mux=set(); fus={}
for key in [k for k in R if len(k)==3 and k[2]==0 and 32<=k[1]<38 and k[:2] not in used]:
  a,b_,c=[R[key[0],key[1],k] for k in range(3)]; assert not a[1] and not a[2]
  for j in range(3):
    if key[1]<36: mux.add((fz(a[0]),fz(b_[j]),fz(c[j])))
X=lambda a,b:fz({k:a.get(k,0)^b.get(k,0) for k in set(a)|set(b) if a.get(k,0)!=b.get(k,0)})
VW=[56,57]+list(range(44,56))+[64,65,66,67,68,69,70,71,58,59,60,61,62]; neg=C.defaultdict(list); st=C.Counter()
for u,f in D.items():
  for k in f:
    if k<0 and u in named: neg[k].append(u)
oc=lambda b,t,k:R[b,36+t//3,k][t%3]
for b in range(NB):
  B=b<<7; g=lambda i:D[B+44+i] if B+44+i in named else W[b,VW[i]]; real=any(B+44+i in named for i in(1,18,19,20,21)); ad=any(B+44+i in named for i in(24,25,26))
  for i in ([0]+list(range(2,14)))*real+[22,23,24,25,26]*ad: bad['read']+=g(i)!=W[b,VW[i]]
  if not real: continue
  for t in range(4):
    if B+62+t in named:
      f=D[B+62+t]
      if any(k<0 for k in f): k=min(f); bad['fused']+=f!={k:1} or k in fus; fus[k]=(fz(R[b,36+t//3,0][0]),fz(oc(b,t,1)),fz(oc(b,t,2)))
      else: bad['out']+=oc(b,t,2)!=f or bool(oc(b,t,1) and R[b,36+t//3,0][0])
for b in range(NB):
  B=b<<7; g=lambda i:D[B+44+i] if B+44+i in named else W[b,VW[i]]
  if not any(B+44+i in named for i in(1,18,19,20,21)): continue
  lf=g(1); u=set(lf)-{ONE}; c=lf.get(ONE,0); wl=W[b,57]; cur=lambda t:D[B+58+t]
  if SEL and wl==lf and all(W[b,64+t]==g(14+t) and not oc(b,4+t,2) and not oc(b,4+t,1) for t in range(4)): st['bz rows']+=1; continue
  if any(W[b,64+t] for t in range(4)): bad['cur view']+=1
  if u: u=u.pop() if len(u)==1 else None; v0,v1=tw.get(u,(0,0)); bad['two']+=u not in tw or lf[u]!=1 or (v0^v1)&~(126<<56)!=0 or v0==v1; be=fz({k:x for k,x in((u,ki(v0^v1)),(ONE,km(ki(v0^v1),v0))) if x})
  else: v0=v1=0
  l0,l1=c^v0,c^v1; bad['lf']+=wl!=({ONE:l0&~(126<<56)} if l0&~(126<<56) else {}); st['mux' if v0!=v1 else 'const']+=1
  for t in range(4):
    S=[[g((10,2,6)[j]+t) for j in range(3) if l>>57+2*j+t//2&1] for l in(l0,l1)]
    if l0>>63: bad['hi']+=oc(b,4+t,2)!=cur(t) or bool(oc(b,4+t,1)) or any(k<0 for k in cur(t))
    if not S[0] and not S[1]: continue
    if v0==v1: bad['sel']+=any(X(x,cur(t)) and X(x,cur(t)) not in lin for x in S[0]); continue
    if len(S[0])!=1 or len(S[1])!=1: bad['src']+=1; continue
    P,Q=S[0][0],S[1][0]; f=cur(t)
    if any(k<0 for k in f): k=min(f); bad['fused2']+=f!={k:1} or fus.get(k)!=(be,X(P,Q),fz(P)); st['fused']+=1; fus[k]=0
    else: bad['mux']+=(be,X(P,Q),X(P,f)) not in mux
print(av[0],'SEL',SEL,dict(st),'FAULTS',{k:v for k,v in bad.items() if v},'fused outs left',sum(1 for v in fus.values() if v))
if len(av)>5:
  pat=C.Counter(); ex={}
  for b in range(NB):
    B=b<<7
    if B+45 in named and len(set(D[B+45])-{ONE})>0:
      f=D[B+45]; k=(len(f),hex(f.get(ONE,0)),all(u in tw for u in set(f)-{ONE})); pat[k]+=1; ex.setdefault(k,b)
  print(pat)
  for k,b in ex.items():
    us=set(D[(b<<7)+45])-{ONE}; print(k,b,us)
    for key,f in list(R.items()):
      if len(key)==3 and any(u in x for x in f for u in us):
        s0=key[1] if key[1]>=32 else key[1]//8*8
        print('  ',key,[[{a:hex(c) for a,c in x.items()} for x in R[key[0],s,kk]] for s in (range(s0,s0+8) if s0<32 else [s0]) for kk in range(3) if any(R[key[0],s,kk])][:8])
