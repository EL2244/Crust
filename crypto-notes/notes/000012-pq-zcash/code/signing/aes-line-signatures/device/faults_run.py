# The fault experiments of Section I, on our emulated signer. The attacker sees kappa, the bytes sent and the times between marks. Output: faults_run.out
from common import *; import itertools,collections
NP=int(os.environ.get('NP',4)); TRIALS,RANDOM=(int(a) for a in sys.argv[1:3]) if sys.argv[2:] else (10,2000); R=random.Random(2); rb=lambda:R.randbytes(32); FL='-mllvm -ifcvt-limit=0'
def public(kap):   # (pid, eta) from the key data
  f=lambda y,i:f(mul(y,y),i-1) if i else y; n=[mul(N[0],y)^mul(N[1],f(y,1))^mul(N[2],f(y,2))^f(y,3)^f(y,4) for y in range(256)]; k=lambda r:bytes(n.index(b)^0x63 for w in kap[2*r:2*r+2] for b in unpack8(w))
  r1=mix((2,3,1,1),k(0)); p=[0]*4+[r1[i]^r1[i-4] for i in range(4,16)]; p[:4]=[r1[i]^SB[p[12+(i+1)%4]]^(i==0) for i in range(4)]; rk=schedule(p); return bytes(p),xor(k(9),xor(rk[0],rk[10]))
def parse(s): w=W(s[:-23]); return dict(v=[w[91*e:91*e+55] for e in range(15)],sib=[w[91*e+55:91*e+91] for e in range(15)],R=w[1365:1369],A=w[1369:1377],n2=w[1377],n3=w[1378],x=s[-23:-8],f=W(s[-8:])[0])
secret=lambda seed,kap:next(o[16:] for n in range(99) for o in [B(h(0,6,15,0,n,W(seed)+gid(0)))] if o[:16]==public(W(kap))[0])
def from_points(kap,v,x,u,y):   # two points of one line give the slope
  if x==y: return None
  i=kinv(IO[x^y]); return secret_from_s1(*public(W(kap)),unpack8(km(v[2]^u[2],i))+unpack8(km(v[3]^u[3],i)))
def phase(t,mark,k=0): return [i+1 for i,m in enumerate(t.clean['marks']) if m[0]==mark][k]
def target(passes,x): return Target(image(0,passes,flags=FL),req(0,*x),procs=NP)
span=lambda r,mark,k=0:[b[1]-a[1] for a,b in zip(r['marks'],r['marks'][1:]) if a[0]==mark][k]

# 1. one pass that verifies: a flipped bit in an unopened leaf, then a clean replay
ok=0
for _ in range(TRIALS):
  x=rb(),rb(),rb(); k,s=sign(0,[x])[0]; t=target(1,x); r,=t.run([job(mem(phase(t,10),t.sym['hash_leaf'],256,t.sym['w']+3520+24,1))]); t.close(); a,b=parse(s),parse(r['out'])
  ok+=verify(0,k,x[1],r['out']) and any(from_points(k,a['v'][e],a['x'][e],b['v'][e],b['x'][e])==secret(x[0],k) for e in range(15))
print('one pass, one flipped bit in a leaf and a replay: valid signature and key in',ok,'of',TRIALS,flush=True)

# 2. two plain passes: sixteen faults, read from the length of the search for n3
def transcript(k,m,g):   # what V recomputes: alpha, Delta, the merge, P and A
  roots=[]
  for e in range(15):
    x,v=g['x'][e],g['v'][e]; o=v[52:]+v[:52]; c=h(0,0,e,x,g['f'],o[:12])[:3]
    for j in range(1,6): c=h(0,j,e,x,g['f'],c+o[3+9*j:12+9*j])[:3]
    for l in range(4): sb=g['sib'][e][9*l:9*l+9]; d=x>>2*l&3; c=h(0,15,e,256+x>>2*l+2,g['f'],sb[:3*d]+c+sb[3*d:])[:3]
    roots+=c
  c1=chain(0,1,g['f'],chain(0,0,0,gid(0),k),m+roots); c2=chain(0,2,0,c1,g['R']+[g['n2']]); al=tuple(c2[:2])
  for _ in range(4): al=emul(al,al)
  pw=lambda a,n:list(itertools.accumulate([(1,0)]+[a]*n,emul)); al=pw(al,19); De=pw(pack16(g['x']),16)
  ent=lambda p:[pack16(c) for c in zip(*[unpack8(v[p])+unpack8(v[p+1]) for v in g['v']])]; qs=[ent(ps(r)) for r in range(10)]; qt=[ent(pt(r)) for r in range(10)]
  z=ea(*[emul(De[16],emul(al[r],k[2*r:2*r+2])) for r in range(10)],*[emul(De[14],emul(al[10+r],ea(emul((255,255),De[2]),*[emul(beta(j),emul(qs[r][j],qt[r][j])) for j in range(16)]))) for r in range(10)])
  for r in range(10):
    for p in range(16):
      a=qs[0][p] if r==9 else ea(*[es(IO[IMC[d]],qs[r+1][p&12|p+d&3]) for d in range(4)]); b=qt[r][sr(p)]
      for i in range(5): z=ea(z,emul(De[16-2**i],emul(al[r],emul(beta(p),ea(es(IO[N[i]],a),es(IO[M[i]],b)))))); a=emul(a,a); b=emul(b,b)
  for i in range(4):
    u=ea(*[emul(beta(e),g['v'][e][pu(i):pu(i)+2]) for e in range(15)])
    for _ in range(i): u=emul(u,u)
    z=ea(z,emul(u,De[16-2**(i+1)]),emul(g['A'][2*i:2*i+2],De[16-2**i]))
  P=[w for e in range(15) for w in Gp(c2,[a^km(IO[g['x'][e]],b) for a,b in zip(G(c1,g['v'][e]),g['R'])])]; return c2,al,De[1],qs,P,[tuple(g['A'][2*i:2*i+2]) for i in range(4)]+[z]
ok=0;T=min(TRIALS,3)
for _ in range(T):
  x=rb(),rb(),rb(); k,s=sign(0,[x])[0]; g=parse(s); c2,al,De,qs,P,A=transcript(W(k),W(x[1]),g); st=chain(0,3,0,c2,P[:40]); t=target(2,x); t.limit*=4
  flip=lambda t,ph:[job(mem(ph,t.sym['g64'],1,t.sym['signer_work']+16*(176+j),1)) for j in range(16)]   # the byte of r_0 under t^1_j, once unpacked
  rs=t.run(flip(t,phase(t,13))); y=rb(); c,=t.run([job(patch=(40,y),phase=0)]); per=(span(c,14)-span(t.clean,14))/(parse(c['out'])['n3']-g['n3']); cand=[]; t.close()
  for j,r in enumerate(rs):
    n=g['n3']+round((span(r,14)-span(t.clean,14))/per); p=next(p for p in range(16) if sr(p)==j); lin=[emul(al[1],es(IO[M[i]],beta(p))) for i in range(5)]; c=emul(al[11],beta(j)); cj=[]
    for y in range(256):
      a=[w for i in range(5) for w in ea(A[i],lin[i],*[es(IO[y],c)]*(i==0),*[emul(c,ea(qs[1][j],es(IO[y],De)))]*(i==1))]; s5=h(0,3,15,5,0,st+P[40:]+a[:3])
      for n_ in(n-1,n,n+1):
        o=h(0,3,15,6,0,s5+a[3:]+[max(n_,0)])
        if not(o[1]>>56 or o[2]&15): cj.append(y)
    cand.append(cj)
  pub=public(W(k)); ok+=not any(r['out'] for r in rs) and any(secret_from_s1(*pub,bytes(c))==secret(x[0],k) for c in itertools.islice(itertools.product(*cand),50000))
print('two plain passes, sixteen aborted runs, timed: key in',ok,'of',T,flush=True)
t=target(5,x); rs=t.run(flip(t,phase(t,13,0))+flip(t,phase(t,13,1))); print('   five phases, the same faults in phase 2 or 3: bytes sent',sum(len(r['out']) for r in rs),'distinct running times',len({r['cycles'] for r in rs}),flush=True); t.close()

# 3. five phases, fresh m and rho: a flipped bit in a masked load, read from the refusals
ok=0
for _ in range(TRIALS):
  x=rb(),rb(),rb(); k,s=sign(0,[x])[0]; t=target(5,x); t.limit*=3; ph=phase(t,2)
  rs=t.run([job(reg(ph,t.sym['g64_mask']&~1,320+64+i//4+1,4+2*(i%4),1),patch=(40,rb()+rb()),phase=0) for i in range(128)]); t.close()
  ok+=secret_from_s1(*public(W(k)),sum((not r['out'])<<i for i,r in enumerate(rs)).to_bytes(16,'little'))==secret(x[0],k)
print('five phases, 128 safe errors with fresh m and rho: key in',ok,'of',TRIALS,flush=True)

# 4. the same fault in every pass, on the index of a random block
for passes in 2,5:
  ok=0
  for _ in range(TRIALS):
    x=rb(),rb(),rb(); k,s=sign(0,[x])[0]; t=target(passes,x); t.limit*=3; a=t.sym['string']
    pc=min(p for _,p,_ in t.sites if p>=a and t.asm(p)[0]=='bl'); r,=t.run([job(reg(1,pc,0,2,16,CLEAR))]); t.close()
    if r['out']: b=parse(r['out']); ok+=verify(0,k,x[1],r['out']) and any(from_points(k,b['v'][e],b['x'][e],b['v'][e+1],b['x'][e+1])==secret(x[0],k) for e in range(1,14,2))
  print('a cleared bit in the index of a random block, in every pass, %s: key from one valid signature in'%{2:'two plain passes',5:'five phases'}[passes],ok,'of',TRIALS,flush=True)

# 5. five phases, single faults at random sites
x=rb(),rb(),rb(); k,s=sign(0,[x])[0]; t=target(5,x); sites=[q for q in t.sites if q[0]>=2]; J=[]
for _ in range(RANDOM): p,a,n=R.choice(sites); n=R.randint(1,n); J.append(job(skip(p,a,n) if R.random()<.5 else reg(p,a,n,R.randrange(13),1<<R.randrange(32))))
sec=secret(x[0],k); st_=states(public(W(k))[0],sec)[0]; words=[x[0][i:i+8] for i in range(0,32,8)]+[sec[:8],sec[8:]]+[b for q in st_ for b in(q[:8],q[8:],B(pack16(q))[:8],B(pack16(q))[8:])]; C=collections.Counter(); g=parse(s)
for j,r in zip(J,t.run(J)):
  o=r['out']; c='emulator died' if r['status']==9 else 'honest signature' if o==s else 'nothing' if not any(o) else 'prefix' if s.startswith(o) else 'other bytes'
  if c=='other bytes':
    c+=', secret words'*any(w in o for w in words)+', valid'*(len(o)==len(s) and verify(0,k,x[1],o))
    if len(o)==len(s): b=parse(o); c+=', key'*any(from_points(k,g['v'][e],g['x'][e],b['v'][e],b['x'][e])==sec for e in range(15))
    c+=' (phase %d, %s)'%(max(m for m,_ in t.clean['marks'][:j['phase']] if m<7),t.fn(j['f'][0][2]))
  C[c]+=1
print('five phases,',RANDOM,'single skips and register flips, sites uniform:',sorted(C.items())); t.close()
