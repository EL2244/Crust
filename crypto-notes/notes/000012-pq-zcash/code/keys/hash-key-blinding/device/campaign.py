# Fault runs on the emulated signer. python3 campaign.py once|stuck|lasting FORMAT CHECK [RUNS]; CHECK = 1 is the self-checking form behind its known-answer test.
import os,sys,random,collections,multiprocessing as mp
import build as b,recover
from faults import Target,job,skip,stuck,CLEAR,SET
mode,name,check=sys.argv[1],sys.argv[2],int(sys.argv[3]); N=int(sys.argv[4]) if len(sys.argv)>4 else 2000; PROCS=int(os.environ.get('PROCS',len(os.sched_getaffinity(0))))
R=random.Random(7); f=recover.Format(name); seed,image,al,v=(R.randbytes(32) for _ in range(4)); a=b.secret(seed); y=b.prove.keymap(a)
def stored(k):   # the mask key as the device keeps it; all masks of a run follow from it
  x=int.from_bytes(k,'little'); return b''.join(sum((x>>64*j+2*i+h&1)<<i for i in range(32)).to_bytes(4,'little') for j in range(8) for h in(0,1)) if f.shake else k
def approval(): msg,noise,om,psi=(R.randbytes(32) for _ in range(4)); W.append(om); aux=al+W[0]+(v+psi)*f.shake; M.append(stored(b.mask_key(name,seed,msg,noise,image,aux))); return msg,aux,b.kit.request(1+check,seed,msg,noise,image,aux)
W=[]; M=[]; Q=[approval() for _ in range(3)]; msg,aux,_=Q[0]   # the host keeps alpha and omega
t=Target(b.device(name,check,'-DPROFILE -mllvm -ifcvt-limit=0',mode),Q[0][2],procs=PROCS); clean=t.clean['out']; assert b.verify(name,msg,aux,clean) is True
marks=[m for m,_ in t.clean['marks']]; sign=1+len(marks[:marks.index(40)+1])*check   # the first phase after the known-answer test
raw=lambda o:any(sum(x[i:i+4] in z for x in(a,seed) for i in range(0,len(x),4))>=8 for z in(o,*(o[k::4] for k in range(4))))   # as words, or as bytes of bit planes
def against_clean(o):   # one faulty reply and one clean reply to the same request
  if o==clean: return 'same reply'
  if not o: return 'nothing sent'
  if clean.startswith(o): return 'cut short'
  if raw(o): return 'KEY: secret bytes sent'
  if M[0] in o: return 'KEY: the mask key sent'
  p=f.locate(msg,aux,o,clean); q=f.places(msg,aux,clean); new=len(set(p)-set(q)-{None}); ok=', accepted' if len(o)==len(clean) and b.verify(name,msg,aux,o) else ''
  for z in [p]*(new>0)+([f.places(msg,aux,o)] if f.shake and p else []):   # points found in the clean tree, or read from the chain
    if f.host([(q,aux,clean),(z,aux,o)],y)==a: return 'KEY: with the clean reply'+ok
  return ('new columns' if new and f.shake else 'other bytes')+ok
def fresh(os_):   # three approvals on fresh messages and noise
  if any(map(raw,os_)): return 'KEY: secret bytes sent'
  if any(k in o for k,o in zip(M,os_)): return 'KEY: the mask key sent'
  if any(len(o)<len(clean) for o in os_): return 'cut short'
  r=[(f.places(m,x,o),x,o) for (m,x,_),o in zip(Q,os_)]; ok=', accepted' if all(b.verify(name,m,x,o[:len(clean)]) for (m,x,_),o in zip(Q,os_)) else ''
  for k,g in (('one reply, any observer',lambda:f.public(r[:1],f.constant())),('two replies, any observer',lambda:f.host(r[:1],y,[list(range(f.H))]) and f.plan(r[:2],[list(range(f.H))])),('one reply, the host',lambda:f.host(r[:1],y,[list(range(f.H))])),('two replies, the host',lambda:f.host(r[:2],y)),('three replies, any observer',lambda:f.public(r))):
    if g()==a: return 'KEY: '+k+ok
  return 'other bytes'+ok
def report(where,kinds):
  for k,n in sorted(collections.Counter(kinds).items()):
    c=collections.Counter(w for w,x in zip(where,kinds) if x==k); print('%6d  %s'%(n,k)+(': '+', '.join('%s %d'%x for x in c.most_common(8)) if 'KEY' in k or check and k not in('same reply','nothing sent') else ''))
pool=mp.Pool(PROCS); form=name+', self-checking'*check
if mode=='once':
  S=[R.choice([s for s in t.sites if s[0]>=sign]) for _ in range(N)]; print('%s: one instruction skipped once, %d runs of a repeated request'%(form,N))
  report([t.fn(s[1]) for s in S],pool.map(against_clean,[r['out'] for r in t.run([job(skip(p,pc,R.randrange(k)+1)) for p,pc,k in S])]))
if mode=='stuck':
  sym=sorted((x,n) for n,x in t.sym.items() if x>>24==0x20); A=[0x20000000+R.randrange(t.ram) for _ in range(N)]; F=[(x,1<<R.randrange(8),R.choice((CLEAR,SET))) for x in A]; where=[max(s for s in sym if s[0]<=x)[1] for x in A]
  for ph,txt in ((sign,'the request'),(1,'reset'))[:1+check]:
    print('%s: one bit of memory stuck from %s on, %d runs of a repeated request'%(form,txt,N)); report(where,pool.map(against_clean,[r['out'] for r in t.run([job(stuck(ph,*x)) for x in F])]))
if mode=='lasting':
  kernels='kfo is il ul mul mad sqr scatter gather planes polys blocks b3_compress b3_short'.split(); S=sorted({pc for p,pc,k in t.sites if p and(check or t.fn(pc) not in kernels)})
  print('%s: one instruction skipped at every execution, %d instructions%s, three approvals on fresh noise'%(form,len(S),', kernels left out'*(1-check)))
  first=[r['out'] for r in t.run([job(skip(1,pc,0)) for pc in S])]; live=[i for i,o in enumerate(first) if o and o!=clean]; more=[]
  for _,_,q in Q[1:]: more.append([r['out'] for r in t.run([dict(job(skip(1,S[i],0),patch=(40,q[40:]),phase=0)) for i in live])])
  kinds=['same reply' if o else 'nothing sent' for o in first]
  for i,k in zip(live,pool.map(fresh,[(first[i],x,z) for i,x,z in zip(live,*more)])): kinds[i]=k
  report([t.fn(pc) for pc in S],kinds)
t.close()
