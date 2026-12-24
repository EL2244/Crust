# Single bits flipped at random times in the signer's variables (not its counters, pointers, stack, latched inputs, instructions or flash). Prints flips.out.
from rig import *; from reply import *; from faults import *; import random,collections,itertools
t,std=23,0; N=int(os.environ.get('FLIPS',5000)); INPUTS=5; C=collections.Counter
names='digest keys+rows commit step1 step2 steps3-4 step5a step5b step6 weights steps7-8 step9 open'.split()
def inside(n,region):
  """Whether a flip in both runs is of the kinds that Proposition 4 covers: coefficients, columns, digests and nodes while committing or opening, and words on their way out."""
  return region=='chunk' or n in (2,12) and region in ('rows','transform','words','lane','low','high') or n in (1,11) and region in ('rows','words','lane')
kind=lambda r,good:'same' if r['out']==good else 'stopped' if good.startswith(r['out']) else 'changed'
one,two,both,where,out,valid=C(),C(),C(),C(),C(),0
for k in range(INPUTS):
  R=random.Random(k); x=[R.randbytes(32) for _ in range(4)]; T=Bench(t,std,x,slack=1.5); good=T.clean['out']; ak=kernels.keys(std,x[0],x[1])[2]
  F='m_rnd ask_cs ak_beta kc first tied tag chunk words lane low high'.split(); reg_=dict(zip(F+['rows','transform'],T.at(*['V.'+f for f in F],'A.coef','A.buf')))
  reg_.update(tags=(T.sym['tags'],512),block=(T.sym['block'],64),st=(T.sym['st'],32)); A=[(a+i,n) for n,(a,z) in reg_.items() for i in range(z)]
  S=[s for s in T.sites if 2<=s[0]<15]; cum=list(itertools.accumulate(s[2] for s in S))
  def draw(): (p,pc,n),=R.choices(S,cum_weights=cum); a,r=R.choice(A); return p,pc,R.randrange(n)+1,a,1<<R.randrange(8),r
  f=lambda d,run:mem(d[0]+13*run,*d[1:5]); n=N//INPUTS
  D1=[(draw(),i&1) for i in range(2*n)]; D2=[(draw(),draw()) for _ in range(n)]; D3=[draw() for _ in range(n)]
  res=T.run([job(f(d,r)) for d,r in D1]+[job(f(a,0),f(b,1)) for a,b in D2]+[job(f(d,0),f(d,1)) for d in D3]); ch=[]
  for (d,run),r in zip(D1,res): c=kind(r,good); one[c]+=1; where['run %d'%(run+1),names[d[0]-2],d[5]]+=c=='changed'
  for (a,b),r in zip(D2,res[2*n:]): c=kind(r,good); two[c]+=1; where['both',names[a[0]-2],a[5],names[b[0]-2],b[5]]+=c=='changed'
  for d,r in zip(D3,res[3*n:]):
    c=kind(r,good); both[c]+=1
    if c=='changed': i=inside(d[0]-2,d[5]); both['inside' if i else 'outside']+=1; out[names[d[0]-2],d[5]]+=not i; ch.append(r['out'])
  valid+=sum(check(std,t,[(ak,x[2],p) for p in ch])) if ch else 0; T.close()
print('one run:',dict(one),'\nboth runs, different flips:',dict(two),'\nwhere the changed replies were hit:',sorted((+where).items()))
print('both runs, the same flip:',{k:both[k] for k in ('same','stopped','changed')},'| of the changed: within Proposition 4',both['inside'],'outside',both['outside'],'still valid',valid,'\noutside, by part and variable:',sorted((+out).items()),flush=True)
R=random.Random(9); x=[R.randbytes(32) for _ in range(4)]; T=Bench(t,std,x); (tr_,_),=T.at('A.s.x'); pc=T.sym['trace_hash']
def spoil(word,copies): a,m=tr_+4*word+R.randrange(4),1<<R.randrange(8); return job(mem(phase(1,0),pc,0,a,m)) if copies==3 else job(*[mem(phase(n,r),pc,1,a,m) for n in R.sample((1,3,11),copies) for r in (0,1)])
for c in (1,2,3): r=T.run([spoil(w,c) for w in range(240)]); print('a bit of each of the 240 trace words, in',c,'of the three copies in both runs: nothing sent',sum(not q['out'] for q in r),'refusal codes',dict(C(q['cnt'][0] for q in r)))
r=T.run([spoil(w,3) for w in range(240,256)]); print('a bit of each of the 16 free words, in all copies: nothing sent',sum(not q['out'] for q in r),'refusal codes',dict(C(q['cnt'][0] for q in r))); T.close()
