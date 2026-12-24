# Makes the emulated device reuse its masks, and tries to recover the tag key from two replies (t = 33). Usage: reuse.py [trials] [processes]
import random
from concurrent.futures import ThreadPoolExecutor
from rig import *
from faults import *
N=int(sys.argv[1]) if len(sys.argv)>1 else 6; P=int(sys.argv[2]) if len(sys.argv)>2 else 4; R=random.Random(3); t=33; F='-mllvm -ifcvt-limit=0'
fw={n:firmware(t,F+' '+f,n) for n,f in dict(g='',n='-DNO_GATE',a='-DBUILD_ID=1',b='-DBUILD_ID=1 -DSWAP',o='-DBUILD_ID=1 -DNONCE0=0x100000',s='-DSWAP',p='-DNONCE0=0x100000').items()}
def altered(e,a,rnd,runs,op):
  """One bit of the final digest of one leaf, changed when its group's first node is hashed, in the given runs."""
  T=Target(e,a.request(rnd),procs=1); g=R.randrange(4*t); at=T.sym['signer_work']+384*(t+45)+8192+LEAF+R.randrange(256); bit=1<<R.randrange(8)
  pc=T.sym['nodes']; r,=T.run([job(*[mem(4+14*k,pc,g+1,at,bit,op) for k in runs])]); T.close(); return r['out'],T.clean['out']
LEAF=4096+768+384+768+3072+4+512
def trial(kind):
  while True:
    a=Case(R); r,s=R.randbytes(32),R.randbytes(32); d=lambda n,x=r:device(fw[n],a.request(x))['out']; k=a.keys; x=[]
    if kind==0: p=altered(fw['n'],a,r,[0],XOR)
    if kind==1: p=d('a'),d('b'); x=['swap']
    if kind==2: p=d('a'),d('o'); x=[k[64:96].hex()]
    if kind==3: p=d('g'),d('s'); x=['swap']
    if kind==4: p=d('g'),d('p'); x=[k[64:96].hex()]
    if kind in(5,6): p=altered(fw['g'],a,r,[0,1],XOR if kind==5 else R.choice([CLEAR,SET]))
    if kind==7: p=altered(fw['g'],a,r,[0,1],XOR)[0],d('g',s)
    if p[0]!=p[1]: return p,x,k[32:64].hex()   # a bit that is set or cleared may already have its value
def attack(j):
  (p,x,ask),i=j; n=['build/a%d.%d'%(i,k) for k in (0,1)]
  for f,b in zip(n,p): open(f,'wb').write(b)
  o=sp.check_output([BIN+'/attack',str(t)]+n+x,text=True).split()
  for f in n: os.remove(f)
  return o[3]==ask,int(o[0])
NAME=['one has a faulty digest, and there is no gate','two builds with one identifier, and different layouts of the masks','one identifier, nonces in different orders, attacker given nk','different identifiers, different layouts','different identifiers, nonces in different orders, attacker given nk',
  'a flipped bit of a final digest in both runs','a bit of a final digest set or cleared in both runs','a flipped bit in both runs, and different rnd']
for kind,n in enumerate(NAME):
  J=[trial(kind) for i in range(N)]; ok=check(t,[x for j in J for x in j[0]])
  with ThreadPoolExecutor(P) as ex: r=list(ex.map(attack,zip(J,range(N))))
  print('%s: ask recovered in %d of %d; whole replies %d of %d, accepted %d; distinct columns %s'%(n,sum(x[0] for x in r),N,sum(len(x)==26968 for j in J for x in j[0]),2*N,sum(ok),[x[1] for x in r]),flush=True)
