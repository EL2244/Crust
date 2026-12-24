# Single faults on the emulated prover of the 112-bit set. Output: faults_run.out
from common import *; import collections
R=random.Random(3); N=int(sys.argv[1]) if sys.argv[1:] else 600; x=inputs(R); t=Target(image(112,'-mllvm -ifcvt-limit=0'),req(x),procs=int(os.environ.get('NP',4))); good=t.clean['out']
halves=lambda w:[sum((w>>2*i+h&1)<<i for i in range(32)).to_bytes(4,'little') for h in(0,1)]   # the device keeps Keccak lanes bit-interleaved
r=TurboSHAKE256.new(data=x[0]+x[2]+x[3]+ident(112)+x[1]+x[4],domain=RAND).read(64); masks=b''.join(sum((halves(num(r[i:i+8])) for i in range(0,64,8)),[]))   # all masks follow from this key
a=list(struct.unpack('<16Q',secret(112,x[0])))+[WORD(TAG_KEY)]+[0]*8; d=theta_effect([xor(a[i::5]) for i in range(5)])
lane=[h for i in range(25) for h in halves(rol(a[i]^d[i%5],ROT[i%5,i//5]))]   # the first row of the witness, from which the secret key follows
def kind(r):
  o=r['out']
  if o==good: return 'honest reply'
  if good.startswith(o.rstrip(b'\0')): return 'a prefix' if any(o) else 'nothing'
  return 'other bytes'+', the seed'*(x[0] in o)+', the secret key'*all(h in o for h in lane)+', the mask key'*(masks in o)+', valid'*(verify(112,x[1],o)=='ok')
ph=[i+1 for i,m in enumerate(t.clean['marks']) if m[0]==30][1]
for r,name in enumerate(('address','length')):
  v=t.run([job(reg(ph,t.sym['port_send'],1,r,1<<b)) for b in range(20)]); print('one bit of the %s of the first piece sent:'%name,[(b,kind(q)) for b,q in enumerate(v) if 'the' in kind(q)[12:]],'| all',sorted(collections.Counter(map(kind,v)).items()),flush=True)
J=[]
for _ in range(N): p,a,n=R.choice([q for q in t.sites if q[0]>=2]); n=R.randint(1,n); J.append(job(skip(p,a,n) if R.random()<.5 else reg(p,a,n,R.randrange(13),1<<R.randrange(32))))
print(N,'skips and register flips, sites uniform:',sorted(collections.Counter(map(kind,t.run(J))).items())); t.close()
