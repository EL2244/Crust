# run.py: the narrow set on the emulated Cortex-M4 against narrow.py, in two passes, on the hashing code of the wide set's firmware (shared/hash-tree-device) without FPU registers.
import os,sys,struct,random,statistics as st; from multiprocessing import Pool; os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path[:0]=['../../../shared/hash-tree-device']
import trees,kernels as kn,narrow as nr; from trees import kit,em,request
kn.FPU=False; os.makedirs('build',exist_ok=True)
def pair():
  k=kn.Kernel('pair',fpu=False,zero=range(12,16),vary=[3],outs=range(4)); k.e(kn.PUSH+';vmov %s,r2'%k.m(3)); k.e(k.start('r1')); k.out+=k.body; k.low(4); k.e('ldr r12,[sp];stm r12,{r0-r3};'+kn.POP)
  return k,'void b3_pair(u32 *out, const u32 *pre, u32 counter);\n'+k.header()
c=kn.chain(6,0); K=[c,kn.chain(6,1,c[0]),kn.chain(6,2,c[0]),kn.single('secret',4,6,''),kn.single('node',4,8,''),pair(),kn.search(6),kn.stream(),kn.absorb()]
open('build/kernels.s','w').write(kn.HEAD+''.join(k.text() for k,h in K)); open('build/kernels.h','w').write('#define TEST_ID {%s}\n'%', '.join(map(hex,struct.unpack('<8I',nr.ID)))+''.join(h for k,h in K))
e=kit.bare('build/narrow.elf',['narrow.c','build/kernels.s'],'-Ibuild -O2 -fno-unroll-loops -mllvm -ifcvt-limit=0')
def one(q):
  seed,m=q; vk=nr.public(seed); g=nr.sign(seed,m); u=em.run(e,request(1,seed,m)); return nr.verify(vk,m,g),nr.calls,u['out'][:len(g)]==g and u['cnt']==[0,len(g)],len(g),dict(u['marks'])[98]/1e6,u['flash'],u['ram']+u['stack']
R=random.Random(1); n=int(sys.argv[1]) if sys.argv[1:] else 128; J=[(R.randbytes(32),R.randbytes(32)) for _ in range(n)]
with Pool(int(os.environ.get('PROCS',4))) as P: ok,calls,eq,size,cy,fl,ram=zip(*P.map(one,J))
print('%d messages: accepted %d, calls to verify %s, device equal %d; mean bytes %.0f; million cycles mean %.1f, deviation %.1f; flash %d, RAM %d'%(n,sum(ok),set(calls),sum(eq),st.mean(size),st.mean(cy),st.stdev(cy),fl[0],ram[0]))
seed,m=J[0]; vk=nr.public(seed); g=nr.sign(seed,m); t=0
for _ in range(300): b=bytearray(g); j=R.randrange(8*len(g)); b[j//8]^=1<<j%8; t+=nr.verify(vk,m,bytes(b))
print('key equal',em.run(e,request(0,seed))['out'][:32]==vk,'| flips taken',t,'of 300')
