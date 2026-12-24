# Compares the device signer with the Rust signer, and counts emulated cycles, RAM and flash. Output: run.out
from common import *; from multiprocessing import Pool; import math
N=int(sys.argv[1]) if sys.argv[1:] else 40
def one(a): return em.run(*a)
def traced(a): os.environ['TR']='1'; return next(t for m,t in em.run(*a)['trace'] if m==14)
def left(e,q):   # nonzero words of scratch memory and of the stack below the signer's frame, when phase 4 starts and after the run
  t=Target(e,q,procs=1); p=[m for m,_ in t.clean['marks']].index(4)+1; a=t.sym['grind']; b=t.flash[a-0x08000000:]; r,=t.run([job(code(p,a,b[0]),code(p,a+1,b[1]^0xde),dump=True)]); t.close(); assert r['status']==2
  w=t.sym['w']-0x20000000; n=min(v for v in t.sym.values() if v>t.sym['w'])-0x20000000
  return [sum(m[i:i+4] not in(bytes(4),b'\xa5'*4) for i in [*range(w,n,4),*range(len(m)-4096,len(m)-256,4)]) for m in(r['ram'],t.clean['ram'])]
if __name__=='__main__':
  P=Pool(int(os.environ.get('NP',4))); R=random.Random(1); em.host(em.HERE+'/emulator.c','build/emulator')
  (k,s),=sign(0,[(bytes(32),)*3]); k,m,s=k.hex(),'00'*32,s.hex()   # the Rust verifier answers 0 to malformed requests
  assert ref(['verify 0 '+' '.join(x) for x in((k,m,s),(k,m),(k[:-16],m,s),(k,m[2:],s),(k,m,s[2:]),(k,m,'g'+s[1:]),(k,m,s,s))]+['verify',''])==['1']+['0']*8
  for z,plain in((0,0),(0,1),(1,0)):
    e=image(z,5,plain); X=[tuple(R.randbytes(32) for _ in range(3)) for _ in range(N)]; S=sign(z,X); O=P.map(one,[(e,req(z,*x)) for x in X]); fixed=[];cost=[]
    for (k,s),o in zip(S,O):
      m=o['marks']; g=sum(b[1]-a[1] for a,b in zip(m,m[1:]) if a[0]==14); fixed.append(dict(m)[98]-g); cost.append((g/2,W(s[-31:-23])[0]+1))
    c=sum(a for a,b in cost)/sum(b for a,b in cost); t=4096*(256/243)**(15*z); f=sum(fixed)/N; o=O[0]
    os.environ['WS']='1'; ws=em.run(e,req(z,*X[0]))['waits']; del os.environ['WS']
    print(('4-ary','ternary')[z],('assembly','plain C')[plain],'| equal to the Rust signer',sum(o['out'][:len(s)]==s and o['cnt']==[0,len(s)] for (k,s),o in zip(S,O)),'of',N,'| bytes',len(S[0][1]),'| RAM',o['ram'],'+ stack',o['stack'],'flash',o['flash'],'| words left by the wipes',left(e,req(z,*X[0])))
    print('   M cycles: without the search for n3 %.1f, a try %d cycles, mean tries %d in each of two passes: mean %.1f, 99th percentile %.1f; slow flash x%.2f x%.2f'%(f/1e6,c,t,(f+2*t*c)/1e6,(f+2*t*c*math.log(100))/1e6,*ws))
    if not z+plain: m=o['marks']; p=dict(m); print('   phases 1 to 5 of the first run',[round((p[i+1]-p[i])/1e6,2) for i in range(1,6)],'| functions',o['top'][:6]); flash=o['flash']
  e=image(); k=em.run(e,req(0,*X[0],mode=0)); t=em.run(e,req(0,*X[0],mode=2)); print('key %.2f M cycles, equal %s | known-answer test passes %s'%(k['marks'][-1][1]/1e6,W(k['out'][:32])==chain(0,0,0,gid(0),W(sign(0,X[:1])[0][0])),t['cnt'][0]==0))
  hsh=em.build('build/hash.elf',['image_hash.c',KIT+'/blake3.s'],'-I'+KIT); print('hash of the firmware, M cycles:',[(n,round(em.run(hsh,struct.pack('<I',n))['marks'][-1][1]/1e6,2)) for n in(flash,1<<20)])
  # traces up to the first search for n3 (phases 1 and 2, and phase 3 up to pre), over keys found at the first try and messages with n2 = 0
  X=[tuple(R.randbytes(32) for _ in range(3)) for _ in range(1500)]; X=[x for x in X if all(map(all,states(*(lambda o:(o[:16],o[16:]))(B(h(0,6,15,0,0,W(x[0])+gid(0)))))[0]))]
  X=[x for x,(k,s) in zip(X,sign(0,X)) if W(s[-39:-31])==[0]][:8]; print('distinct address and branch traces over',len(X),'keys:',len(set(P.map(traced,[(e,req(0,*x)) for x in X]))))
