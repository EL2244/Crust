# Compares the firmware with the compiled Lean device (build/agree, from lean/build.py): the same refusals, screens and replies.
import collections; from shell import *; from cases import *
os.chdir(HERE); N=int(sys.argv[1]) if sys.argv[1:] else 1
def lean(jobs,*opt,procs=4):
  for i in range(procs): open('build/l%d.in'%i,'wb').write(b''.join(n(len(q),4)+q+s for q,s in jobs[i::procs]))
  res=[None]*len(jobs)
  for i,p in enumerate([sp.Popen('ulimit -s 1000000; build/agree build/l%d.in build/l%d.out %s'%(i,i,' '.join(opt)),shell=True,executable='/bin/bash') for i in range(procs)]):
    assert p.wait()==0,'build/agree failed'; d=open('build/l%d.out'%i,'rb').read(); os.remove('build/l%d.out'%i); a=0
    for k in range(i,len(jobs),procs): x=I(d[a+1:a+5]); y=I(d[a+5+x:a+9+x]); res[k]=(d[a+5:a+5+x],d[a+9+x:a+9+x+y]) if d[a] else None; a+=9+x+y
  return res
def compare(title,elf,jobs,*opt):
  f,l=batch(elf,jobs),lean(jobs,*opt); C=collections.Counter(); codes=set()
  for (q,_),(c,scr,rep),y in zip(jobs,f,l):
    if y and c==0 and y==(scr,rep): C['answered alike',q[0]]+=1
    elif not y and c and scr is None and not rep: C['refused by both',0]+=1; codes.add(c)
    elif y and (c==122 or len(q)>=0xff00): C['over a cap of the firmware',0]+=1
    else: C['different',0]+=1; open('build/different.%d'%C['different',0],'wb').write(q+_); print('  different: kind',q[0],'code',c,'Lean answers' if y else 'Lean refuses')
  t=lambda k:sum(v for (a,_),v in C.items() if a==k)
  print('%s: %d requests; answered alike %d (by kind %s), refused by both %d (%d codes), over a cap of the firmware %d, different %d'%(title,len(jobs),t('answered alike'),' '.join(str(C['answered alike',k]) for k in range(10)),t('refused by both'),len(codes),t('over a cap of the firmware'),t('different')),flush=True)
def make(seeds,count,proof=False):
  J=[]
  for k in seeds:
    m=Maker(k,proof=proof); J+=[(q,m.me.seed) for _,_,q in m.bad()]
    for i in range(count): q=m.honest([0,0,0,0,0,1,1,2,3,4,5,6,7,8,9,9][i%16]); J+=[(q,m.me.seed)]+[(m.damaged(q),m.me.seed) for _ in range(3)]
  return J
compare('16 checks a group',build('build/toy.elf'),make(range(10*N),224))
compare('2 checks a group',build('build/toy2.elf',flags='-DROWS=2'),make(range(1000,1000+5*N),224),'2')
compare('proving device',build('build/kp.elf',flags='-DKEY_PROOF=7'),make(range(3000,3000+10*N),224,True),'proof')
def slh_key(sk,ps):   # FIPS 205 key generation, SHA2-128f
  th=lambda ty,x,y,z,d:hashlib.sha256(ps+bytes(48)+bytes([21])+bytes(8)+bytes([ty])+struct.pack('>3I',x,y,z)+d).digest()[:16]
  def end(k,i):
    x=th(5,k,i,0,sk)
    for j in range(15): x=th(0,k,i,j,x)
    return x
  l=[th(1,k,0,0,b''.join(end(k,i) for i in range(35))) for k in range(8)]
  for h in(1,2,3): l=[th(2,0,h,i,l[2*i]+l[2*i+1]) for i in range(len(l)//2)]
  return ps+l[0]
m=Maker(2000,slh_key); compare('with SLH-DSA-SHA2-128f',build('build/slh.elf',lane=LANE_SLH),[(m.honest(k),m.me.seed) for k in [0,0,1,1,4,5,6,9]*8*N],'slh')
