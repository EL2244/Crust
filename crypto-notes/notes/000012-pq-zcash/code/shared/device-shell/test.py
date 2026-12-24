# Tests of the shell around the toy signers: refusals, the KEM, presses, rereading, self-tests, wiping, caps, and the removal of each check.
import re; from shell import *; from cases import *; from faults import *
from cryptography.hazmat.primitives.asymmetric import mlkem
os.chdir(HERE); e=build('build/toy.elf',shell='-mllvm -ifcvt-limit=0'); m=Maker(1); seed=m.me.seed; B=m.bad(); a=m.me.single(0)
wrong=lambda e:[x for (x,c,q),(k,s,y) in zip(B,batch(e,[(q,seed) for _,_,q in B])) if k!=c or (c and (s or y))]
print('requests that break one check: %d, with %d refusal codes; odd requests that pass: %d; wrong answers: %s'%(sum(c>0 for _,c,_ in B),len({c for _,c,_ in B if c}),sum(c==0 for _,c,_ in B),wrong(e)))
J=[idx(m.w()) for _ in range(64)]; ok=0
for j,(c,s,y) in zip(J,batch(e,[(ask(2,a.card,n(j,16)),seed) for j in J])):
  i=I(mkey(a.ik,5,j))%G; k=mlkem.MLKEM1024PrivateKey.from_seed_bytes(mkey(a.ik,3,i)+mkey(a.ik,4,i)); ct,K=encaps(y[96:],m.w()); ok+=y==a.address(j).string() and y[96:]==k.public_key().public_bytes_raw() and k.decapsulate(ct)==K
print('addresses equal to the host\'s, with the KEM key of the package cryptography: %d of %d'%(ok,len(J)))
print('cycles to show an address, over 16 keys: %d values'%len({run(e,ask(2,me.card,n(J[0],16)),s.seed)['at'][99] for s in m.seeds[:16] for me in[s.single(0)]}))
p=default_payment(a); q=p.request(); r=run(e,q,seed); print('default payment: %d bytes, message equal %s, pages %s'%(len(q),r['reply'][32:]==p.msg(),''.join(chr(x[0]) for x in r['screen'].split(b'\f')[:-1])))
for name,k in(('no press',0),('first press only',1),('second press only',2)): r=run(e,q,seed,k); print('%s: code %d, screen %d bytes, reply %d bytes'%(name,r['code'],len(r['screen'] or b''),len(r['reply'])))
# The host pays its own key under the payee's index and KEM key, and sends the payee's address when the device reads the page again to draw it.
y=p.payees[0]; good=y.a; y.a=Address(good.j,m.w(),m.w(),good.ek); x=next(x for _,x,_ in p.groups[0].acts if id(x) in p.paid); z=y.note(x.psi); x.pk,x.rcm=z.pk,z.rcm; lie=p.close().request()
for name,f in(('pages checked',''),('pages trusted','-DTRUST_REREAD')):
  t=Target(build('build/r.elf',flags=f),image(lie,seed),procs=1); r=t.run([job(patch=(lie.find(y.a.string()),good.string()[:96]),phase=4)])[0]; c,s,o=split(r['cnt'],r['out']); t.close()
  print('second reading altered, %s: code %d, shows the payee meant %s, signs the theft %s'%(name,c,good.fp.hex().encode() in(s or b''),o[32:]==p.msg()))
t=Target(e,image(q,seed),procs=4); sy=symbols(e); top=0x20040000; R=random.Random(0)
r=t.run([job(code(0,R.randrange(sy['sign_bundle'],sy['etx']),1<<R.randrange(8))) for _ in range(200)]); print('one bit of flash flipped: draws or sends in %d of 200 runs'%sum(bool(x['out']) for x in r))
cells=[R.randrange(sy['_ram'],sy['_bss_end']) for _ in range(50)]+[R.randrange(sy['_slo'],top-256) for _ in range(150)]
r=t.run([job(stuck(1,c,1<<R.randrange(8),R.choice([CLEAR,SET]))) for c in cells]); print('one bit of RAM stuck: refused by the test in %d of 200 runs'%sum(x['cnt'][:1]==[124] for x in r))
t.close()
print('a wrong known answer: code %d in the shell, %d in the signer'%(run(build('build/k.elf',shell='-UKAT_WORDS -DKAT_WORDS=1'),q,seed)['code'],run(build('build/k.elf',flags='-DKAT_RESULT=1'),q,seed)['code']))
def left(q):
  t=Target(e,image(q,seed),procs=1); d=t.clean['ram']; t.close(); k=[seed,m.me.core,T(307,seed),H(208,m.me.core,0,0),H(31,H(208,m.me.core,0,0),5,1),a.vr]
  return sum(map(bool,d[:sy['_bss_end']-sy['_ram']]+d[sy['_slo']-sy['_ram']:-64])),sum(s[i:i+4] in d for s in k for i in range(0,32,4))
print('bytes not zero, and words of secrets, in RAM at the end: after a payment %s, after a refusal %s'%(left(q),left(lie[:-1])))
# Every register but r0 (the code) and sp is painted where the wipe begins. The flags Q and GE and the FPSCR count as one register each; the code after the wipe overwrites r1-r3, r12, lr and N, Z, C, V.
def painted(q):
  t=Target(e,image(q,seed),procs=4); at=t.sym['refuse']; S=[(ph,pc) for ph,pc,_ in t.sites if t.fn(pc)=='refuse']; ph=S[0][0]; p=paint(ph,at,1,0x5ec2e7a5)
  kept=lambda r:sum(x==0x5ec2e7a5 for x in r['regs'])+bool(r['regs'][15]&0x080f0000)+bool(r['regs'][48])
  r=t.run([job(p,dump=True)]+[job(p,skip(ph,pc),dump=True) for _,pc in S[3:-1]]); t.close(); assert all(x['status']==0 and x['hits'] for x in r); return kept(r[0]),[kept(x) for x in r[1:]]
print('registers that keep a value written before the wipe: after a payment %d, after a refusal %d; with one wiping instruction skipped %s'%(painted(q)[0],*painted(lie[:-1])))
big=lambda f:max(k for k in range(1,130) if len(f(k))<0xff00); one=lambda k:m.plan(a,ins=k,pay=1,own=0,lane=False,groups=0).close().request(); two=lambda k:m.plan(a,ins=1,pay=k,own=0,lane=False,groups=0).close().request()
i,k=big(one),max(k for k in range(1,17) if len(two(k))<0xff00); print('largest requests: %d inputs (code %d), %d payees (code %d)'%(i,run(e,one(i),seed)['code'],k,run(e,two(k),seed)['code']))
# Each check is removed in turn. A check that no request of the list reaches is implied by another, or is tested above.
if sys.argv[1:]: sys.exit()
S=[(f,k) for f in SHELL if f.endswith('.c') and '/device-kit/' not in f for k in re.finditer(r'\bneed\(',open(f).read())]; missed=[]; os.makedirs('build/m',exist_ok=True); more=[(m.damaged(m.honest(k%10)),seed) for k in range(1500)]; base=batch(e,more)
for f,k in S:
  s=open(f).read(); g=HERE+'/build/m/'+os.path.basename(f); open(g,'w').write(s[:k.start()]+'need(1 || '+s[k.end():]); i=SHELL.index(f); SHELL[i]=g; u=build('build/m/m.elf'); SHELL[i]=f
  if not wrong(u) and batch(u,more)==base: missed.append('%s:%d'%(os.path.basename(f),s[:k.start()].count('\n')+1)+s[k.end():][:24].split(',')[0].join(' ('))
print('checks removed one at a time: %d, noticed %d; not noticed: %s'%(len(S),len(S)-len(missed),', '.join(missed)))
