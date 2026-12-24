# signer_run.py [SET..] : emulated image against signer.py; million cycles of the model (mode 0 key, 1 two passes), flash, RAM, bit flips, false root
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); os.chdir(D); E='../../../shared/cortex-emulator'; sys.path[:0]=[E,'..','../counts']
import struct,hashlib,random; from emulator import run,build; from signer import *
for nm in sys.argv[1:] or SETS:
  s=S(nm); e=build('build/%s.elf'%nm,['signer.c'],'-O2 -fno-function-sections -I%s %s -DMAXB=%d'%(E,' '.join('-D%s=%d'%p for p in zip('NP NS LEN KK AA HH NL FORM LS B1 B4'.split(),SETS[nm])),s.size)); cy=[];tr=[]
  for i in range(2):
    r=hashlib.shake_128(b'signer test %d'%i).digest(128); K,m=r[:96],r[96:]; vk=s.pub(K); g,q,t=s.sign(K,vk,m); s.c=0; ok=s.verify(vk,m,g); vc=s.c; rq=lambda md,rt:struct.pack('<II',md,0)+K+z(rt,32)+m
    for md in((0,1),(1,)*s.q)[i]:
      u=run(e,rq(md,vk[32:])); w=q if md else vk[32:]; c=u['marks'][-1][1]; print(nm,i,md,'verify',ok,'calls',vc,'equal',u['out'][:len(w)]==w,u['cnt'],len(g),'M %.1f'%(c/1e6),'tries',t,'flash',u['flash'],'RAM',u['ram']+u['stack'],flush=True)
      if md: cy.append(c);tr.append(t)
  if s.q: mean=13*(1067,376.1)[s.f-1]; t=(cy[1]-cy[0])/(tr[1]-tr[0]); print(nm,'MEAN two passes %.0f, a try %.0f'%((cy[0]+t*(mean-tr[0]))/1e6,t/2),flush=True)
  rg=random.Random(7); b=bytearray(g); acc=0
  for _ in range(200): j=rg.randrange(8*len(g)); b[j//8]^=1<<j%8; acc+=s.verify(vk,m,bytes(b)); b[j//8]^=1<<j%8
  print(nm,'flips taken',acc,'of 200',flush=True)
  u=run(e,rq(1,bytes([vk[32]^1])+vk[33:])); print(nm,'false root: bad',u['cnt'][0]!=0,'bytes',len(u['out'].rstrip(b'\0')),flush=True)
