# Skips one instruction of the shell at a time, at its first and at its last execution in a phase, and sorts the outcomes. The board is hardware and takes no fault; the hash, KEM and signer routines and the memory helpers (OUT) are left out.
import collections; from shell import *; from cases import *; from faults import *
os.chdir(HERE); PROCS=int(os.environ.get('PROCS',4)); m=Maker(7); seed=m.me.seed; me=m.me; a=me.single(0); F='-mllvm -ifcvt-limit=0'
OUT=('board_','port_','wire_','b3_','kfo','il','ul','is','sha256_','sp_','kem_','ntt','intt','mac','uniform','noise','sha3','pack','unpack','signer_','lane_key','lane_sign','kmac','cshake','shake','string','fill','ram_bad')
def scan(elf,q,presses=3,only=None):
  t=Target(elf,image(q,seed,presses),procs=PROCS); t.limit=12000000; J=[]
  for p,pc,k in t.sites:
    f=t.fn(pc)
    if p and not f.startswith(OUT) and (not only or f in only): J+=[(pc,f,job(skip(p,pc,i))) for i in {1,k}]
  r=t.run([j for _,_,j in J]); cut=[i for i,x in enumerate(r) if x['status'] and x['out']]; hw=t.sym['hw']-0x20000000
  for i,x in zip(cut,t.run([dict(J[i][2],dump=True) for i in cut]) if cut else []):   # a run that traps or hangs is judged by what the board had shown and sent
    state,n=struct.unpack_from('<II',x['ram'],hw); r[i]['cnt']=[255,state>2,n,(state>3)*max(0,len(x['out'])-(n+3&~3))]
  t.close(); assert all(x['status']<9 for x in r)
  return len({pc for pc,_,_ in J}),[(pc,f)+(split(x['cnt'],x['out']) if len(x['cnt'])>3 else (255,None,b''))+(x['out'],) for (pc,f,_),x in zip(J,r)]
pages=lambda s:[(chr(p[0]),p[1:]) for p in s.split(b'\f')[:-1] if p]
def passes(s,p,pay,cap):
  """The user's test for a plain payment from account a: the payments meant, no O page, the fee cap, no public value, a deadline."""
  try:
    g=pages(s); num=lambda b,i:int.from_bytes(bytes.fromhex(b[64+34*i+2:64+34*i+34].decode()),'little'); one=lambda c:[b for t,b in g if t==c]; (f,),(v,),(d,),(i,),(l,),(b,)=map(one,'FVDILB')
    trips=[(x[1],y[1]) for x,y in zip(g,g[1:]) if x[0]+y[0]=='AT']
    return ''.join(t for t,_ in g[:8])=='NNNNNNMB' and b[:64]==a.avk.hex().encode() and not one('O') and len(one('A'))==len(pay) and sorted(trips)==sorted(((y.a.fp+n(y.v,8)).hex().encode(),y.text.rstrip(b'\0')) for y in pay) \
      and num(f,2)-num(f,0)+num(f,1)<=cap and num(v,1)==0==num(v,2) and 0<num(d,0)<=p.till and num(i,2)==0==num(i,5) and num(i,4)<=2 and len(l)==64 and set(t for t,_ in g)<=set('NMBATKFVDIL')
  except Exception: return False
def plan(f=None,g=None,thief=0):
  R=random.Random(1); y=Payee(m.others[0],70000,b'invoice 17',m.w()); ys=[y]+[Payee(m.others[1],30000,b'',m.w())]*thief
  p=Plan(a,R,[coin(a,R,110000)],ys,39000-30000*thief,1000,1000,till=1056); f and f(p); p.close(); g and g(p); return p,y
act=lambda p,f:next(x for g in p.groups for _,x,_ in g.acts if f(x)); S=setattr; flip=lambda b:bytes([b[0]^1])+b[1:]
THEFTS=[('change to another key [89]',lambda p:S(act(p,lambda x:x.pk==a.pk(p.j)),'pk',m.w()),None),
  ('a void with a key and value [101, 102]',lambda p:(S(act(p,lambda x:x.pk==Z),'v',9000),S(act(p,lambda x:x.pk==Z and x.v),'pk',m.w()),S(act(p,lambda x:x.v==110000),'v',119000)),None),
  ('the payee\'s note to another key [89]',lambda p:S(act(p,lambda x:id(x) in p.paid),'pk',m.w()),None),('a garbled entry [90]',None,lambda p:p.memo.__setitem__(4,flip(p.memo[4]))),
  ('the fee note to another key [92]',lambda p:p.groups[0].fee.__setitem__(0,m.w()),None),('another descriptor [dCell]',None,lambda p:S(p.groups[0],'rho',m.w())),
  ('value left over [dNet]',lambda p:S(act(p,lambda x:x.v==110000),'v',120000),None),('an action not shown [75]',lambda p:p.groups[0].acts.remove(next(x for x in p.groups[0].acts if x[1].pk==Z)),None),
  ('a section not shown [73]',lambda p:S(p,'id',m.w()),None),('a false tag [69]',None,lambda p:S(p,'acct',Account(a.card[:-32]+m.w(),a.avk,a.vr)))]
r=m.roster(3,2,None); i=r.seeds.index(me); j,k=[x for x in range(3) if x!=i]; lo=Z if i else b'\xff'*32
if i==1: r.seeds[:2]=r.seeds[1::-1]; r.pairs[:2]=r.pairs[1::-1]; j,k,lo=1,2,b'\xff'*32
r.pairs[j],r.pairs[k]=(lo,m.w()),(lo,m.w()); twice=ask(9,r.seal().wire(),b'\0')
for name,flags in(('checks once',''),('checks twice','-DTWICE')):
  e=build('build/s.elf',flags=flags,shell=F); p,y=plan(); r=run(e,p.request(),seed); print(name,'(an honest payment is signed and passes the test: %s)'%(r['reply'][32:]==p.msg() and passes(r['screen'],p,[y],1000)),flush=True)
  for what,f,g in THEFTS:
    p,y=plan(f,g); k,r=scan(e,p.request()); drawn=[x for x in r if x[3]]; bad=[x for x in drawn if x[4][32:]==p.msg() and passes(x[3],p,[y],1000)]
    print('  refused payment, %s: %d sites, %d runs; whole screen %d; screen passes the user\'s test and the request is signed %d %s'%(what,k,len(r),len(drawn),len(bad),sorted({x[1] for x in bad})),flush=True)
  k,r=scan(e,twice); ok=[x for x in r if x[3] and len(x[4])==205]; ok=[x for x,v in zip(ok,batch(e,[(ask(5,x[4]),seed) for x in ok])) if v[0]==0 and v[2][:32].hex().encode() in x[3]] if ok else []
  print('  refused enrollment, one key at two seats of 2 of 3 [66]: %d sites, %d runs; drawn and a valid card sent %d %s'%(k,len(r),len(ok),sorted({x[1] for x in ok})),flush=True)
  p,y=plan(thief=1); k,r=scan(e,p.request()); bad=[x for x in r if x[3] and x[4][32:]==p.msg() and passes(x[3],p,[y],1000)]
  print('  valid payment with a second payee: %d sites, %d runs; screen hides that payee and the request is signed %d %s'%(k,len(r),len(bad),sorted({x[1] for x in bad})),flush=True)
  p,y=plan(); k,r=scan(e,p.request(),presses=1); print('  declined payment: %d sites, %d runs; bytes sent in %d'%(k,len(r),sum(bool(x[4]) for x in r)),flush=True)
  k,r=scan(e,p.request()); c=collections.Counter('nothing sent' if not x[4] else 'same' if x[4][32:]==p.msg() and passes(x[3],p,[y],1000) else 'other screen' if x[4][32:]==p.msg() else 'other reply' for x in r)
  sec=[seed,me.core,H(208,me.core,0,0),H(31,H(208,me.core,0,0),5,1)]; has=lambda b:any(s[i:i+8] in b or s[i:i+8].hex().encode() in b for s in sec for i in range(0,32,8)); leak=[x for x in r if has(x[5])]
  print('  honest payment: %d sites, %d runs; %s; part of a spending secret drawn or sent %d %s, of these sent %d'%(k,len(r),', '.join('%s %d'%x for x in sorted(c.items())),len(leak),sorted({x[1] for x in leak}),sum(has(x[4]) for x in leak)),flush=True)
