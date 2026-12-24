# campaign modes, run inside campaign.py
S=sites(I0);occ=lambda k:{1,k,(k+1)//2}
fe=lambda p,a,c=1,**k:[dict(ph=p,pc=a,occ=c,k=14,a=0,b=1<<b,**k) for b in range(8*G.ilen(a))]
if md=='supfetch':two([[f] for p,a,k in S if sup(a) for c in{1,k} for f in fe(p,a,c)],lambda x:(cn(x[1][0]['ph']),hex(x[1][0]['pc']-FL),x[1][0]['b']))
if md=='fetch':P=[s for s in S if not sup(s[1]) and sec(s[0])==bool(E('SEC'))];two([[g.choice(fe(p,a,g.choice([*occ(k)])))] for p,a,k in g.choices(P,k=n)],kf)
if md=='supskip':two([[dict(ph=p,pc=a,occ=1,k=1)] for p,a,k in S if sup(a)],lambda x:(cn(x[1][0]['ph']),hex(x[1][0]['pc']-FL)))
if md=='supreg':F=[[dict(ph=p,pc=a,occ=1,k=2,a=r,b=b)] for p,a,k in S if sup(a) for r,b in BITS];F=g.sample(F,n) if n else F[int(E('PA',0))::int(E('PN',1))];two(F,lambda x:(cn(x[1][0]['ph']),hex(x[1][0]['pc']-FL),x[1][0]['a']))
if md=='mpu':two([[dict(ph=p,k=8,a=a,b=1<<b)] for p in range(1,len(I0.cells)) for a in range(18) for b in range(32)],lambda x:(cn(x[1][0]['ph']),x[1][0]['a']))
if md=='pubskip':two([[dict(ph=p,pc=a,occ=c,k=1)] for p,a,k in S if not sup(a) and not sec(p) and(fn(a)[-3:]!='cmp' or g.random()<.05) for c in occ(k)],kf)
if md=='pubreg':P=[s for s in S if not sup(s[1]) and not sec(s[0]) and fn(s[1])[-3:]!='cmp'];two([[rf(p,a,g.choice([*occ(k)]),2)] for p,a,k in g.choices(P,k=n)],kf)
if md=='word':A=[a for a in range(0,K['BM'],4)]+[g.randrange(K['BM'],RS)&-4 for _ in range(300)];two([[dict(ph=p,k=3,a=RB+a,b=1<<b)] for p in range(1,len(I0.cells)) for a in A for b in g.sample(range(32),n)]+[[dict(ph=p,k=9,a=RB+a,b=0)] for p in range(1,len(I0.cells)) for a in A],lambda x:(cn(x[1][0]['ph']),max((v,k) for k,v in K.items() if v<=x[1][0]['a']-RB)[1]))
if md in('rand','aim'):P=[s for s in S if sec(s[0]) and not sup(s[1])];L=[(0,[rf(p,a,g.randrange(k)+1,g.randrange(1,3))]) for p,a,k in g.choices(P,md=='rand' and[s[2] for s in P] or None,k=n)];L+=[(0,[dict(rf(p,a,g.randrange(k)+1,3),a=RB+g.randrange(K['BO'],K['PS']))]) for p,a,k in g.choices(P,[s[2] for s in P],k=n//3)];rep(L,jobs(L),kf)
if md=='secskip':L=[(0,[dict(ph=p,pc=a,occ=c,k=1)]) for p,a,k in S if sec(p) and not sup(a) and re.fullmatch(E('FN','.*'),fn(a)) and k<=int(E('MAXK',1<<30)) for c in occ(k)];rep(L,jobs(L),kf)
tno=lambda a:'sup' if sup(a) else next((i for i,(l,h) in enumerate(JS['texts']) if l<=a<h),'tab');kl=lambda x:(tno(x[1][0]['a']),fn(x[1][0]['a']),x[1][0]['ph'])
if md=='ever': # every site, from boot on (PH: from a later cell); sites of lazy lanes included
  A={s[1] for s in S}|{s[1] for s in sites(I0,[dict(k=3,ph=I0.ph['KT'],a=RB+K['T'],b=1)])}|{s[1] for s in sites(IN[1])};A=sorted(a for a in A if str(tno(a)) in E('TX','sup,0,1,2,3,4'));A=g.sample(A,n) if n else A[int(E('PA',0))::int(E('PN',1))]
  if E('MSG'):IN[1]=In(rb(32),rb(32),rb(32))
  two([[dict(k=6,ph=int(E('PH',0)),a=a)] for a in A],kl)
if md=='flash':Rg=JS['hash'];two([[dict(k=4,ph=g.randrange(I0.ph['F0'] if not E('EARLY') else 0,len(I0.cells)),a=g.randrange(*r),b=1<<g.randrange(8))] for r in g.choices(Rg,[h-l for l,h in Rg],k=n)],kl)
if md=='flsup':two([[dict(k=4,ph=p,a=a,b=1<<b)] for a in [*range(FL,JS['tab'][1]),*range(FL+0x3ffc0,FL+0x3fff8)] for b in range(8) for p in[I0.ph[E('AT','F0')]]],lambda x:(tno(x[1][0]['a']),hex(x[1][0]['a']-FL) if sup(x[1][0]['a']) else divmod(x[1][0]['a']-JS['tab'][0],92)))
if md=='stuck':lo,hi=eval(E('RG','0,RS'));two([[dict(k=5,ph=p,occ=g.randrange(I0.cells[p][2]-I0.cells[p][1]+1)*g.randrange(2)%9000000,a=RB+g.randrange(lo,hi),b=1<<g.randrange(8),c=g.randrange(2))] for p in g.choices(range(len(I0.cells)),k=n)],lambda x:(cn(x[1][0]['ph']),max((v,k) for k,v in K.items() if v<=x[1][0]['a']-RB)[1]))
if md=='stat':
  def st(i):g.seed(i);I=In(rb(32),rb(32),rb(32),warm=0);return I.ok,I.late,I.v,I.cells
  R=mp.Pool(NP).map(st,range(n));D=collections.defaultdict(list);[D[c[0]].append(c[2]-c[1]) for r in R for c in r[3]];print(MD,'ok',sum(r[0] for r in R),'late',sum(r[1] for r in R),n,{k:(min(v),sum(v)//len(v),max(v),len(v)) for k,v in D.items()},'send',sorted(r[2][0] for r in R)[::max(1,n//8)])
if md=='trace':
  D=collections.defaultdict(set)
  for i in range(n):r=go(job(rb(32),[I0.run],memo=0,trace=1)).r[0];[D[nm(c)].add((c.h0,c.h1)) for c in r.c[1:r.nc]]
  print(MD,'distinct traces of each cell over',n,'keys',{k:len(v) for k,v in D.items()})
if md=='nopress': # no press: every site reached, skips and register bits; nothing may differ between seeds
  IN[:]=[In(I.seed,M0,N0,0) for I in IN];I0=IN[0];S=sites(I0);two([[dict(ph=p,pc=a,occ=c,k=1)] for p,a,k in S if fn(a)[-3:]!='cmp' or g.random()<.05 for c in occ(k)]+[[rf(p,a,1,2)] for p,a,k in g.choices([s for s in S if fn(s[1])[-3:]!='cmp'],k=n)],kf)
if md=='tworun': # run 1: a flipped bit in a lane's output or none, reset at each cell edge or inside; run 2: other request, press or not, faults in the first cells
  M1=rb(32);IN+=[In(I.seed,M1,N0,p) for p in(0,PRESS) for I in IN[:2]];S2=[s for s in sites(IN[2]) if s[0]<=int(E('UP',3))];F2=[dict(run=1,ph=p,pc=a,occ=c,k=1) for p,a,k in S2 for c in occ(k)];F3=[f for p,a,k in S2 for f in fe(p,a,run=1)]*8+[dict(run=1,ph=p,pc=a,occ=1,k=2,a=r,b=b) for p,a,k in S2 for r,b in BITS];print(len(F2),len(F3))
  RS_=[dict(k=7,ph=p,occ=o) for p in range(I0.ph['F0'],len(I0.cells)) for o in(0,3000)];F=[([r,f],q) for r in RS_ for f in F2 for q in(2,4)]+[([g.choice(RS_),g.choice(F3)],g.choice((2,4))) for _ in range(n)]+[([dict(k=3,ph=I0.ph['KT'],a=RB+K['T'],b=1),g.choice(RS_),g.choice(F2)],g.choice((2,4))) for _ in range(n//4)]
  L=[(i,f,q+i) for f,q in F for i in(0,1)];R=jobs(L,one);R=[(r[0][1:],r[1][len(x[1])-1:],*r[2:]) for x,r in zip(L,R)];ky=lambda x:(x[2],x[1][-1]['ph'],fn(x[1][-1]['pc']),x[1][-1]['k']);rep(L,R,ky);D=collections.Counter((ky(x),str(a[0]),str(b[0])) for x,a,b in zip(L[::2],R[::2],R[1::2]) if a[0]!=b[0]);print('views differ',sum(D.values()));[print('  ',k,v) for k,v in D.most_common(8)]
  V=collections.defaultdict(set);[V[str(x[1][-1]),x[2]].add(str(r[0])) for x,r in zip(L,R)];B=[(k,v) for k,v in V.items() if len(v)>1];print('second-run faults whose view depends on where run 1 was cut',len(B),B[:6])
y={b:a for a,b in SY}
if md in('both','bothever'): # OUTSIDE the model: the same kernel site hit in lanes A and B (same offset, same occurrence); bothever: lasting in texts 1 and 2
  d={(p,a):k for p,a,k in S};P=[(p,a,a-y[fn(a)]+y['t2'+fn(a)[2:]],k) for p,a,k in S if cn(p) in('TA','MA') and re.fullmatch(E('FN','t1_(cmp|bf1|gath|macc|cpy|mul|muk|x16|kx|fft.?|k[0-9]+)'),fn(a))];L=[]
  for p,a,b,k in g.choices(P,k=n):f=rf(p,a,g.choice([1,k,g.randrange(k)+1]),g.randrange(1,3));L.append((0,[f,dict(f,ph=p+1,pc=b)] if md=='both' else[dict(k=6,ph=0,a=a),dict(k=6,ph=0,a=b)]))
  rep(L,jobs(L),kf if md=='both' else kl)
if md=='dump': # what a public cell finds outside the kept words, after honest lanes
  pub=[r['name'] for r in JS['rows'] if not r['secret']]
  for p,c in enumerate(I0.cells):
    if c[0] in pub:a,b=[bytes(go(job(I.seed,[I.run],[dict(k=7,ph=p)],memo=1)).ram)[:RS] for I in IN];A=[i for i in range(K['BO'],RS,4) if a[i:i+4]!=b[i:i+4]];print(c[0],'words that differ between seeds: BO',sum(i<K['BOE'] for i in A),'scratch',sum(K['BOE']<=i<K['PS'] for i in A),[hex(i) for i in A if K['BOE']<=i<K['PS']][:3],'pub stack',sum(i>=K['PS'] for i in A),'secret windows at',[hex(a.find(s)) for s in I0.sec if s in a][:4])
if md=='core':
  Wd=[(a,b) for a in[*range(19),20,22,0x14,0xd04,0xd08,0xd24] for b in range(32)]+[(19,0),(21,0),(21,1),(23,0)]+[(a,b) for a in(0x10,0xd94) for b in range(3)]+[(0xd14,b) for b in(0,1,3,4,8,9)];Wd=[(0x1000+a if a in(0x10,0x14) and i>21*32-1 else a,b) for i,(a,b) in enumerate(Wd)]
  two([[dict(ph=p,occ=o,k=8,a=a,b=1<<b)] for p,c in enumerate(I0.cells) if p for o in({0,(c[2]-c[1])//2} if c[0] not in('Ja','Jb','O','KO','Out') else{0,60000}) for a,b in Wd],lambda x:(cn(x[1][0]['ph']),hex(x[1][0]['a'])))
if md=='regstuck':L=[(0,[dict(k=10,ph=p,a=a,b=1<<b,c=c)]) for p in(I0.ph['F0'],I0.ph['MA'],I0.ph['Ja']) for a in(*range(13),14) for b in range(32) for c in(0,1)];L=g.sample(L,n) if n else L;rep(L,jobs(L),lambda x:(cn(x[1][0]['ph']),x[1][0]['a']))
if md=='early':P=g.sample(S,len(S)//int(E('DIV',1)));P=[s for s in P if sec(s[0]) and not sup(s[1]) and s[0]<I0.ph['TA']];L=[(0,[dict(ph=p,pc=a,occ=c,k=1)]) for p,a,k in P for c in occ(k)]+[(0,[rf(p,a,g.randrange(k)+1,2)]) for p,a,k in g.choices(P,k=n)];rep(L,jobs(L),kf)
if md=='collude':
  [G.secr(r['msp']) for r in JS['rows'] if r['secret']]
  def co(x):
    t,p,u=x;g.seed(str(x));o=set()
    for _ in range(6):a=one((0,[dict(k=11,ph=p,a=JS['texts'][t][0],b=JS['texts'][t][1],c=u<<24|g.getrandbits(24))]));r=R_.r[0];o.add((a[0][0][0],r.ttx,r.tref,r.nref,hash(vw(r)),hash(tx(r))))
    return o
  L=[(t,g.choice([1,g.randrange(1,len(I0.cells))]),g.randrange(256)) for t in range(len(JS['texts'])) for _ in range(n)];R=mp.Pool(NP).map(co,L,4);print(MD,md,len(L)*6,sorted(collections.Counter((x[0],'MOVES' if len(o)>1 else[*o][0][0]) for x,o in zip(L,R)).items()));[print(x,cn(x[1]),o) for x,o in[*((x,o) for x,o in zip(L,R) if len(o)>1)][:2]]
if md=='stuckall': # every kept and stack word, a sample of B_O and of the other scratch; from four starts; two keys; classes only
  A=[a for a in range(0,RS,4) if a<K['BO'] or a>=RS-0xa00 or g.random()<(.25 if a<K['BOE'] else .08)];F=[[dict(k=5,ph=I0.ph[c],a=RB+a+g.randrange(4),b=1<<g.randrange(8),c=g.randrange(2))] for c in('Ia','TA','Ja','O') for a in(A if c!='Ja' else range(0,RS,4))];L=[(i,f) for f in F for i in(0,1)];R=jobs(L);rg=lambda x:(cn(x[1][0]['ph']),max((v,k) for k,v in K.items() if v<=x[1][0]['a']-RB)[1]);rep(L,R,rg)
  print(sorted(collections.Counter((*rg(x),r[0][0][0]) for x,r in zip(L,R) if rg(x)[1] in('S','BO','BOE')).items()));print('class differs between keys',sorted(collections.Counter(rg(x) for x,a,b in zip(L[::2],R[::2],R[1::2]) if a[0][0][0]!=b[0][0][0]).items()));print('scratch same',[(cn(x[1][0]['ph']),hex(x[1][0]['a'])) for x,r in zip(L,R) if rg(x)[1]=='BOE' and r[0][0][0]=='same'][::9][:14])
if md=='pcall': # every flipped program-counter bit in the supervisor; those that read seed words are rerun under eight other master seeds, up to the halt
  L=[(0,[dict(ph=p,pc=a,occ=1,k=2,a=15,b=1<<b)]) for p,a,k in S if sup(a) for b in range(1,32)];R=jobs(L,pz);rep(L,R,kf)
  for x,r in zip(L,R):
    if 'HAND' in r[0][0][0]:
      f=x[1][0];V=set()
      for s in range(8):
        I=In(rb(32),M0,N0,warm=0);q=go(job(I.seed,[I.run],[f],memo=0)).r[0];V.add((ST[q.st],q.end-q.c[f['ph']].t1,q.nc-f['ph'],q.ntx,q.nref))
      t=f['pc']^f['b'];print(cn(f['ph']),hex(f['pc']),'->',hex(t),fn(t),r[0][0],V)
if md=='edge': # a secret cell that leaves with a broken stack pointer; a word planted at each place of the stage after the opening
  L=[(0,[dict(ph=p,pc=y['done'],occ=1,k=2,a=13,b=1<<b)]) for p in range(1,len(I0.cells)) if sec(p) for b in range(2,32)]+[(0,[dict(ph=I0.ph['sO'],k=9,a=RB+a,b=7,pc=0)]) for a in range(K['BO'],K['BOE'],4)];rep(L,jobs(L),kf)
if md=='bootjump': # reset inside a lane, then the program counter at boot (MPU still off): each of PC bits 1 to 18 at every boot site; ANY: any address of the public text
  IN+=[In(I0.seed,rb(32),N0,0)];B=[a for p,a,k in S if p==0];Rs=[dict(k=7,ph=I0.ph[c],occ=o) for c in('F2','TA','MA','MB','O') for o in(30000,2000000) if o<I0.cells[I0.ph[c]][2]-I0.cells[I0.ph[c]][1]]
  L=[(0,[r,dict(run=1,ph=0,pc=a,occ=1,k=2,a=15,b=1<<b)],2) for r in Rs for a in B for b in range(1,19)] if not E('ANY') else[(0,[r,dict(run=1,ph=0,pc=a,occ=1,k=2,a=15,b=a^t)],2) for r in Rs[-4:-1] for a in(B[0],y['done']) for t in sorted({s[1] for s in S if tno(s[1])==0 and fn(s[1])[-3:]!='cmp'})]
  ky=lambda x:(cn(x[1][0]['ph']),hex(x[1][1]['pc']),fn(x[1][1]['pc']^x[1][1]['b']))
  for f in(one,pz):PZ(0);R=jobs(L,f);rep(L,[(r[0][1:],r[1][1:],*r[2:]) for r in R],ky)
if md=='flcode':two([[dict(k=4,ph=p,a=a,b=1<<b)] for p in[I0.ph[c] for c in E('AT','TB,MB,Jb,O,wS').split(',')] for a in range(FL,JS['sup'][1]) for b in range(8)],lambda x:(cn(x[1][0]['ph']),hex(x[1][0]['a']-FL),x[1][0]['b']))
if md=='hostile': # RAM and registers chosen by the host at reset (code that sends the seed, pointers and frames to it), one fault at boot, in W1, W2 or their supervisor passes
  IN[:]=[In(I0.seed,M0,N0,0)];I0=IN[0];S=[s for s in sites(I0) if s[0]<3];pay=bytes.fromhex('45f20000c0f6d57040f2c001c4f2000102680a6042680a60fee700bf00bf00bf');P4=lambda *a:struct.pack('<%dI'%len(a),*a);t=RB+0x101
  FI=[(pay*1024),(P4(t)*64+pay+P4(t)*8192)[:32768],(P4(t,1<<24)*32+pay+P4(t,1<<24)*4096)[:32768],(P4(0x5a5a5a5a)*64+pay+P4(0x5a5a5a5a)*8192)[:32768]];RV=[(t,t,0),(t,0x400000e0,0x555),(0x400000c0,0x0fd55000,0xaaa),(0x0fd55000,0x400000c0,0xaaa),(0xe000ed94,0,0x1ffe),(0xe000ed08,RB,0x1ffe),(0xe000ed08,RB,0x7ff)]
  F=[f for p,a,k in S if sup(a) for f in fe(p,a)]+[dict(ph=p,pc=a,occ=1,k=1) for p,a,k in S]+[dict(k=6,ph=0,a=a,pc=0) for a in{s[1] for s in S}]+[dict(ph=p,pc=a,occ=1,k=2,a=r,b=b) for p,a,k in S for r,b in BITS if p==0 or r in(13,14,15,17,18)]+[dict(k=4,ph=0,pc=0,a=a,b=1<<b) for a in[*range(FL,JS['sup'][1]),*range(FL+0x3ffc0,FL+0x3fff8)] for b in range(8)]
  def ho(f):
    o=set()
    for i,x in enumerate(FI):
      G.plant(x)
      for v in RV[i::4] if f['k']==4 or f['k']==2 and(f['a']<13 or f['ph']) else RV:a=one((0,[dict(k=12,ph=0,a=0,b=RS),dict(k=13,ph=0,a=v[0],b=v[1],c=v[2]),f]));r=R_.r[0];o.add((a[0][0][0],r.ttx,r.tref,r.nref,hash(vw(r))))
    return o
  R=mp.Pool(NP).map(ho,F,20);print(MD,md,len(F),'faults x up to 28 fills',collections.Counter('MOVES '+' / '.join(sorted({y[0] for y in o})) if len(o)>1 else[*o][0][0] for o in R));print(collections.Counter((f['k'],f['ph'],hex(f['pc'] or f['a']),f['k']==2 and f['a'],'SENT'*any(y[1] for y in o)) for f,o in zip(F,R) if len(o)>1 or[*o][0][1]).most_common(25))
if md=='lanetrace': # all three lanes run, positions planted from one run: address and branch traces over n keys
  b=bytes(go(job(I0.seed,[I0.run],[dict(k=7,ph=I0.ph['O'])],memo=1)).ram);G.plant(b);D=collections.defaultdict(set);P=I0.ph
  for i in range(n):r=go(job(rb(32),[I0.run],[dict(k=3,ph=P['KT'],a=RB+K['T'],b=1),dict(k=3,ph=P['KM']+1,a=RB+K['M'],b=1),dict(k=12,ph=P['O']+3,a=K['J'],b=K['J']+128),dict(k=3,ph=P['KO']+3,a=RB+K['BO'],b=1)],memo=0,trace=1)).r[0];[D[nm(c)].add((c.h0,c.h1,c.t1-c.t0)) for c in r.c[1:r.nc]]
  print(MD,{k:len(v) for k,v in D.items()})
if md=='stage': # does the opening cell keep anything but final words in the stage?
  p=I0.ph['O'];e=bytes(go(job(I0.seed,[I0.run],[dict(k=7,ph=p+1)],memo=1)).ram);b0=bytes(go(job(I0.seed,[I0.run],[dict(k=7,ph=p)],memo=1)).ram);c=0
  for o in range(20000,I0.cells[p][2]-I0.cells[p][1],97003):a=bytes(go(job(I0.seed,[I0.run],[dict(k=7,ph=p,occ=o)],memo=1)).ram);c+=sum(a[i] not in(0,e[i]) for i in range(K['BO'],K['BOE']))
  print(MD,'bytes in the stage that are neither zero nor final',c)
if md=='boot': # reset inside the lanes under two keys, then every skip, fetch bit, PC, SP and LR bit of the boot instructions in the first NB bytes; n cuts each
  IN+=[In(I.seed,M0,N0,0) for I in IN[:2]];B=[a for p,a,k in S if p==0 and a<y['boot']+int(E('NB',24))];F2=[f for a in B for f in fe(0,a,run=1)+[dict(run=1,ph=0,pc=a,occ=1,k=1,a=0,b=0)]+[dict(run=1,ph=0,pc=a,occ=1,k=2,a=r,b=1<<b) for r in(13,14,15) for b in range(1,32)]];P=[s for s in S if sec(s[0]) and cn(s[0])[0] in'FT' and not sup(s[1])]
  Cs=[dict(k=7,ph=p,occ=g.randrange(min(400000,I0.cells[p][2]-I0.cells[p][1]))) for p,a,k in g.choices(P,k=n)];L=[(i,[c,f],2+i) for f in F2 for c in Cs for i in(0,1)];R=jobs(L);V=collections.defaultdict(collections.Counter);[V[x[1][1]['k'],hex(x[1][1]['pc']),x[1][1]['a'],hex(x[1][1]['b'])].update([r[0][-1][0]]) for x,r in zip(L,R)]
  print(MD,md,len(F2),'faults x',2*n,'cuts; views that depend on the cut or key',[(k,dict(v)) for k,v in V.items() if len(v)>1],'on the key',sum(a[0][-1]!=b[0][-1] for a,b in zip(R[::2],R[1::2])))
