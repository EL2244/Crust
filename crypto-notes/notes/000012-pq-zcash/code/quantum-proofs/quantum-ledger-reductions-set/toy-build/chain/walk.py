# walk.py seed blocks rate [dir]: honest users with drops, clones, restores, reorgs; a cheat who retries spent notes; surveys; export
from invariants import *
import random,sys,collections
sd,NB,rate=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); ex=sys.argv[4] if sys.argv[4:] else None; r=random.Random(sd); R=r.randbytes; c=collections.Counter(); OFF.update(os.environ.get('OFF','').split())
U=4; DEP=3; seeds=[R(32) for _ in range(U)]; dev=[Device(x) for x in seeds]; ho=[Host(*d.enrol()) for d in dev]; V=Full(); P=Pruned(DEP); pool=[]; plans=[]; old=[]; sleep={}; seen=set(); sy={}; ys={}; zs={}; mk={}; pads={}
wk={}
def rel_(u,Q,W=None,fr=None,**k):
    W=W or V; o={}; fr=fr or (b'fixed' if r.random()<.3 else R(8)); l=k.pop('l',None); l=max(0,W.t-r.choice((0,0,1,2,3))) if l is None else l; x=ho[u].release(W,Q,l,k.pop('fee',0) or r.randint(1,Q['q']['cap']),fr,out=o,**k)
    if x and not k:
        mk[x[0]]=u,Q; c['release']+=1; wk[x[3]]=o['wit'],o['ck']; c['p%d real%d'%(o['f']['p'],sum(i['re'] for i in o['W']['in']))]+=1; c['b=e+1']+=any(i['b']>ix(l) for i in o['W']['in']); c['age']=max(c['age'],max(ix(l)-i['b'] for i in o['W']['in']))
        f,w,po=o['f'],o['W'],o['po']; t=w['th']; y=[(f[k],k,t) for k in('a','cm1','memo')]+[(po['B'],'B',t),(f['cm0'],t,f['fee'])]+[(z,j,o['ck']) for j,z in enumerate([po['nu'],po['ct'],x[1]]+po['wr']+([po['tg'],po['ce']] if RT==1 else []))]+[(z,'o',j,k,t,k==2 and j==0 and f['fee']) for j,q in enumerate(po.get('op',())) for k,z in enumerate(q)]+[(o['ck'],fr,t,f['fee'],l,x[3][528:SH])]
        for z,*g in y+[(z,k,ix(l)+d,*((i['a'],i['j']) if i['re'] else (t,j))) for d in range(1+f['p']) for j,i in enumerate(w['in']) for k,z in enumerate((f['nf'][d][j],po['y'][d][j]))]:      # words and symbols of the leak match one to one
            g=tuple(g); c['repeats']+=z in sy; c['PATTERN']+=sy.setdefault(z,g)!=g or ys.setdefault(g,z)!=z
        for a,b in [(po['nu'],(po['ct'],po['wr'],po.get('ce'))),(po.get('tg'),po.get('ce')),(po['B'][:72],po['B'])]+[z for j,q in enumerate(po.get('op',())) for z in((q[0][:72],q[0]),(q[1],(q[2]+f['fee']*(1-j))%LIM))]: c['PAD']+=pads.setdefault(a,b)!=b      # one key, one plaintext
        if ex and x[3] not in seen:
            seen.add(x[3])
            for n,d in dict(stm=x[3],wit=o['wit'],ck=o['ck'],form=x[0],prt=pport(po),**(dict(stub=x[1],body=x[2]) if os.environ.get('PAY') else {})).items(): open('%s/%d_%03d.%s'%(ex,sd,len(seen),n),'wb').write(d)
    return x
def both(B):      # the same block on both nodes
    global V
    a,b=V.add(B),P.add(B); c['verdicts']+=1
    if type(a) is str or type(b) is str: c['DIFF']+=a!=b; c['no '+str(a)]+=1; return type(b) is not str and P.undo()
    V=a; c['DIFF']+=(V.root(V.t),V.pool,V.ut,V.roots(V.t//E))!=(P.rt[P.t],P.pool,P.ut,P.R) or any(V.zid(l)!=z for l,z in P.z.items()) or P.z.keys()!=P.rt.keys(); c['FALSE']+=false(V,V); c['same roots, other zid']+=zs.setdefault((V.t,rts(V)),V.zid(V.t))!=V.zid(V.t); c['mined']+=len(B['f']); return True
def fund(u):      # deposit of an issued coin
    co=[q for q,x in V.ut.items() if x==(dev[u].to,SUB)]
    if not co: return []
    Q=ho[u].plan(V,dict(ins=[],to=ho[r.randrange(U)].addr(r.choice((1,2)))+(r.randint(1,900),b'dep'),vbal=-SUB,tr=(co[:1],[]),cap=9,lmax=V.t),R(8),dev[u]); return [rel_(u,Q)]
def pay(u,W,N=None):
    N=N or [o for o in ho[u].bal(W) if ho[u].cm(o) not in sleep]; N=N[-2:] if r.random()<.3 else N; N=r.sample(N,min(len(N),r.choice((1,2)))); v=sum(o['v'] for o in N); it=dict(ins=N,cap=r.randint(1,5),lmax=W.t+r.choice((2,40)),exp=r.choice((None,W.t+30))); k=r.random()
    co=[q for q,x in W.ut.items() if x[0]==dev[u].to]
    if k<.15 and co: q=r.choice(co); it.update(vbal=-W.ut[q][1],tr=([q],[]),ins=N if k<.07 else []); v=sum(o['v'] for o in it['ins'])+W.ut[q][1]; c['deposit']+=1
    elif k<.3 and v>30: it.update(vbal=20,tr=([],[(dev[r.randrange(U)].to,20)])); v-=20; c['withdraw']+=1
    if v<=5: return
    if r.random()<.85: it['to']=ho[r.randrange(U)].addr(r.choice((1,2)))+(r.randint(0,v-5),b'pay')
    fr=r.choice((R(8),b'')); Q=ho[u].plan(W,it,fr,dev[u]); c['STUCK']+=not Q
    if not Q: return
    if r.random()<.1: c['BYTES']+=Host(*dev[u].enrol()).plan(W,it,fr,Device(seeds[u]))!=Q; c['replan']+=1
    if 'to' in it and r.random()<.1: rel_(u,ho[u].plan(W,dict(it,to=ho[u-1].addr(1)+it['to'][2:]),fr,dev[u]),W); c['other payee']+=1      # a clone with the same coins, never sent
    plans.append((u,Q)); x=rel_(u,Q,W); x=x or rel_(u,Q,W,l=W.t); c['STUCK']+=not x
    if not x: return
    old.append(x)
    if r.random()<.8: pool.append(x)
    else: c['drop']+=1
def survey(fresh):
    s=0
    for u in range(U):
        b=ho[u].bal(V); s+=sum(o['v'] for o in b)
        if fresh: c['restore']+=1; ho[u]=Host(*Device(seeds[u]).enrol()); c['RESTORE']+=ho[u].bal(V)!=b
    l=[x for y in V.path for x in y.lv]; m=[txid(parse(b)) for y in V.path[1:] for b in y.B['f']]; c['survey']+=1; c['SUPPLY']+=s!=V.pool; c['TWIN']+=len(set(l))<len(l) or len(set(m))<len(m)
    for l in(V.t,r.randint(0,V.t)): c['HIST']+=rd(P.z.get(l) or V.zid(l),l)!=true(V,l)
    for x in [x for y in V.path[-97:] for x in y.x][-12:]: c['UNSOUND']+=not sound(V,x); c['labels read']+=1
    if RT+LK>1: a,b=refs(V,V.path[1:][-130:],list(zip(ho,dev))); c['charges']+=a; c['REF']+=len(b)
    for y in V.path[-40:]:      # every mined form was approved as shown
        for b in y.B['f'] if y.B else (): f=parse(b); g=[d.log[txid(f)] for d in dev if txid(f) in d.log]; c['DEV']+=not g or not(f['fee']<=g[0][0]['cap'] and f['l']<=g[0][0]['lmax'] and f['cm0']==cmf(g[0][1][1][0],f['a'],0,g[0][0]['w']-f['fee']))
def forge(l):      # one payment of an admitted list gets a false body: a flipped bit, or a flipped message whose digests follow
    i=r.randrange(len(l)); f,st,bd,stm=l[i]; P_=PF[0]
    if r.random()<.5: a=r.randrange(len(bd)); bd=bd[:a]+bytes([bd[a]^1<<r.randrange(8)])+bd[a+1:]
    else: z=(C.c_uint64*16)(); P_.L.pay_offsets(z); k=r.randrange(1,6); P_.flip=k,r.randrange(z[k],z[k+1]),1<<r.randrange(8); st,bd=P_.prove(stm,*wk[stm],forcing=1); P_.flip=None
    if P_.check(stm,st,bd): return
    c['forge tries']+=1; c['FORGED']+=bool(both(block(P,l[:i]+[(f,st,bd,stm)]+l[i+1:])))
def mine(extra=()):
    r.shuffle(pool); l=admit(V,list(extra)+[x for x in pool if r.random()<.7]); BP and l and r.random()<.3 and forge(l); ok=both(block(P,l,r.choice(dev).to if V.t<9 or r.random()<.25*rate else b'')); c['STUCK']+=not ok; pool[:]=[x for x in pool if V.t<parse(x[0])['l']+LA+DEP]
def cheat(d):      # a spent note, approved again, at anchor depth d, past the host's tests
    u,Q=r.choice(plans[-6:] or [(0,0)]); N=[o for o in ho[u].scan(V) if not ho[u].live(V,o) and o['v']>5]
    if N: o=r.choice(r.random()<.7 and [o for o in N if o['a'] in [i and i['a'] for i in Q['q']['in']]] or N); Q=ho[u].seal(ho[u].request(dict(ins=[o],cap=2,lmax=V.t),R(8)),dev[u]); c['respend tries']+=1; c['RESPEND']+=bool(both(block(P,[rel_(u,Q,force=True,l=max(o['t'],V.t-d))])))
while V.t<NB and c['STUCK']<9:
    u=r.randrange(U); hot=V.t%E in(E-3,E-2,E-1,0,1,2,3,4,5); k=r.random()/rate/(1.4 if hot else .5)
    if k<.5: pay(u,V)
    elif k<.58: pay(u,V.path[max(0,V.t-r.randint(1,3))]); c['clone']+=1      # a lagging clone
    elif k<.7 and plans: u,Q=r.choice(plans[-6:]); x=rel_(u,Q); c['bump']+=bool(x); x and (pool.append(x),old.append(x))
    elif k<.85: cheat(r.randint(0,LA))
    elif k<1 and old: x=r.choice(old[-12:]); c['replay tries']+=1; both(block(P,[x,x] if r.random()<.2 else [x]))
    edge=V.t%E==LAG+LA-2+DEP      # the deepest undo back to the last block that reads the old set
    if r.random()<(.3 if edge else .12 if hot else .03):
        d=DEP if edge else r.randint(1,DEP)
        if P.t-d>=max(P.hi-DEP,0):
            for _ in range(d): P.undo()
            c['reorg']+=1; c['over seam']+=V.t//E!=(V.t-d)//E; pool+=[x for x in old[-8:] if x not in pool]; V=V.path[V.t-d]
            if r.random()<rate: cheat(LA-1)
    if V.lv and P.t>P.hi-DEP and r.random()<.15 and all(b in mk for b in V.B['f']):      # the tip closed again on other proofs; a release made on the first tip is replayed
        n=len(old); pay(u,V); B=V.B; P.undo(); V=V.path[-2]; l=[rel_(*mk[b],fr=R(8),l=parse(b)['l'],fee=parse(b)['fee']) for b in B['f']]; c['STUCK']+=not(all(l) and [x[0] for x in l]==B['f'] and both(block(P,l,B['to']))); c['closed again']+=1
        for x in old[n:]:
            if parse(x[0])['l']==V.t: c['stale tries']+=1; c['STUCK']+=not rel_(*mk[x[0]],fr=b'fixed',l=V.t,fee=parse(x[0])['fee']); c['STALE']+=bool(both(block(P,[x])))!=(RT==1)
    mine(fund(u) if V.t<9 or r.random()<(.15,.6)[V.t%E==0]*rate else [])
    if V.t%E==1 and V.lv and r.random()<.5:
        for u in range(U):
            N=[o for o in ho[u].bal(V) if o['t']==V.t]
            if N: pay(u,V,N)
    if V.t in(12,13,40,200,500):
        for u in range(U): sleep.update({ho[u].cm(o):1 for o in ho[u].bal(V)[:1] if o['t']<V.t-DEP})
    if V.t%97==0: survey(V.t%194==0)
survey(True); pool.clear()
for _ in range(30):      # sweep everything to the transparent side from restored wallets, oldest first
    l=[]
    for u in range(U):
        N=[o for o in ho[u].bal(V) if o['v']]
        for N in [N[i:i+2] for i in range(0,min(len(N),24),2)]:
            v=sum(o['v'] for o in N); Q=ho[u].plan(V,dict(ins=N,cap=1,lmax=V.t,vbal=v-1,tr=([],[(dev[u].to,v-1)])),R(8),dev[u]); x=Q and rel_(u,Q,l=V.t); c['STUCK']+=not x; l.append(x); c['swept']+=len(N)
    if not l or c['STUCK'] or not both(block(P,l)): break
survey(False); c['LEFT']=V.pool; c['sets held']=P.peak; c['eras']=V.t//E
print(sd,'FAULTS',{k:c[k] for k in c if k.isupper()},{k:c[k] for k in sorted(c) if not k.isupper()})
if type(PF[0]) is Rows: print('rows ran',PF[0].n,'disagree',PF[0].dis,'word flips',PF[0].wn,'WORD',PF[0].wbad)
if type(PF[0]) is Real: print('pay_stm equal, other',PF[0].eq,'proofs',PF[0].np)
if BP: print('block proofs made',BP.made,'checked',BP.checked,'accepted',sum(map(bool,BP.memo.values())))
