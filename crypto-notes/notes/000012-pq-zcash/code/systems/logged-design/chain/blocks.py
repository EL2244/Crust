# blocks.py STAGE.. : full-size eras; the run skips to a late era, with made-up records for those skipped. Stages: blocks (sizes SZ), ring (groups RG), era, switch, worst (a run of its own, after blocks at SZ=910), device. Releases are cached in CACHE
import os,sys
for k,v in dict(E=32768,LAG=512,LA=4096,MD=100,DL=100,BACK=10,LF=1024,LIVE=38,BR='0:M:256',SUB=1<<45,POOL=1).items(): os.environ.setdefault(k,str(v))
K=int(os.environ['BR'].split(':')[-1].split('+')[-1]); os.environ.setdefault('T0',str((K-1)*32768+(600 if 'era' not in sys.argv else -4300)))
if 'switch' in sys.argv: os.environ['BR']='0:Q:%d,%d:M:%d'%(K,int(os.environ['T0'])+133,K)
from parties import *
fr=lambda *i:G('fr',*i); W=Twin(); D_=[Device(G('seed',i)) for i in range(8)]; H=[Host(d,4) for d in D_]; md=lambda v:sorted(v)[len(v)//2]; P=lib(1); CA=os.environ.get('CACHE',HERE+'/build/cache'); os.makedirs(CA,exist_ok=True)
def cpu(): t=os.times(); k=[open('/proc/%s/stat'%p).read().split() for p in open('/proc/self/task/%d/children'%os.getpid()).read().split()]; return t[0]+t[2]+sum(int(x[13]) for x in k)/100,t[1]+t[3]+sum(int(x[14]) for x in k)/100      # live workers too
def say(*a): print(*a,flush=True)
def cnt(): o={k:'%d x %.1f / %.1f'%(len(v),1e3*min(v),1e3*md(v)) for k,v in pf.CNT.items()}; pf.CNT.clear(); return 'ms least / median:',' '.join(k+' '+v.replace(' ','') for k,v in o.items())
def fund(n,w=8):
    for a in range(0,n,1024): W.mine(mint=[H[i%w].addr(fr('h',i),12)+(10**8,) for i in range(a,min(n,a+1024))])
    W.mine(n=MD+BACK); return [x.notes(W.F) for x in H]
def cached(k,f):
    p='%s/%s'%(CA,G('ca',k,W.F.hd,P.ty,P.tya,P.bid,PAR,pf.REAL.strip('n'),BUILD).hex()[:24])
    if not os.path.exists(p): open(p+'.t','wb').write(f()); os.rename(p+'.t',p)
    return open(p,'rb').read()
def timed(w,f):
    c=cpu(); r=f(); say(w,'user %.2f sys %.2f s'%(cpu()[0]-c[0],cpu()[1]-c[1]),*cnt()); return r
def show(w,raw,n):      # bytes from the wire; V in a pruned node, single core, least of five runs
    B=Blk(raw); c=list(map(len,B.col)); memo=c[5]+c[6]+sum(sum(len(leb(len(p))) for p in f.parts)-f.n-7 for f in B.fs); th,pf.THR=pf.THR,1; v=[]
    for _ in range(5): TM.clear(); t=time.time(); B=W.P.add(raw); v.append((time.time()-t,dict(TM))); W.P.undo()
    pf.THR=th; t,m=min(v,key=lambda x:x[0]); pf.CNT.clear(); x=m.get('nodes',0)+m.get('seals',0)
    say('BLOCK',w,'payments',n,'bytes',len(raw),'log, seals',c[9:],'bare a payment %.1f'%((len(raw)-memo)/n),'with memos %.1f'%(len(raw)/n),'cover %.1f'%((c[9]+c[10])/n),'V ms %.1f: proofs %.1f (%.3f a payment; table %.1f)'%(1e3*t,1e3*x,1e3*x/n,B.tm/1e3),{k:round(1e3*y,1) for k,y in m.items()})
def paths(w,R,n,direct=1):
    o=join(R); say('upload B a payment',sum(len(r.wire()) for r in R)//n,'less memos',sum(len(r.wire())-len(r.f.cols[4])+7 for r in R)//n)
    if direct: show(w+' direct',timed('close',lambda:mine(W.F,[o])),n)
    if P.Q: return o
    if len(o.tops)>1:
        o=timed('merge',lambda:merge(W.F,o)); b=o.wire(); o=timed('relay check',lambda:robj(b).check(W.F)); say('object',G('x',b).hex()[:8],'B',len(b),'less memos',len(b)-sum(len(r.f.cols[4])-7 for r in R),'tops',len(o.tops),'nodes',sum(len(t.nodes()) for t in o.tops)); show(w+' merged',timed('close',lambda:mine(W.F,[o])),n)
    if 3 in P.nt: q=timed('shrink',lambda:merge(W.F,o,ty=3)); show(w+' one-slot top',timed('close',lambda:mine(W.F,[q])),n)
    return o
say('REAL',pf.REAL,BR,KM.a,'T0',T0,'ids of all types',G('ids',getattr(P,'ids',0)).hex()[:16])
if 'blocks' in sys.argv:
    SZ=list(map(int,os.environ.get('SZ','1,16,75,910').split(','))); n=max(SZ); N=fund(2*n+32); A=[d.addr(0,5) for d in D_]
    R=timed('releases',lambda:pmap(lambda i:cached(i,lambda:H[i%8].pay(W.F,[(A[(i+1)%8],1000+i,b'x')],fr(i),first=i&8,ins=N[i%8][i//8*2:i//8*2+2])[0].wire()),range(n))); t=[]
    for b in R[:75]: a=time.time(); r=rrel(b); native(W.P,[r.f]); bare(r).check(W.P); t.append(time.time()-a)
    say('relay admits a release (parse, form checks, Derive, weights, Check of leaf and approval, phi, Tie): ms least %.2f median %.2f'%(1e3*min(t),1e3*md(t)),*cnt()); R=list(map(rrel,R))
    for w in range(2-P.Q): L_=timed('lone x 12',lambda:[len(mine(W.F,[merge(W.F,join([r]),ty=3) if w else join([r])]))-len(r.f.cols[4])+6 for r in R[:12]]); say('lone',('direct','one-slot')[w],'bare: mean',sum(L_)//len(L_),'least',min(L_),'most',max(L_))
    for k in SZ: o=paths('n2',R[:k],k,k<=ev('DMAX',1100))
    if not P.Q:      # a rival block takes a random half; a party that holds the object only cuts, closes, re-merges
        b=o.wire(); del R; o=robj(b).check(W.F); x=o.cut(lambda f:f.wid[0]&1); y=o.cut(lambda f:not f.wid[0]&1); raw=mine(W.F,[x]); show('half, cut',raw,len(x.fs)); assert not W.add(raw); y=robj(y.wire()).check(W.F); show('rest, cut',timed('close',lambda:mine(W.F,[y])),len(y.fs))
        r=[H[i].pay(W.F,[(A[0],9,b'')],fr('late',i),ins=N[i][-2:])[0] for i in range(3)]; y=timed('re-merge',lambda:merge(W.F,join([y]+r))); raw=mine(W.F,[y]); show('rest re-merged with 3',raw,len(y.fs)); assert not W.add(raw)
    else: W.mine([o])
    t=time.time(); x=Host(D_[1],0); V=Cols(); c=[Cols.serve(y.B) for y in W.F.b]; [V.add(y) for y in c]; say('restore from seed on columns',sum(map(len,c)),'of',sum(len(y.B.raw) for y in W.F.b),'B: balance',x.bal(V),'notes',len(x.notes(V)),'%.2f s'%(time.time()-t))
if 'worst' in sys.argv:      # covers at the caps
    N=fund(2*910+32); R=[rrel(cached(i,0)) for i in range(256)]; o=[join(R[i:i+2]) for i in range(0,128,2)]; show('64 seals, 128 unbatched',timed('close',lambda:mine(W.F,o)),128)
    v=[W.add(mine(W.F,[(x,b'x') for x in y])) for y in(o[:63]+[join(R[126:127]),join(R[127:128])],o[1:]+[join(R[:2]+[merge(W.F,join(R[128:130]))])])]; say('65 seals, 129 slow',v); assert v==['vcap.seals','vcap.tops']
    o=merge(W.F,merge(W.F,join(R[:128]),ty=3),ty=3); show('128 tops over two one-slot levels, one seal',timed('close',lambda:mine(W.F,[o])),128)
    o=merge(W.F,join(R),levels=1,batch=1); show('64 tops, solo roots',timed('close',lambda:mine(W.F,[o])),256); o=merge(W.F,o,batch=1); show('one tree, solo roots',mine(W.F,[o]),256)
    for k in 4,16: show('holders of %d bodies, then one merger'%k,mine(W.F,[merge(W.F,join(robj(merge(W.F,join(R[i:i+k])).wire()).check(W.F) for i in range(0,256,k)))]),256)
    o=join(R[:1])
    for i in range(16): o=merge(W.F,join([o]+R[3*i+1:3*i+4]))
    show('chain of 16 levels',mine(W.F,[o]),49); show('the same, cut to the deepest form',mine(W.F,[o.cut(lambda f:f.wid!=R[0].f.wid)]),1); say('17th level merges',len(merge(W.F,join([o]+R[60:63])).tops)==1)
if 'switch' in sys.argv:      # stage 1 > stage 2: the last Q block, pending forms lapse, new presses, the first merged block on an anchor of stage 1, a reorg across
    n=ev('SW',75); lib(2); N=fund(4*n+32); A=[d.addr(0,5) for d in D_]; mk=lambda a:list(map(rrel,pmap(lambda i:H[i%8].pay(W.F,[(A[(i+1)%8],1000+i,b'x')],fr(i),ins=N[i%8][i//8*2:i//8*2+2])[0].wire(),range(a,2*n)))); W.mine(n=BR[1][0]-TAIL-1-W.F.t)
    R=timed('releases Q',lambda:mk(0)); W.mine(n=TAIL); raw=timed('close',lambda:mine(W.F,[join(R[:n])])); show('last of stage 1',raw,n); rival=mine(W.F,[join(R[n:])]); assert not W.add(raw); say('left pending',n,'still valid',sum(fits(W.F,r.f) for r in R[n:]))
    P=lib(2); R=timed('releases M',lambda:mk(n)); say('anchor below the branch',R[0].f.l<BR[1][0]); o=paths('first of stage 2',R,n); W.mine([o]); W.back(2); assert not W.add(rival); say('reorg: rival last block spends the same notes; stage 2 forms still valid',sum(fits(W.F,r.f) for r in R),'payee',Host(D_[1],0).bal(W.F))
if 'ring' in sys.argv:
    for g in map(int,os.environ.get('RG','16,1024').split(',')):
        N=fund(2*g,1)[0][-2*g:]; A=[D_[1].addr(0,i) for i in range(8)]
        def mk(): p=timed('plan',lambda:H[0].plan(W.F,[(A[i%8],10+i,b'') for i in range(2*g-1)],fr('r',g),ins=N)); say('request B',len(H[0].req(p,0))); timed('press',lambda:H[0].ask(p)); return H[0].release(p,timed('prove',lambda:H[0].prove(p,W.F,fr(g),mp=lambda f,x:pmap(f,x,max(1,pf.THR>>P.sd)))),W.F).wire()
        r=rrel(cached(('ring',g),mk)); o=paths('ring of %d groups'%g,[r],1,g<=ev('DMAX',1100)); W.mine([o]); say('payee holds',Host(D_[1],0).bal(W.F))
if 'era' in sys.argv:      # one plan, one press; proofs on both sides of an era's end, and a fee bump
    N=fund(16); A=D_[1].addr(0,1); W.mine([join([H[1].pay(W.F,[(A,5,b'')],fr(1))[0]])]); p=H[0].ask(H[0].plan(W.F,[(A,7,b'')],fr(2),far=W.F.t+10**4)); rl_=lambda i,**k:H[0].release(p,H[0].prove(p,W.F,fr(i),**k),W.F)
    for i,k in enumerate((1,1000,3400,600)): W.mine(n=k); r=rl_(i); say('t',W.F.t,'era',era(W.F.t),'e',ix(r.f.l),'p',pb(r.f.l),'fee',r.f.fee,'fits',fits(W.F,r.f),'presses',len(D_[0].log))
    r2=rl_(9,fee=2*r.f.fee); raw=mine(W.F,[join([r2])]); show('bumped re-proof',raw,1); assert not W.add(raw); say('older proof refused',not fits(W.F,r.f),'presses',len(D_[0].log),'payee',Host(D_[1],0).bal(W.F),'pruned peak',W.P.peak)
if 'device' in sys.argv:      # presses on the emulated Cortex-M4 image; bytes and verdicts against the host reference
    from emulated import *
    Emu.say=lambda s,*a:a[1:] and say('M4',*a); d=Emu(D_[0].seed); W.mine(to=d.tkey(4)); N=fund(64); x=Host(d,4); R0,ds,tau=found('f',2,[Emu(G('m',i)) for i in range(3)]); A=ds[0].addr([R0,0],1,tau[0]); co=x.coins(W.F)
    r=[x.pay(W.F,[(A,10**6,b'')],fr(i),first=i&1,**k)[0] for i,k in enumerate((dict(ins=N[0][:1]),dict(ins=N[0][1:3],n=8),dict(ins=N[0][3:4],tout=[(D_[1].tkey(0),9)])))]; q=x.plan(W.F,[(A,5,b'')],fr(9),ins=N[0][4:6],n=4); e=x.plan(W.F,[],fr(9),ins=[],tin=co); W.mine([merge(W.F,join(r))]); W.mine(n=BACK); print(d.log[0])
    y=Host(0,R0,ds); u=y.plan(W.F,[],fr(8),sg=(0,1),n=6); v=[]; en=sorted(R0[2][:2]+[[h('pp',b'',b'',15),Z32]]); pl=[en.index(a) for a in R0[2][:2]]
    for h_,p,k in [(x,q,k) for k in(dict(pid=Z32[:31]),dict(par=Z32[:8]),dict(bid=P.bid),dict(w=q.q['w']-1),dict(w=q.q['w']-1,vbal=1),dict(R=1),dict(R=3),dict(cap=9),dict(cap=q.q['w']+1),dict(lm=2**56),dict(kd=Z),dict(file=5),dict(seat=[None,0]),dict(t=2),dict(br=1),dict(br=BD[0][:31]+b'x'),dict(r=Z32[:16]),dict(tp=b'\0\0\1'+bytes(52)),dict(tp=b'\0\0\1'+le(1|1<<56)+bytes(44),vbal=1,w=q.q['w']-1),{'in':[max(q.q['in'],key=bool)]*2+[None]*2})]+[(x,e,k) for k in(dict(kd=None),dict(file=3),dict(seat=[None]),dict(tin=[[4,1]]))]+[(y,u,k) for k in(dict(seat=[0,0,None]),dict(seat=[0,None,1]),dict(seat=[0,5,None]),dict(t=1,seat=[0,None,None]),dict(file=[R0,1]),dict(g=1))]+[(x,q,dict(bk=[1+[bool(a[0]) for a in q.q['out']].index(True)])),(y,u,dict(file=[R0[:2]+[en],pl[0]],seat=pl+[None])),(x,q,dict(k=Z32))]:
        raw=enc(dict(dec(h_.req(p,0))[0],**k)); o=[]
        for f in h_.devs[0].approve,h_.devs[0].ref:
            try: f(raw); o.append(1)
            except (Bad,IndexError): o.append(0)
        v.append(o)
    say('hostile: blank send record, pad of another place, blinding key 0: taken by image, reference',v[-3:]); v=v[:-3]; say('hostile requests',len(v),'taken by the image',sum(a for a,_ in v),'by the reference',sum(a for _,a in v)); [h_.ask(p,[0]) for h_,p in((x,q),(y,u))]; say('M4 refuses an honest deposit (no clear input in this image)',m4(d.seed,x.req(e,0))[2]); print(d.log[2])      # controls: the honest twins
    c_=[o for o in x.notes(W.F) if o['o'][0]=='c']; x.ask(x.plan(W.F,[(D_[1].addr(0,i),5,b'') for i in range(7)],fr(11),ins=c_+N[0][4:8]))      # change inputs, seven payees
    raw=mine(W.F,[join([y.pay(W.F,[(D_[1].addr(0,1),77,b'')],fr(3),sg=(2,0))[0]])]); show('2-of-3 on M4 replies',raw,1); assert not W.add(raw); say('payee',Host(D_[1],0).bal(W.F),'file',y.bal(W.F))
if __name__=='__main__': say('done',W.n)
