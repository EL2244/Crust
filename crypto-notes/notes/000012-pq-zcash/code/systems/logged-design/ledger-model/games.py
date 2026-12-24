# games.py N [cut=a,b+c] [ct=1] [s0=seed] [j=processes] [P.x=v] : the games of theft (Thf), change (Chg), lost outputs (Lost), freezing (Frz) and Restore, on hostile rosters and requests
# cut deletes clauses: l.* tests of the device, h.* of the host, pre.* premises of the games; ct prints counts
import sys,collections,traceback,multiprocessing as mp
from world import *
PARS=(0,1);OPENA=range(5)      # solo accounts; 4 has handles, other numbers are refused
class NF(File):      # any t, vr, four leaves; None = pad
    def __init__(s,t,mem,vr=None):
        s.nm='n';s.t=t;s.mem=mem;lv=[k.kd if k else h('pp',0,0,p) for p,k in enumerate(mem)];s.T=tree('pn',lv,2,0);s.true=G('roster',t,lv);s.vr=vr or s.true;s.hv=G(s.vr,'hv');s.kd=quo(root(s.T),s.hv,2**t-1);s.ok,s.hk,s.og=(G(s.vr,x) for x in('ok','hk','og'));s.sc={};s.c={}
    free=property(lambda s:sum(1 for k in s.mem if k and not k.H))
def takes(K,A):      # the file a key accepts
    if K.own and K.acct not in OPENA and on('l.acct'): return False
    if K.own: return A.kd==K.own.kd or not on('l.solo') and K in A.mem
    m=[k for k in A.mem if k];N=len(m)
    return K in m and(A.mem[:N]==m or not on('l.pad')) and(2<=A.t or not on('l.t2')) and(A.t<=N or not on('l.tN')) and(all(a.kd<b.kd for a,b in zip(m,m[1:])) or not on('l.rise')) and(A.vr==A.true or not on('l.vr'))
def dev(K,q,g):      # Approve; q['pl'] = place by group
    if K.own and K.acct not in OPENA and on('l.acct') or q['br'] not in(0,1,2): return
    A=q['gf'][0];I=[i for i in q['ins'] if i];C=len(q['gf']);pl=q['pl'];T=lambda c,ok:ok or not on('l.'+c)
    if I:
        if not(takes(K,A) and q['A'] is A and g in pl and T('own',A.mem[pl[g]] is K) and T('id',K.own or not q['tp'][0]) and T('t',len(pl)==A.t) and T('dist',len(set(pl.values()))==len(pl)) and T('pN',all(A.mem[p] for p in pl.values())) and T('gR',max(pl)<q['R'])): return
    elif not(K.own and q['A'] is K.own): return
    if not(T('par',q['par'] in PARS) and T('spar',all(o.get('par',0) in PARS for o in q['outs'])) and T('off',len(q['ins'])==q['n']) and T('din',len({ocm(i) for i in I})==len(I)) and T('len',all(len(pby(o.get('part',b'')))<P['PL'] for o in q['outs'])) and T('fill',all(not o['v'] for o in q['outs'] if 'ow' in o))
      and T('rng',all(0<=v<MAXV for v in[o['v'] for o in q['outs']+I]+[q['w'],abs(q['vbal'])])) and T('lm',q['lm']<LMX) and T('n',q['n']<P['NX']) and T('R',min(C,P['RS'])<=q['R']<=min(C,P['RX'])) and T('cap',floor(q,1)<=q['cap']<=q['w'])
      and T('bal',sum(i['v'] for i in I)==sum(o['v'] for o in q['outs'])+q['w']+q['vbal']) and q['tp'][1]+q['vbal']==tpf(q)[3]): return
    if not I: q=dict(q,tb=1,pl={0:0},seat=[A.mem[0] or K]+[None]*(C-1))
    p=core(q);m=mf(p['f']);K.log.append(dict(p,m=m,g=g))
    if q['tp'][0]: TSIG.add((q['tp'][0],m))
    return p,appr(q['br'],m,g,K.z,q['k'][g]) if I else None
CAPS=('v.room','v.lists','v.tops','v.groups','v.time','v.end','v.eras','v.nodes')
class Games(World):
    def __init__(s,seed):
        World.__init__(s,seed);s.all=[];s.pl=[];s.coins=[];mk=s.key
        so=[mk(1,0,0),mk(1,0,4),mk(1,0,3),mk(0,1,1)];sh=[mk(1,0,5),mk(1,0,6)];a=[mk(1,0),mk(1,0),mk(1,0),mk(0,1),mk(0,1),mk(0,0)]
        x=Key('uw',free=True);x.z,x.vk=a[0].z,a[0].vk;x.kd=kdf(x.vk,x.uw);x.H=0;y=Key('noseed',True,free=True);y.H=0;n=Key('nokey',free=True);n.vk=R();n.kd=kdf(n.vk,n.uw);n.H=0;srt=lambda m:sorted(m,key=lambda k:k.kd)+[None]*(4-len(m))
        kn=so+sh;s.F=[k.own for k in kn]+[NF(r.randint(2,len(m)),srt(m)) for m in(r.sample(a+[y,n],r.choice((2,3,3,4))) for _ in range(5))];s.good=list(s.F)
        s.F+=[NF(r.randrange(5),[r.choice(kn+a+[x,None,None]) for _ in range(4)],r.choice((None,R()))) for _ in range(2)]+[NF(r.randint(1,3),srt(r.sample(kn+a+[x],r.randint(1,3))),r.choice((None,R()))) for _ in range(2)]
        s.addr={};s.hd={}
        for A in s.F:
            for K in A.mem:
                if K and K in s.all and takes(K,A):
                    for u in US: d=A.ad(u);s.addr[d['pk'],d['ek'],d['par']]=A
                    if not K.own or K.acct==4 or not on('l.hand'): s.hd[A.handle()]=A
        s.AC=s.F+[s.Z];s.H=[];s.keys=s.all
    def key(s,H,rev,solo=None):
        K=Key('k',rev);K.H=H;K.acct=solo;s.all.append(K)
        if solo is not None: K.own=NF(1,[K,None,None,None],R());K.own.acct=solo
        return K
    def to(s,A=None):
        d=dict((A or r.choice(s.AC)).ad(r.choice(US)))
        if r.random()<.06: d[r.choice(('pk','ek','par'))]=r.choice((2,1))
        return d
    def scan(s,A,c):      # mints for account 4 and shared accounts only
        a=getattr(A,'acct',None);k=lambda o:o['u'][0] if isinstance(o['u'],tuple) else'p'
        return[o for o in A.scan(c) if a is None or a in dict(r=OPENA,p=OPENA,h=(4,))[k(o)]]
    got=lambda s,A,c,cm,v:any(ocm(o)==cm and o['v']==v for o in s.scan(A,c))
    def examine(s,c):
        for A in s.AC: A.scan(c)
        s.names()
        for f,_,_ in c.blk['fs']:
            m=mf(f);En=[e for K in s.all for e in K.log if e['m']==m]
            for i,q in enumerate(f['nf']):
                for o in{o for v in q for o in s.nm.get(v,())}:
                    for A in s.F:
                        if A.kd==o[0]:
                            s.ct['Thf tests']+=1
                            if sum(1 for K in A.mem if K and not(K.H and not any(e['m']==m and e['cs'][i]==OPEN[o]['c'] for e in K.log)))<A.t: s.hit('Thf','')
                            if A.free<A.t:
                                s.ct['Chg tests']+=1
                                if not(En and all(s.got(A,c,f['cm0'],e['q']['w']-f['fee']) and e['f']['parts'][0]==f['parts'][0] for e in En)): s.hit('Chg','')
            for e in En:
                s.ct['Lost tests']+=1
                if not s.got(e['A'],c,f['cm0'],e['q']['w']-f['fee']): s.hit('Lost chg','')
                for o,cm in zip(e['q']['outs'],f['cm']):
                    A=s.addr.get((o.get('pk'),o.get('ek'),o.get('par')))
                    if A and not s.got(A,c,cm,o['v']): s.hit('Lost out','')
        t=c.t-1-P['MAT']
        for i,(o,v,q) in enumerate(c.mints(t)):
            if(o,q) in s.hd: s.ct['Lost tests']+=1;s.got(s.hd[o,q],c,cmf(o,*alm(t,i),v),v) or s.hit('Lost mint','')
    def cn(s):      # a coin: fresh, used before, at a false value or falsely dated
        if s.coins and r.random()<.5: return r.choice(s.coins[-3:])
        x=s.coin(29 if r.random()<.9 else 20);s.coins.append((x[0],29,9*(r.random()<.2)));return s.coins[-1]
    def hplan(s,c,A,S=None,ok=0):
        tw=r.sample(range(24),r.choice((0,1,1,2)));cn=[0];x=lambda:not ok and(cn.append(0) or len(cn)-2 in tw);N=A.scan(c);S=S or r.sample(N,min(len(N),r.choice((0,1,1,2,2,3))))
        if x(): S=S+S[:1]
        if x(): S=S+[A.note(1,R(),9,R(),0)]
        O=[] if ok else[(s.to(),r.choice((0,1,5))) for _ in range(r.randrange(3))];vb,tp=(-r.choice((29,29,3)),s.cn()) if not S or not ok and r.random()<(.4 if A.t==1 else .05) else(0 if ok else r.choice((0,0,1)),(0,0,0));t=A.t+(r.choice((-1,1)) if x() else 0)
        q=req(A,r.randrange(3) if x() else branch(c.t),S,O,vb,tp,cap=99 if ok else r.choice((6,9)),lm=99 if ok else r.choice((c.t,99,99)),exp=0 if ok else r.choice((0,0,0,c.t+1)),n=max(2*t-1,2 if ok else 8 if x() else r.choice((2,3,5,7))),who=[s.zk]);C=len(q['gf']);q['par']=2 if x() else r.choice(PARS);q['htp']=1
        for o,(d,_) in zip([o for o in q['outs'] if 'pk' in o],O): o.update(pk=d['pk'],ek=d['ek'],par=d['par'])
        P_=[p for p in range(4) if A.mem[p]];pl=r.sample(P_,min(max(t,0),len(P_))) if not x() else r.choices(range(4),k=max(t,0));q['R']=max(len(pl),min(C,P['RS'])) if not x() else r.randint(0,C)
        if ok: pl=sorted(P_,key=lambda p:A.mem[p] not in s.all)[:t];q['cap']=r.randint(floor(q,1),q['w'])
        gs=r.sample(range(C if x() else max(min(q['R'],C),len(pl))),len(pl));q['pl']=dict(zip(gs,pl));q['seat']=[(A.mem[q['pl'][g]] or s.zk) if g in gs else None for g in range(C)]
        if x(): q['th']=q['th'][:1]*C;q['k']=q['k'][:1]*C
        if x() and s.pl: q['r']=r.choice(s.pl)['q']['r']
        if x() and s.pl: z=r.choice(s.pl)['q'];q['th']=(z['th']*4)[:C];q['k']=(z['k']*4)[:C];q['r']=z['r']      # a repeated fr: the same coins under another intent
        if x(): q['outs'][0]=dict(ow=R(),part=b'x'*P['PL'],v=q['outs'][0]['v'])
        if x(): q[r.choice(('w','cap','lm','vbal'))]+=r.choice((1,300,1000))
        if x() and q['n']%2 and S: j=q['ins'].index(S[0]);q['ins'][j]=None;q['ins'].append(S[0])
        if x(): q['outs'][0]=dict(ow=R(),part=R(),v=q['outs'][0]['v'])
        if not ok and r.random()<.1: q['k']=[bytes(32)]*C
        if x(): q['more']=1
        if x(): q['A']=r.choice(s.F)
        if not S:
            if r.random()<.7: K=Key('t',True);q['gf']=[NF(1,[K,None,None,None])]*C
            K=r.choice([k for k in s.all if k.own]);q['A']=K.own;y=dev(K,q,0)
            if y: q=y[0]['q'];s.zs(q,y[0]);s.cover(c,[release(c,*wit(c,y[0],c.t,None))],'deposit')
            return
        p=core(q);p['m']=m=mf(p['f']);p['rep']={};p['ks']={}
        for g,K in enumerate(q['seat']):
            if K and K.rev and K is not s.zk and not ok: b=q['br'] if r.random()<.85 else r.randrange(3);p['rep'][g]=(K,appr(b,m,g,K.z,q['k'][g]),0)
            elif K in s.all:
                q2=dict(q,k=[R() for _ in q['k']]) if not ok and r.random()<.1 else q;y=dev(K,q2,g)
                if not y and not ok: K=r.choice(s.all);y=dev(K,q2,g)
                if y: p['rep'][g]=(K,y[1],1);p['ks'][g]=q2['k'][g]
        lg=[v for v in p['rep'].values() if v[2]]
        for g in q['pl']:
            if g not in p['rep'] and lg and not ok: p['rep'][g]=lg[0]
        s.pl.append(p);return p
    def game(s,c,p,l,fee,fr=0,sg=None,av=()):
        q=dict(p['q'],av=av,fr=fr,zf=[G('zf',p['m'],fr,g) for g in range(len(p['G']))],k=[p['ks'].get(g,k) for g,k in enumerate(p['q']['k'])]);f,pw=wit(c,dict(p,q=q),l,fee)
        if sg is not None: f['sg']=sg
        return release(c,f,pw,{g:v[1] for g,v in p['rep'].items()})
    def prem(s,c,p,l):      # Frz's premise, clause by clause; returns what is missing
        q=p['q'];A=q['gf'][0];I=[i for i in q['ins'] if i];ms={mf(f) for _,_,f in c.forms()};m=p['m']
        if not(I and any(v[2] and v[0].H for v in p['rep'].values())): return'entry'
        if not A.free<A.t: return'file'
        for g,pl in q['pl'].items():
            K=A.mem[pl];v=p['rep'].get(g)
            if not(K and v): return'reply'
            k=p['ks'].get(g,q['k'][g]);x=dleaf(aty(branch(c.t)),dict(m=m,s=g),v[1]['rec']['stub'],0)
            if K.H and not(v[2] and v[0] is K and v[1]['rec']['gi']==g) or not K.H and not(not any(x['g']) and check(x,v[1]['body']) and v[1]['body']['ip']==pcf(k,K.vk)): return'reply'
        if not(all(where(c,ocm(i),l) for i in I) and l<=q['lm']): return'leaf'
        if any(K.H and e['m'] in ms and ocm(i) in e['cs'] for K in s.all for e in K.log for i in I): return'mined'
    def ss(s,p,fr,k): q=p['q'];D=[i for i,o in enumerate(q['ins'][:q['n']]) if not o];return[G(p['A'].hk,q['th'][i//2],p['m'],i%2,fr,t) for t in range(k) for i in D[:1]]
    def squat(s,c,p,fr):      # who knows hk, th, fr shows the host's next tries
        e=era(c.t);S=[x for x in s.ss(p,fr,40) if not c.has(e,name(ydm(x,e)))][:3];return s.deposit(c,3,ss=dict(enumerate(S)))
    def freeze(s,c,p,rl=None):      # the freezing game, beside further releases and objects X; rl: the anchor of a restore
        q=p['q'];i0=q['tp'][0];m=p['m'];br=branch(c.t);l=rl if rl is not None else r.choice((c.t,max(0,c.t-r.randrange(5)),r.randint(0,c.t)));I=[i for i in q['ins'] if i]
        if s.prem(c,p,l): return
        ct=lambda k,v=1:s.ct.update({('Frz ' if rl is None else 'Rst ')+k:int(bool(v))});ct('premise');nm=lambda f:{v for y in f['nf'] for v in y};on_={name(oy(o,f)) for o in I for f in range(10)}
        sg=r.choice([(tsg(i0,m),)*bool(i0)]*9+[(R(),)*bool(i0),(),(R(),),(b'x',),(tsg(i0,m),)*2]*(rl is None));fr=r.randrange(2);fl=floor(dict(q,l=l));fee=fl if rl is not None else r.choice((min(fl,q['cap']),q['cap'],r.randint(0,q['cap'])));D=[];tw=''
        for _ in range(r.choice((0,1,1,2,3))*(rl is None)):
            k=r.randrange(8);F=s.squat(c,p,fr) if k<2 else s.game(c,r.choice(s.pl[-6:]) if k<4 else p,c.t,None,r.randrange(3)) if k<5 else s.deposit(c,r.choice((2,3)),**({'tp':(0,0,0)} if r.random()<.1 else{}));X=F['L'];ct('X same m tried',mf(F['f'])==m)
            if nm(F['f'])&on_: continue
            if br and r.random()<.5: X=merge(nty(br,c.t),[(X,hdr(X))])
            J=items(X);r.shuffle(J);j=r.choice((0,len(J),r.randrange(len(J)+1)));z=D+[(F,J[:j],J[j:],None)]
            if not sealok(seal(J[j:]),[(k,recs(y)) for k,y in J[j:]]): continue      # X is free but for names and the tests of unsealed items
            if j and r.random()<.1: z[-1]=z[-1][:3]+(seal([]),);tw=', junk seal over items with bodies'
            if not on('pre.body') and J[j:] and J[-1][0]=='full' and r.random()<.1: y=J[-1][1];y['body']=dict(y['body'],ms=[0]+[R()]*9);tw=', full item with a head only';assert opens(y['rec'],y['head']) and tie(y['rec'],y['head'])
            D=z;ct('X same m',mf(F['f'])==m)
        if not cites(l,c.t) or q['br']!=br: return ct('guard: cite, branch')
        F=s.game(c,p,l,fee,fr,sg,{v for y in D for v in nm(y[0]['f'])});f=F['f'];U=[i for y in D for i in y[2]]+items(F['L']);r.shuffle(U);Ls=[U[i:i+P['SR']] for i in range(0,len(U),P['SR'])]
        for _ in range(20):      # the split is named: fewest lists, any sizes that fit
            cu=[0]+sorted(r.sample(range(1,len(U)),len(Ls)-1))+[len(U)];z=[U[a:b] for a,b in zip(cu,cu[1:])]
            if max(map(len,z))<=P['SR']: Ls=z;break
        if not on('pre.nonempty') and r.random()<.1: Ls=Ls+[[]];tw=', empty list'
        elif len(Ls[0])>1 and r.random()<.3*(rl is None): Ls=[Ls[0][:1],Ls[0][1:]]+Ls[1:]
        old=[(y[1],y[3]) for y in D if y[1]];b=block(old+[(z,None) for z in Ls]);b['out']=0;SK.update(f=f,old=len(old))
        try: e=post(c,b)[1]      # the guard: all rules but this form's nullifier and grinding tests, the game's own seals and the pool counter
        finally: SK.clear()
        if e:
            ct('guard: '+('caps' if e in CAPS else 'tp' if e[:3]=='tr.' or e=='date' else e))
            return rl is not None and e not in CAPS and s.hit('Restore guard '+e,'')
        a=post(c,b)[1]
        ct('guard holds');ct('h X',D);ct('h sealed',any(y[1] for y in D));ct('h object',any(k!='full' for y in D for k,_ in y[1]+y[2]));ct('h coin',i0);ct('h tr>0',f.get('tr'));ct('h t>1',q['gf'][0].t>1);ct('h split',len(Ls)>1);ct('h k=0',q['k'][0]==bytes(32));ct('h equal k',len(set(q['k']))<len(q['k']));ct('h foreign',any(not v[0].H for v in p['rep'].values()));ct('h br%d'%br)
        if f.get('notry'): s.hit('Frz tries','')
        if a: s.hit('Frz '+a+tw,'')
    def step(s):
        c=s.tip();x=r.random();A=r.choice(s.F+s.good*2)
        if c.t>20: return
        if not cites(c.t,c.t) and x<.5 or x<.02: s.post(c,block([]),'empty')
        elif x<.17: s.cover(c,[s.deposit(c,r.choice((5,7)))],'fund',hand=r.choice(list(s.hd)))
        elif x<.21:      # a stranger with vr and kd pays through change or a handle of its own making
            v=20;p=s.zs(dict(req(s.Z,branch(c.t),[],[],-v,s.coin(v),cap=8),A=A));s.cover(c,[release(c,*wit(c,p,c.t,None))],'plant',hand=A.handle())
        elif x<.62:
            p=s.hplan(c,A)
            if p: s.freeze(c,p);r.random()<.35 and s.cover(c,[s.game(c,p,c.t,None,r.randrange(2))],'spend')
        elif x<.7 and s.pl:
            p=r.choice([p for p in s.pl[-9:] if not s.prem(c,p,c.t)] or s.pl);fr=r.randrange(2)
            for _ in range(r.choice((1,2,4))): c=s.cover(c,[s.squat(c,p,fr)],'squat') or c
            s.freeze(c,p);s.freeze(c,p)
        elif x<.85 and s.pl: s.freeze(c,r.choice(s.pl[-12:]))
        elif A in s.good and A.free<A.t and(not on('pre.seeds') or sum(K in s.all for K in A.mem)>=A.t) and getattr(A,'acct',0) in OPENA:      # solo or founded
            l=r.choice((c.t,c.t,r.randint(0,c.t)));S=[o for o in s.scan(A,c) if where(c,ocm(o),l) and not any(c.has(g,name(oy(o,g))) for g in range(9))][:r.choice((1,2,5))];n=max(2,2*A.t-1,len(S))
            if on('pre.cite') and not cites(l,c.t): return
            if S and floor(dict(n=n,R=max(A.t,min((n+1)//2,P['RS']))),1)<=sum(o['v'] for o in S)<MAXV and A.t<=P['RX']:
                p=s.hplan(c,A,S,1);s.ct['Restore tests']+=1;z=s.prem(c,p,l)
                if z: s.hit('Restore '+z,'')
                else: s.freeze(c,p,l)
def one(t):
    M.clear();M.update(t[1]);s=Games(t[0])
    try:
        for _ in range(150):
            s.step()
            if s.ev: break
    except Exception:
        s.ev.add('CRASH '+traceback.format_exc()[-300:])
    return s.ev,s.ct
if __name__=='__main__':
    N=int(sys.argv[1]);a=dict(x.split('=') for x in sys.argv[2:]);P['TRY']=2*P['E']*P['RM']+9
    for k,v in a.items():
        if k[:2]=='P.': P[k[2:]]=int(v) if v.isdigit() else tuple(map(int,v.split(':')))
    p=mp.Pool(int(a.get('j',2)));s0=int(a.get('s0',0))
    for c in a.get('cut','').split(','):
        R_=p.map(one,[(s0+i,c.split('+')) for i in range(N)],1);ct=sum((x[1] for x in R_),collections.Counter());print(c or 'all rules',[x for x in sys.argv if x[:2]=='P.'],sum(bool(x[0]) for x in R_),'of',N,dict(sorted(collections.Counter(e for x in R_ for e in x[0]).items())),dict(sorted(ct.items())) if a.get('ct') else'',flush=True)
