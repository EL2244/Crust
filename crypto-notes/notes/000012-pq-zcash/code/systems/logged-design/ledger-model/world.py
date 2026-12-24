# world.py: hostile world; after each block it tests for the loss events and for the format checks
from parties import *
import collections
r=rnd;ALL=[];_rl=release
def release(*a,**k): F=_rl(*a,**k);ALL.append(F);return F
class World:
    def __init__(s,seed,forge=0,fam='',sub=''):
        reset(seed);ALL.clear();s.forge=forge and P['SG'];s.fam=fam;s.sub=sub;a=Key('a');s.zk=Key('z',True,free=True);s.m=[Key('m0'),Key('m1'),Key('m2',r.random()<.6)];s.keys=[a,Key('a2',dev=a),Key('b')]
        s.K=[File(k.nm,1,[k]) for k in s.keys];s.keys+=s.m;s.Z=File('Z',1,[s.zk]);s.Q=File('Q',2,sorted(s.m,key=lambda k:k.kd));s.Q3=File('Q3',3,sorted([s.m[0],s.zk,Key('z2',True,free=True)],key=lambda k:k.kd));s.H=s.K+[s.Q,s.Q3];s.AC=s.H+[s.Z,s.Z]
        s.hd={A.handle():A for A in s.AC};s.g=Ch();s.tips=[s.g];s.rels=[];s.objs=[];s.plans=[];s.nid=0;s.ev=set();s.ct=collections.Counter();s.pr=Pr();s.pc=s.g;s.nm={};s.no=0;s.tr=[];s.own=[];s.force=None
    def pick(s,*k): return s.sub if s.sub in k and r.random()<.7 else r.choice(k)
    def coin(s,v): s.nid+=1;COIN[s.nid]=v;return(s.nid,v,0)
    def tip(s): return r.choice(s.tips[-2:]) if r.random()<.85 else r.choice(s.tips[-7:])
    def post(s,c,b,why=''):
        if c.t>=22: return
        n,e=post(c,b)
        if n and r.random()<.05 and c.hdr()!=n.hdr() and post(c,dict(b,hdr=c.hdr()))[0]: s.hit('Hdr','')
        s.ct[why+(' ok' if n else ' no')]+=1;s.tr.append((c.t,why,e));s.prune(c,b,n)
        if n: s.tips.append(n);s.examine(n)
        return n
    def hit(s,e,w): s.ev.add(e);s.tr.append(('EVENT',e,w))
    def prune(s,c,b,n):
        k=0;a=s.pc
        while a.t>c.t or c.anc[a.t] is not a: a=a.par;k+=1
        if not s.pr.can(k): return
        for _ in range(k): s.pr.pop()
        for x in c.anc[a.t+1:]:
            if not s.pr.push(x.blk): s.hit('Prn','path');s.pr.can=lambda k:0;return
        s.pc=c;v=s.pr.push(b);s.ct['pruned verdicts']+=1;s.ct['undo']+=k>0
        if v!=bool(n) or n and hdf(s.pr.A[n.t],n.t)!=n.hdr(): s.hit('Prn','verdict');s.pr.can=lambda k:0
        if n: s.pc=n
    # ---- tests
    def names(s):
        for k,o in list(OPEN.items())[s.no:]:
            o['c']=ocm(o);o['y']=[oy(o,f,o['c']) for f in range(8)];o['nf']=[name(y) for y in o['y']]
            for f,v in enumerate(o['nf']): s.nm.setdefault(v,[]).append(k)
        s.no=len(OPEN)
    def short(s,c):      # two clear calls under one name
        d={};ys=[y for o in OPEN.values() for y in o['y']]+[g['B'] for k in s.keys for e in k.log for g in e['G']]+s.own
        for b in c.anc:
            for x,hd in b.o['heads']: ys+=[y for q in hd['pt']['y'] for y in q]+[hd['pt']['B'],hd['pt']['B2']]
        sh={v for _,_,f in c.forms() for q in f['nf']+(f['a'],) for v in q}|{name(y) for y in s.own};return any(d.setdefault(name(y),y)!=y and name(y) in sh for y in ys)
    def forged(s,b,f,i,o,A):      # variant SG: the forgery test of the reduction, on heads only
        m=mf(f);H={x['gi']:y['pt'] for x,y in b.o['heads'] if mf(x['x']['f'])==m};pt=H.get(i//2)
        if pt: k=wrf(pt['wr'][i%2],kxf(o['nk'],o['rcm'],o['c']),o['bl'],pt['nu'],i%2);return any(not K.rev and all(e['m']!=m for e in K.log) and ver(K.vk,m,X(y['ct'],h('st',k,y['nu'],256))) for y in H.values() for K in A.mem)
    moved=lambda s,A,m,i,c:sum(K.rev or any(e['m']==m and e['cs'][i:i+1]==[c] for e in K.log) for K in A.mem)>=A.t
    def examine(s,c):
        for A in s.AC: A.scan(c)
        s.names();ev=[];lv={};B=c.blk
        for b in c.anc[1:]:
            for x in b.o['out']: lv.setdefault(x[:62],[]).append(era(b.t-1))
        live=lambda o:o['c'] in lv and all(not c.has(f,o['nf'][f]) for f in range(lv[o['c']][0],8))
        if sum(o['v'] for o in OPEN.values() if live(o))>c.pool-sum(v for b in c.anc[1:][-P['MAT']:] for _,v,_ in b.blk['mints']): ev.append('Sup')
        if any(len(v)>1 for v in lv.values()): ev.append('Dbl cm')
        F=list(c.forms());ms=[mf(f) for _,_,f in F]
        if len(set(ms))<len(ms): ev.append('Dbl m')
        seen={};kd={A.kd:A for A in s.H};byc=collections.defaultdict(list);got=lambda A,x:any(ocm(o)==x for o in A.scan(c));gone=set()
        for k,o in OPEN.items(): byc[o['c']].append(k)
        for(b,k,f),m in zip(F,ms):
            sh=[{o for v in q for o in s.nm.get(v,())} for q in f['nf']]
            for i,S in enumerate(sh):
                for o in S:
                    if seen.setdefault(o,(b,k,i))!=(b,k,i): ev.append('Dbl slot')
                    A=kd.get(o[0]);o=OPEN[o]
                    if s.forge and A and s.forged(b,f,i,o,A): s.ct['Forge read']+=b is c;gone.add(o['c']);continue
                    if b is c and A and not got(A,f['cm0']): ev.append('Chg')
                    if b is c and A and not s.moved(A,m,i,o['c']): ev.append('Thf')
            for K,e in[(K,e) for K in s.keys for e in K.log if e['m']==m]:
                q=e['q'];gone|=set()if K.rev else set(e['cs'])
                if any(live(OPEN[o]) for x in e['cs'] for o in byc[x]): ev.append('Dev live')
                if b is not c: continue
                if any(f[k]!=e['f'][k] for k in SIGNED) or f['fee']>q['cap'] or any(f['l']>g['lm'] for g in e['G']) or f['cm0']!=cmf(e['ow'][0],alf(f,0),0,q['w']-f['fee']): ev.append('Dev');continue
                if any(set(byc[x])!=S for x,S in zip(e['cs'],sh)): ev.append('Dev slot')
                if not got(e['A'],f['cm0']): ev.append('Lost chg')
                for j,o in enumerate(q['outs']):
                    if any('pk' in o and(A.ad(u)['pk'],A.ad(u)['ek'])==(o['pk'],o['ek']) and not got(A,f['cm'][j]) for A in s.AC for u in US): ev.append('Lost out')
                if sum(max(OPEN[o]['v'] for o in S) for S in sh if S)!=sum(o['v'] for o in q['outs'] if 'pk' in o)+q['w']+q['vbal'] or K not in e['A'].mem: ev.append('Scr')
        for i,(o,v,q) in enumerate(c.mints(c.t-1-P['MAT'])):
            if(o,q) in s.hd and not got(s.hd[(o,q)],cmf(o,*alm(c.t-1-P['MAT'],i),v)): ev.append('Lost mint')
        ids=set(c.par.ids)
        for f,_,_ in B['fs']:
            if f['exp'] and c.t-1>f['exp'] or f['br']!=branch(c.t-1): ev.append('Time')
            if f['tp'][1]+f['vbal']!=f['tp'][3] or f['tp'][1] and not f['tp'][0] or f['tp'][0] and(f['tp'][0] in ids or(f['tp'][0],mf(f)) not in TSIG): ev.append('Tr')
            ids.add(f['tp'][0])
        nr=sum(ng(f) for f,_,_ in B['fs']);cx=c.o['cx']
        if B['out']+sum(max(v,0) for _,v,_ in B['mints'])>P['SUB']+c.o['fees']-sum(floor(f) for f,_,_ in B['fs'])-P['FL']*max(0,len(B['mints'])-1) or any(0<f['fee']<floor(f) for f,_,_ in B['fs']): ev.append('Issue')
        def go(oc,d):
            if oc[0]=='L': return P['W0']
            hd=BUILT.get(tuple(B['roots'][i]+(j,) for i,j in oc[3]),oc[2]);S=sum(max(z,0) for z in hd['pi'])
            for i,sl in enumerate(oc[5]):
                if sl[0]=='V' and hd['pi'][i]<go(sl[1],d+1): ev.append('Wt')
            if S>P['SC'] or d>P['HB']: ev.append('Wt')
            if oc[1][1]!=branch(c.t-1) or not branch(c.t-1): ev.append('Prof')
            return wup(S)
        for oc in B['log']: go(oc,1)
        if any(not min(ng(f),P['RS'])<=f['R']<=P['RX'] for f,_,_ in B['fs']): ev.append('Prof')
        if len(cx['nodes'])>nr+3*(nr>0) or len(B['roots'])>3*len(cx['nodes']) or len(set(B['roots']))<len(B['roots']) or len(B['seals'])>min(2*nr,P['LISTS']) or any(d>P['DK'] for _,d in B['roots']) or any(len(pby(q))>=P['PL'] for f,_,_ in B['fs'] for q in f['parts']) or nr>P['GR'] or any(len(x['items'])>P['SR'] for x in B['seals']) or len(B['log'])>P['TP'] or len(cx['lv'])>nr or any(not a for a,_ in cx['lv']) or sum(len(x['items']) for x in B['seals'])>nr+len(B['log']): ev.append('Bloat')
        if not branch(c.t-1):
            for x,b in c.o['heads']:
                w=ORC[b['o']] if 'o' in b else 0
                if not w or b['pt'].get('ew')!=ewf(w,b['pt'].get('nu')): ev.append('Key')
        if r.random()<.35 or s.fam=='frz' or s.force: ev+=s.frz(c,set(ms),lv,gone)
        if ev and P['NMB']<99 and s.short(c): s.ct['Short']+=1;s.dead=1;ev=[]
        for e in ev: s.hit(e,c.t)
    def frz(s,c,ms,lv,gone):
        fo,s.force=s.force,None;A=fo['A'] if fo and fo['A'] in s.H else r.choice(s.H);br=branch(c.t);ok=lambda p:p['q']['gf'][0] is not s.Z      # not a plan of the adversary's own account
        if not cites(c.t,c.t) or ix(c.t,br)>P['KS'][-1]: return[]
        old=[p for p in s.plans if p['A'] is A and p['f']['br']==br and p['q']['lm']>=c.t and p['q']['cap']>=floor(dict(p['f'],l=c.t)) and(not p['f']['exp'] or p['f']['exp']>=c.t) and p['m'] not in ms and p['f']['tp'][0] not in c.ids
          and all(x==Z or x in lv and x not in gone for x in p['cs']) and len({x for x in p['cs'] if x!=Z})==sum(x!=Z for x in p['cs']) and p['f']['tp'][1]+p['f']['vbal']>=0 and ok(p)]
        if any(p is fo for p in old): p=fo
        elif old and r.random()<.6: p=r.choice(old)
        else:
            S={ocm(o):o for o in A.scan(c) if ocm(o) not in gone};S=r.sample(list(S.values()),min(len(S),r.choice((1,2,3,7))))
            q=req(A,br,S,[],cap=99)
            if not S or not floor(dict(q,l=c.t),1)<=q['w']<MAXV: return[]
            p=s.ask(q);s.ct['Restore']+=1
            if not p: return['Frz refuse']
        f,pw=wit(c,p,c.t,None);s.own+=[y for pt,w,_ in pw for q in pt['y'] for y in q];D=s.deposit(c,2)['L'];D=merge(nty(br,c.t),[(D,hdr(D))]) if br else D;D=[(items(D),None)]*(r.random()<.4);D=D if post(c,block(D))[0] else[];n,e=post(c,block(D+[(items(release(c,f,pw)['L']),None)]));s.ct['Frz tests']+=1
        return[] if n or e in('v.room','v.tops','v.groups','v.time','v.recs','v.end','v.eras') else['Frz '+e]
    # ---- honest and half-honest moves
    def ask(s,q):
        p=None
        for g,K in q.get('ask') or enumerate(q['seat']):
            if K:
                p=K.approve(q,g)
                if not p: return
        if g is None: s.zs(q,p)
        p=dict(p,m=mf(p['f']));s.plans.append(p)
        if q['tp'][0]: TSIG.add((q['tp'][0],p['m']))
        return p
    def throw(s,q): K=Key('t',True);q['gf']=[File('t',1,[K])]*len(q['gf']);q['seat']=[K]+q['seat'][1:];q['ask']=[(None,q['A'].mem[0])]
    def zs(s,q,p=None,fg=0):      # all that the adversary can sign
        p=p or core(q)
        for g,K in enumerate(q['seat']):
            if K and(K.rev or K.leak or fg): K.reply(p,g)
        if q['tp'][0] and not q.get('htp'): TSIG.add((q['tp'][0],mf(p['f'])))
        return p
    def to(s,A=None): return(A or r.choice(s.AC)).ad(r.choice(US))
    def lf(s,c,p): return r.choice((c.t,c.t,max(0,c.t-r.randrange(rule(branch(c.t))[1])))),r.choice((p['q']['cap'],None))
    def deposit(s,c,n=None,A=None,ss={},**kw):
        n=n or r.choice((2,3,4,5));O=[(s.to(A),r.choice((0,3,15,15,15,29))) for _ in range(n-1)];v=sum(x for _,x in O)+9
        p=s.zs(dict(req(s.Z,branch(c.t),[],O,-v,s.coin(v),cap=8,n=n),**kw));return release(c,*wit(c,p,*s.lf(c,p),ss=ss))
    def notes(s,A,c,live=1): f=lambda o:any(c.has(g,name(oy(o,g))) for g in range(8));return[o for o in A.scan(c) if f(o)!=live]
    def plan(s,c,A=None,host=0,near=0,big=0):
        A=A or r.choice(s.H+[s.Z,s.Z]);S=s.notes(A,c)
        S=r.sample(S,min(len(S),r.choice((1,1,2,2,3,4))));tot=sum(o['v'] for o in S);tp=(0,0,r.randrange(2));vb=r.choice((0,0,1))
        O=[(s.to(),r.choice((0,1,5))) for _ in range(r.choice((0,1,1,2,3)))]
        if tot<sum(v for _,v in O)+vb+7 or r.random()<.1: vb=-29;tp=s.coin(29)
        who=r.sample(A.mem,A.t);q=req(A,branch(c.t),S,O,vb,tp,cap=r.choice((4,6,9)),lm=r.choice((c.t,c.t+1,99,99)) if not near else c.t-1,exp=r.choice((0,0,c.t+1)),who=who,n=5 if big else None);q['htp']=A is not s.Z;q['par']=r.randrange(2)
        if not S and A.t==1: s.throw(q)
        if r.random()<.3: h_=q['seat'][:q['R']];r.shuffle(h_);q['seat'][:q['R']]=h_
        if host:      # a hostile host asks the device for more
            k=s.pick('ow0','part0','part1','cs','fill','cap','rng','bal','late','lmg','file','own','two','seat','R','st','throw','dist','floor','prove','par','len','din','lm','vb');o=q['outs'][0]
            if k=='ow0': q['ow0']=owf(R(),s.Z.ad(1)['pk'])
            elif k in('part0','part1'): q[k]=(R(),5)
            elif k=='cs':
                for i in q['ins']:
                    if i: q['cs']=[ocm(x) if x else Z for x in q['ins']]+[Z];q['real']=list(q['ins']);q['ins']=[x and dict(x,v=x['v']+(x is i)) for x in q['ins']];q['w']+=1;break
            elif k=='fill': q['outs'][0]=dict(ow=owf(R(),s.Z.ad(1)['pk']),part=(R(),R()),v=o['v']+1);q['w']-=1;q['cap']=min(q['cap'],q['w'])
            elif k=='cap': q['cap']=q['w']+3
            elif k=='rng': q['outs'][0]=dict(s.to(),v=-2);q['w']+=o['v']+2
            elif k=='bal': q['w']+=1
            elif k=='late': q['late']=1
            elif k=='lmg': q['lmg']=0
            elif k=='file': q['A']=s.Z
            elif k=='own' and 'ask' not in q: q['seat']=[s.keys[2]]+[None]*(len(q['gf'])-1);q['A']=s.K[2];q['gf']=[s.K[2]]*len(q['gf'])
            elif k=='two' and len(q['gf'])>1: q['gf'][-1]=s.K[2]
            elif k=='seat' and None in q['seat'] and 'ask' not in q: q['ask']=[(q['seat'].index(None) if K is who[0] else g,K) for g,K in enumerate(q['seat'])]
            elif k=='R': q['R']=r.choice((1,len(q['gf'])))
            elif k=='st': q['st']={0:(0,3)}
            elif k=='dist' and 'ask' not in q: q['seat']=[x and who[0] for x in q['seat']]
            elif k=='din' and S and None in q['ins']: q['ins'][q['ins'].index(None)]=S[0];q['w']+=S[0]['v']
            elif k=='lm': q['lm']=LMX
            elif k=='vb' and not S: q.update(vbal=q['vbal']-250,tp=s.coin(300));q['outs'][0]=dict(s.to(),v=o['v']+250)
            elif k=='par': q['par']=2
            elif k=='len' and not o['v']: q['outs'][0]=dict(o,ow=R(),part=b'x'*P['PL']);q['outs'][0].pop('pk',0)
            elif k=='floor': q['cap']=1
            elif k=='prove' and not S: q.update(gf=[A]*len(q['gf']),seat=who+q['seat'][len(who):],ask=None)
            elif k=='throw' and A.t==1: s.throw(q)
        return s.ask(q)
    def prove(s,c,p): l,fee=s.lf(c,p);x=release(c,*wit(c,p,max(0,min(l,p['q']['lm'])),fee));s.rels.append(x);return x
    def mergers(s,c):
        br=branch(c.t) or 1;T=[x for x in[y for F in s.rels[-4:] for y in F['L']]+s.objs[-5:] if adm(nty(br,c.t),(x['rec']['ty'],)) and cont(recs(x),bods(x),'n')];J=[]
        for _ in range(r.choice((1,2,4))):
            k=fill(r.sample(T,min(len(T),r.choice((1,2,2,3,4)))));r.shuffle(k);hd=hdr(k)
            if any(k) and sum(hd['pi'])<=P['SC']: J.append((k,hd))
        if J: s.objs+=merge(nty(br,c.t),J)
        if T and r.random()<.2 and wt(recs(T[-1]))<=P['SC']: s.objs+=merge(nty(br,c.t,1),[(T[-1:],hdr(T[-1:],cb=1))])
    def split(s,I):      # items over one or two seals, heads and tops apart
        k=r.randrange(len(I)+1) if r.random()<.4 else 0;I=r.sample(I,len(I));return[(z,None) for z in(I[:k],I[k:]) if z]
    def mine(s,c):      # an honest miner: takes what passes, cuts what is dead or overlaps; its block must be valid
        br=branch(c.t);room=P['RM']-1-len(c.mints(c.t-P['MAT']));used=set();Fs={};done=set();nm=set()
        for F in r.sample(s.rels[-6:],len(s.rels[-6:])):
            f=F['f'];w={v for q in f['nf'] for v in q}|{f['tp'][0] or f['a'],f['a']}
            if not w&used and f['n']<=room and post(c,block([(items(F['L']),None)]))[0]: used|=w;room-=f['n'];Fs[id(F)]=F
        def trim(x,d=1):
            if x['k']=='L':
                if id(x['F']) in Fs and(id(x['F']),x['ref']) not in done and rid(x['rec']) not in done: done.add((id(x['F']),x['ref']));return x
                return
            if x['rec']['q1'] in nm or d>P['HB']: return
            nm.add(x['rec']['q1']);sl=[y and trim(y,d+1) for y in x['sl']]
            if any(sl): s.ct['cuts']+=sum(bool(a) and not b for a,b in zip(x['sl'],sl));return dict(x,sl=sl)
        top=[y for y in(trim(x) for x in s.objs[:-7:-1] if x['rec']['ty'][1]==br) if y];top+=[y for F in Fs.values() for y in F['L'] if(id(F),y['ref']) not in done]
        n=s.post(c,block(s.split(items(top)),hand=r.random()<.8 and r.choice(list(s.hd))),'mine')
        if not n and c.t<22 and s.tr[-1][2] not in('v.fees','v.nodes','v.tops','v.groups','v.time','v.recs','v.end','v.eras'): s.hit('Live',s.tr[-1][2])
        if n: s.ct['forms']+=len(n.blk['fs']);s.ct['nodes']+=len(n.o['cx']['nodes']);s.ct['deep']+=any(u>1 for _,u in n.o['cx']['lv']);s.ct['mints']+=len(n.blk['mints']);s.ct['shared roots']+=len(n.blk['roots'])<3*len(n.o['cx']['nodes'])
    def passes(s,c,T):      # all rules but caps and burns
        k={'v.room','v.lists','v.nodes','v.tops','v.groups','v.time','v.recs','v.fees','v.mn'}-M;M.update(k);n=post(c,block([(items(T),None)]))[0];M.difference_update(k);return n
    def ops(s,c):      # objects stay valid under a join, b merge, c cut, d seal
        br=branch(c.t);Fs=[F for F in s.rels[-5:]+[s.deposit(c) for _ in range(3)] if s.passes(c,F['L'])];O=[list(F['L']) for F in Fs];fo=lambda T:{id(y['F']):y['F'] for x in T for y in leaves(x)}
        nodes=lambda x:[] if x['k']=='L' else[x['rec']['q1']]+[z for y in x['sl'] if y for z in nodes(y)]
        def cut(x,bad):
            if x['k']=='L': return None if id(x['F']) in bad else x
            sl=[y and cut(y,bad) for y in x['sl']];return dict(x,sl=sl) if any(sl) else None
        for _ in range(9 if br and O else 0):
            k=r.choice('aabbbcd');T=r.choice(O[-4:]);U=None
            if k=='a':
                V=r.choice(O)
                if not set(fo(T))&set(fo(V)) and s.passes(c,[y for F in fo(T+V).values() for y in F['L']]) and not{z for x in T for z in nodes(x)}&{z for x in V for z in nodes(x)}: U=T+V
            elif k=='b':
                cb=r.choice((1,4,4));K=r.sample(T,min(len(T),r.randint(1,cb)));hd=hdr(K,cb=cb);ty=nty(br,c.t,cb)
                if sum(hd['pi'])<=P['SC'] and max(map(depth,K))<P['HB'] and all(adm(ty,y) for y in hd['tys']): U=merge(ty,[(K,hd)],dep=0)+[x for x in T if all(x is not y for y in K)]
            elif k=='c':
                if r.random()<.4:      # a later tip, where a rival took a form
                    n=s.cover(c,[r.choice(Fs)],'rival') if r.random()<.5 else r.choice(s.tips[-6:])
                    if not n or branch(n.t)!=br: return
                    c=n;O=[]
                bad={i for i,F in fo(T).items() if r.random()<.3 or not s.passes(c,F['L'])};U=[y for y in(cut(x,bad) for x in T) if y]
                if not U: return
            elif post(c,block(s.split(items(T))))[1] not in(None,'v.room','v.nodes','v.tops','v.groups','v.time','v.recs','v.fees'): s.hit('Ops','d')
            s.ct['ops '+k]+=bool(U) or k=='d'
            if U:
                O.append(U)
                if not s.passes(c,U): return s.hit('Ops',k)
    def joiner(s,c):      # cores of all blocks, one new cover over all of them; a false form rides in one block
        k={'v.lists','v.nodes','v.tops','v.groups','v.time','v.recs','v.nty','tr.auth','v.nodeM'}-M;R_={id(F['f']):F for F in ALL};B=[x.blk for x in c.anc[1:]];bad=r.choice(('','','plain','omit','bare','junk'))
        if bad: f,pw=s.mint(c);F=release(c,f,pw);R_[id(f)]=F;B.append(dict(block([]),fs=[(f,F['st'],F['ast'])]))
        T=[y for b in B for f,st,_ in b['fs'] for y in R_[id(f)]['L']];x=T[-1];T=T[:-1] if bad in('omit','bare','junk') else T;r.shuffle(T);I=[]
        for ty in{y['rec']['ty'] for y in T}:
            U=[y for y in T if y['rec']['ty']==ty]
            while U: K,U=U[:3],U[3:];I+=items(merge(('N',)+ty[1:]+(4,),[(K,hdr(K))]) if ty[1] and r.random()<.6 else K)
        if bad=='bare': I.append(('head',x))
        if bad=='junk': N=merge(nty(branch(c.t),c.t),[([None],hdr([x]))])[0];N['sl'][0]=x;I+=items([N])
        cv=block([(I,None)],[x]);J=dict(X={},ix={id(f):i for i,(f,_,_) in enumerate(cv['fs'])});M.update(k);n=s.g
        for i,b in enumerate(B): n=n and post(n,dict(b,join=J,**({q:cv[q] for q in('log','roots','seals')} if i==len(B)-1 else dict(log=[],roots=[],seals=[]))))[0]
        M.difference_update(k);s.ct['joiner '+bad+(' ok' if n else' no')]+=1
        if bool(n)==bool(bad): s.hit('Join',bad)
    def unite(s,c):      # two passing cuts of one top, from a merger who may repeat contents, nodes or rivals
        br=branch(c.t)
        if not br: return
        Zn=[o for o in s.notes(s.Z,c) if o['v']>6][:1];F=[s.deposit(c,2) for _ in range(3)]+[release(c,*s.zspend(c,Zn)) for _ in range(2*len(Zn))];L_=[x['L'][0] for x in F];mk=lambda K:merge(nty(br,c.t),[(K,hdr(K))])[0]
        A=[mk(r.sample(L_,2)) for _ in range(2)];T=mk(r.choices(A,k=2)+r.sample(L_,1))
        def cut(x):
            if x['k']=='L': return x if r.random()<.5 else None
            sl=[y and cut(y) for y in x['sl']];return dict(x,sl=sl) if any(sl) else None
        un=lambda a,b:a or b if not(a and b) or a['k']=='L' else dict(a,sl=[un(x,y) for x,y in zip(a['sl'],b['sl'])])
        a,b=cut(T),cut(T)
        if a and b and s.passes(c,[a]) and s.passes(c,[b]):
            u=un(a,b);j=s.passes(c,list({id(y):y for y in leaves(u)}.values()));s.ct['unite '+('ok' if s.passes(c,[u]) else post(c,block([(items([u]),None)]))[1])+' joint'*bool(j)]+=1
    def cover(s,c,xs,why,**kw):      # honest cover of given releases or tops
        br=branch(c.t);xs=[y for x in xs for y in x.get('L',[x])];r.shuffle(xs)
        for _ in range(r.choice((0,0,1,2)) if br else 0):
            j=r.choice((1,2,3));xs=merge(nty(br,c.t),[(xs[:j],hdr(xs[:j]))])+xs[j:]
        return s.post(c,block(s.split(items(xs)),**kw),why)
    # ---- false payments
    def mint(s,c,n=2,**kw): return wit(c,s.zs(dict(req(s.Z,branch(c.t),[],[(s.to(s.Z),50)],w=7,n=n),**kw)),c.t,None)
    def fake(s,f,pw,d):      # other names than the ports give
        n=[list(q) for q in f['nf']];o=[]
        for g,(pt,w,ip) in enumerate(pw):
            y=[list(q) for q in pt['y']]
            for i in(0,1):
                for k in d:
                    if 2*g+i<f['n'] and k<len(n[0]): y[i][k]=R();n[2*g+i][k]=name(y[i][k])
            o.append((dict(pt,y=tuple(map(tuple,y))),w,ip))
        return dict(f,nf=tuple(map(tuple,n))),o
    def zspend(s,c,S,l=None,how=None,n=None,**kw): return wit(c,s.zs(dict(req(s.Z,branch(c.t),S,[],cap=7,n=n),**kw)),c.t if l is None else l,None,how)
    def a_mint(s,c):
        k=s.pick('bal','vout','dv','cap','path','cmv','cj','c0','fee','tr','vb','sm','sm','w','n','big','capg','feehi');Zn=[o for o in s.notes(s.Z,c) if o['v']>6];br=branch(c.t);Z_=s.Z;t=s.to(Z_)
        if k=='bal': f,pw=s.mint(c,r.choice((2,3,4)))
        elif k=='sm':
            f,pw=s.mint(c,r.choice((2,3,4)),sm0=0);pt,w,_=pw[0];w['sm2']=0
            if r.random()<.5: pt['B2']=Bf(w['th2'],0,w['st2'],w['D2'],f['n'],ng(f)-1)
        elif k in('vout','capg'): q=req(Z_,br,[],[],w=7,n=4);q['outs'][0]=dict(t,v=50);q['outs'][1+(k=='vout')]=dict(t,v=-57);f,pw=wit(c,s.zs(q),c.t,None)
        elif k=='dv': q=req(Z_,br,[],[(t,50)],w=7);p=s.zs(q);q['ins'][0]=dict(re=0,v=57);f,pw=wit(c,p,c.t,None)
        elif k=='cap': f,pw=s.mint(c,w=-50,cap=7)
        elif k=='w': f,pw=wit(c,s.zs(req(Z_,br,[],[],w=MOD,cap=9)),c.t,9)
        elif k=='feehi': f,pw=wit(c,s.zs(req(Z_,br,[],[],w=MOD,cap=MOD)),c.t,MOD-9)
        elif k=='n': f,pw=wit(c,s.zs(req(Z_,br,[],[(t,255)]*8,w=8,cap=8)),c.t,None)
        elif k=='big': q=req(Z_,br,[],[(t,MOD)],-9,s.coin(9),w=9);f,pw=wit(c,s.zs(q),c.t,None)
        elif k=='path': f,pw=s.zspend(c,[Z_.note(1,R(),50,5,1)]);[i.update(path=((0,0),)*(P['DI']+P['DT']),b=era(c.t)) for i in pw[0][1]['in']];f['A2']=([climb('node',leaf(i['c'],i['b']),i['path']) for i in pw[0][1]['in'] if i['re']][0],)+c.anchor(c.t)[1:]
        elif k=='cmv' and Zn: o=r.choice(Zn);f,pw=s.zspend(c,[dict(o,v=o['v']+40)])
        elif k in('cj','c0') and Zn:
            q=req(Z_,br,[r.choice(Zn)],[],cap=7,n=4);p=core(q);i=r.randrange(1,4) if k=='cj' else 0;o=reg(Z_.note(1,R(),50,alf(p['f'],i//2),i%2))
            if i: p['f']['cm']=p['f']['cm'][:i-1]+(ocm(o),)+p['f']['cm'][i:]
            f,pw=wit(c,s.zs(q,p=p),c.t,None)
            if not i: f['cm0']=ocm(o)
        elif k=='fee':
            p=s.zs(req(Z_,br,[],[],w=0,cap=0));c=s.cover(c,[release(c,*wit(c,p,c.t,0))],k)
            if not c: return
            f,pw=wit(c,p,c.t,0,ss={0:R(),1:R()})
        elif k=='tr': q=req(Z_,br,[],[],-9,r.choice(((0,0,0),s.coin(1),(r.choice(list(c.ids) or[1]),9,0),s.coin(9))));q['htp']=r.random()<.3;q['more']=r.choice((0,0,1));f,pw=wit(c,s.zs(q),c.t,None)
        elif k=='vb': f,pw=wit(c,s.zs(req(Z_,br,[],[],MOD-7,w=7)),c.t,None)
        else: return
        s.cover(c,[release(c,f,pw)],'mint '+k)
    def a_dbl(s,c):
        k=s.pick('plain','plain','lo','hi','pad','fake','b','fo','ty','old','nk','t','r','two','same','twin','ow','ow2','off','grp','seam','edge');S=[o for o in s.notes(s.Z,c,0 if k in('plain','lo','hi','pad','fake','b','fo','ty','old','edge') else 1) if o['v']>6];l=s.lf(c,dict(q=dict(cap=7)))[0];br=branch(c.t)
        if k in('ow','ow2'):
            o=dict(ow=R(),part=(R(),R()),v=0);x=[s.deposit(c,4,outs=[o,o,o],vbal=-9)] if k=='ow' else[s.deposit(c,2,outs=[o],vbal=-9) for _ in(0,1)];return s.cover(c,x,'dbl '+k)
        if k=='twin': q=req(s.Z,br,[],[],-9,s.coin(9));return s.cover(c,[release(c,*wit(c,s.zs(dict(q,tp=tp)),c.t,None,ss={0:R(),1:R()})) for tp in(q['tp'],r.choice((q['tp'],s.coin(9))))],'dbl twin')
        if not S: return
        o=dict(r.choice(S[-4:]) if r.random()<.5 else r.choice(S))
        if k=='grp':
            if len(S)<2: return
            q=[req(s.Z,br,[x],[],cap=7,n=4) for x in r.sample(S,2)];q[1]['th'][1]=q[0]['th'][1];[x.update(ins=[y for y in x['ins'] if y]+[None]*3) for x in q];q[1]['outs']=q[0]['outs'];return s.cover(c,[release(c,*wit(c,s.zs(x),c.t,None)) for x in q],'dbl grp')
        if k=='off': q=req(s.Z,br,[o],[],cap=7,n=3);q['ins']=[None]*3+[o];return s.cover(c,[release(c,*wit(c,s.zs(q),c.t,None))],'dbl off')
        if k=='b': o['b']=ix(l,br)
        if k=='fo': o['fo']=r.randrange(max(1,ix(l,br)))
        if k=='nk': o['nk']=R()
        if k=='old': l=r.randrange(c.t+1)
        if k=='edge':      # the last height that reads F_e, after the deepest undo
            e=max(g for g in range(8) if c.has(g,name(oy(o,g))));c=s.pc if s.pc.t<=keepF(e)-1 and s.pc.has(e,name(oy(o,e))) else None
            while c and c.t<keepF(e)-1: c=s.post(c,block([]),'idle')
            d=c
            for _ in range(P['DEL']): d=d and s.post(d,block([]),'idle')
            if not d: return
            l=c.t-rule(branch(c.t))[1]+1
        if k=='two': return s.cover(c,[release(c,*s.zspend(c,[o],l)) for _ in(0,1)],'dbl two')
        if k=='seam':      # spend past the seam on an old anchor, then again
            l=max(0,c.t-rule(branch(c.t))[1]+1);c=s.cover(c,[release(c,*s.zspend(c,[o],l))],'seam')
            for _ in range(r.randrange(3)): c=c and s.post(c,block([]),'idle')
            if not c: return
            l=r.choice((c.t,max(0,c.t-rule(branch(c.t))[1]+1)))
        q=dict(ins=[o,None,o]) if k=='same' and r.random()<.5 else{}
        f,pw=s.zspend(c,[o,o] if k=='same' else[o],l,k,n=3 if q else None,**q)
        if k=='ty': f['ty']=('L',br,r.choice((0,1,3)))
        if k in'tr': f,p2=s.fake(f,pw,r.choice(((0,),(1,),(0,1))));pw=p2 if k=='r' else pw
        s.cover(c,[release(c,f,pw)],'dbl '+k)
    def a_thf(s,c):
        A=r.choice(s.H+[s.Q,s.Q3]);S=[o for o in s.notes(A,c) if o['v']>6]
        if not S: return
        o=r.choice(S);br=branch(c.t);k=s.pick(*(('sig','kd','cm','dm','po','name','pc','row','phi','lone','sap','link','off','late','r0','end','ipA','ipL','nmap','lie') if A in s.K else('sig','same','t','out','one','end','acc','rem','lie','skip','late','again')))
        rv=[K for K in A.mem if K.rev];un=[K for K in A.mem if not K.rev];zk=s.zk
        if k in('kd','cm'):
            o=dict(o,A=s.Z)
            if k=='cm': o=dict(s.Z.note(1,R(),o['v'],5,1),c=ocm(o))
            q=req(s.Z,br,[o],[],cap=7)
            if k=='cm': q['cs']=[x['c'] if x else Z for x in q['ins']]
            f,pw=wit(c,s.zs(q),c.t,None)
        elif k=='dm': q=req(s.Z,br,[],[],-9,s.coin(9));p=s.zs(q);q['ins'][0]=dict(re=0,v=0,s=kxf(o['nk'],o['rcm'],ocm(o)),c=ocm(o));f,pw=wit(c,p,c.t,None)
        elif k=='name':      # toy width: a dummy whose name is the victim's
            if P['NMB']>18 or not br: return
            e=ix(c.t,br);v=name(oy(o,e));x=R()
            while name(ydm(x,e))!=v: x=R()
            f,pw=wit(c,s.zs(req(s.Z,br,[],[],-9,s.coin(9))),c.t,None,ss={0:x})
        elif k=='po': f,pw=wit(c,s.zs(dict(req(s.Z,br,[dict(o,A=s.Z)],[],cap=7),kd=A.kd)),c.t,None)
        else:
            q=req(A,br,[o],[],cap=7,n=r.choice((2,4,6)) if k in('sig','pc','row','phi','lone','sap','ipA','ipL','nmap','r0','end','off') else 6);q['A']=s.Z;cg=len(q['gf']);K=A.mem[0];t=A.t;fx={};T=2**t-1;a=(rv+un)[0]
            if A not in s.K:      # t - 1 places at most
                w=(rv+un)[:t]
                if k=='one' or not rv: q['A']=A;q['seat']=(w+[None]*3)[:3];[x.approve(q,g) for g,x in enumerate(w[:t-1])]
                e=1<<A.mem.index(a)
                if k in('same','acc','lie','again'): q['seat']=([a]*t+[None])[:3]
                if k=='acc': q['st']={g:(0,T>>g+1) for g in range(3)}
                if k=='lie': fx={g:(0,T>>g) for g in(1,2)};q['st']={g:(e*(g<t),T>>g+1) for g in range(3)}
                if k=='again': q['seat']=[a,None,a];q['st']={1:(0,T>>t-1)};q['R']=3
                if k in('t','end','rem','skip'): q['seat']=[a,None,None]
                if k=='t': q['tb']=1
                if k=='rem': q['st']={0:(e,0)}
                if k=='skip': j=r.randrange(2);q['st']={1:(e,0)};fx={1:(e,0)} if j else{}
                if k=='out': q['seat']=([zk,a,File('x',1,[Key('y',True,free=True)]).mem[0]])[:t]+[None]*(3-t);q['pl']={0:0,1:1,2:2}
                if k=='late': q['seat']=(rv[:t-1]+[None,None])[:2]+un[:1];q['R']=2
            elif k=='late': q['seat']=[None,None,K]
            elif k=='pc': q['ip']={0:pcf(q['k'][0],zk.vk)}
            elif k=='link': q.update(ins=[None]*4+[o,None],gf=[s.Z,s.Z,A],seat=[zk,None,None])
            elif k=='lie': q['seat']=[None]*cg;fx={0:(0,0)}
            elif k in('off','r0'): q.update(seat=[None]*cg,st={0:(0,0)})
            elif k=='end': q['seat']=[None]*cg
            e=[e for e in K.log if e['f']['br']==br and K in e['q']['seat']]
            if k in('row','sap','nmap'):
                if not e: return
                e=r.choice(e);g0=e['q']['seat'].index(K);q['k'][0]=e['q']['k'][g0];old=APP.get((e['m'],g0,pcf(q['k'][0],K.vk)))
                if not old: return
            if P['SG'] and k in('pc','phi','ipA','ipL','lone'): return
            fg=s.forge and k in('sig','late','one') and r.choice(('1','ct','wr0','wr1','kg','head'));q['kg']=int(fg=='kg')
            f,pw=wit(c,s.zs(q,fg=fg),c.t,None)
            for pt,w,_ in pw:
                if fg=='ct' and pt['ct']!=Z: pt['ct']=R()
                if fg in('wr0','wr1'): pt['wr']=tuple(R() if str(j)==fg[2] else y for j,y in enumerate(pt['wr']))
            zap=appr(br,mf(f),0,zk.z,q['k'][0])
            for g in fx: pw[g][1]['st2']=fx[g]
            if k=='r0': pw[0][1]['r0']=0
            F=release(c,f,pw,{0:old} if k=='row' else{0:zap} if k in('pc','phi','ipA','ipL','sap') else{});x=F['L'][0]
            if fg=='head':
                for y in F['L']: j=r.choice(('wr','ct','nu'));y['head']['pt']=dict(y['head']['pt'],**{j:R() if j!='wr' else(R(),R())})
            if k=='ipA': b=x['ap']['body'];x['ap']['body']=dict(b,ip=pw[0][2],alt=(x['ap']['rec'],b))
            if k=='ipL': b=x['body'];x['body']=dict(b,ip=zap['body']['ip'],alt=(x['rec'],b))
            if k=='lone': x['ap']=None;x['lone']=1
            if k=='sap': I=items(F['L']);return s.post(c,block([(I,seal([(a,dict(y,ap=old) if y is x else y) for a,y in I]))]),'thf sap')
            if k=='nmap':
                if not br: return
                y=dict(x,ap=old);N=merge(nty(br,c.t),[([y],hdr([y]))])[0];N['sl'][0]=x;N['rec']=s.reval(N,x);N['body']['late']={0:(recs(x),recs(y))};return s.post(c,block([(items([N]+F['L'][1:]),None)]),'thf nmap')
            return s.cover(c,[F],'thf '+k)
        s.cover(c,[release(c,f,pw)],'thf '+k)
    def a_dev(s,c):
        k=s.pick('ow0','cap','lm','tp','tp2','cs','out','vbal','exp','part1','part0','br','fee','late','c0','dc','w','k','plain','a','a','n','R','offv','ew','zero','stale');md=r.randrange(3)
        p0=s.plan(c,r.choice(s.H),near=k in('lm','late'),big=k=='R') if(r.random()<.7 and k not in('br','stale')) or not s.plans else r.choice(s.plans[-9:])
        if not p0: return
        q=dict(p0['q'],ins=list(p0['q']['ins']),outs=list(p0['q']['outs']));l=c.t;fee=None;zo=owf(R(),s.Z.ad(1)['pk'])
        if k=='ow0': q['ow0']=zo
        elif k=='cap': q['cap']=fee=q['w']
        elif k=='lm': q['lm']=99
        elif k=='tp': q['tp']=s.coin(29);q['htp']=0
        elif k=='tp2': q['tp']=q['tp'][:2]+(7,)
        elif k=='cs':
            for i,o in r.sample(list(enumerate(q['ins'])),q['n']):
                S=[x for x in s.notes(o['A'],c) if x['v']==o['v'] and x not in q['ins']] if o else[]
                if S: q['ins'][i]=S[0];break
        elif k=='out': i=r.randrange(q['n']-1);q['outs'][i]=dict(ow=zo,part=p0['f']['parts'][i+1],v=q['outs'][i]['v'])
        elif k in('vbal','w','offv'): q['vbal']+=k=='vbal';q['offv']=int(k=='offv');q['w']-=1;q['cap']=min(q['cap'],q['w']);q['part0']=p0['f']['parts'][0];q['ow0']=p0['ow'][0]
        elif k=='exp': q['exp']=50
        elif k in('part0','part1'): q[k]=(R(),3)
        elif k=='br': q['br']=branch(c.t)
        elif k=='fee': fee=q['cap']+1
        elif k=='k': q['k']=[R() for _ in q['k']]
        elif k=='R': q['R']=len(q['gf'])
        elif k=='n' and q['n']%2: q['n']+=1;q['ins'].append(None);q['outs'].append(dict(ow=zo,part=(R(),R()),v=0))
        elif k=='a': q['th']=[R() for _ in q['th']];q['ow0']=zo;q['part0']=p0['f']['parts'][0];q['outs']=[dict(ow=a,part=b,v=o['v']) for a,b,o in zip(p0['ow'][1:],p0['f']['parts'][1:],q['outs'])]
        if md: q['a']=p0['f']['a']
        p=core(q)
        if k=='a': p['f']['cm']=p0['f']['cm']
        if k=='dc': q['ins']=[dict(re=0,v=0,c=ocm(o),s=R()) if o and not o['v'] else o for o in q['ins']]
        if k!='late': l=max(min(l,q['lm']),0)
        f,pw=wit(c,s.zs(q,p=p),l,fee)
        for g,(pt,w,_) in enumerate(pw):
            if md: d=p0['G'][g-1];pt['B2']=d['B'];w.update(th2=d['th'],sm2=d['sm'],D2=d['D'],Ds=d['Dp'])
            if md==1: pt['B']=p0['G'][g]['B']
            if k=='ew' and 'nu' in pt: pt['ew']=(R(),R())
            if k=='zero' and not fp(f): pt['y']=tuple((a,R()) for a,b in pt['y'])
        if k=='c0': f['cm0']=cmf(R(),alf(f,0),0,1)
        s.cover(c,[release(c,f,pw)],'dev '+k)
    def again(s,c):      # clones, resets, second builds; one field moved
        q=dict(r.choice(s.plans)['q']);k=s.pick('','','bid','run','k','m','g')
        if k in('bid','run'): q[k]=1
        if k=='g' and q.get('ask'): return
        if k=='k': q['k']=[R() for _ in q['k']]
        if k=='m': q['exp']=40
        if k=='g' and q['R']>1: q['k']=q['k'][:1]*len(q['k']);K=q['seat'][0] or q['seat'][1];q['seat']=[x and K for x in q['seat']];K.approve(q,0);K.approve(q,1)
        s.ask(q)
        if any(K.leak for K in s.keys): s.hit('Key out',k)
    def a_host(s,c):
        if s.plans and r.random()<.3: return s.again(c)
        p=s.plan(c,r.choice(s.H),1)
        if p:
            if 'real' in p['q']: p['q']['ins']=p['q']['real']
            if r.random()<.5: s.force=p;s.post(c,block([]),'host frz')
            else: s.cover(c,[release(c,*wit(c,p,c.t,None))],'host')
    def a_frz(s,c):
        k=s.pick('race','room','flood','th')
        if k=='room': return s.post(c,block([(items([y for n in(7,7,3) for y in s.deposit(c,n,r.choice(s.K))['L']]),None)]),'room')
        if k=='flood':
            for _ in range(6): c=c and(s.post(c,block([(items([y for n in(5,5,5) for y in s.deposit(c,n)['L']]),None)]),'flood') or s.post(c,block([]),'idle'))
            return
        if k=='th': q=req(s.K[0],branch(c.t),[],[],-9,s.coin(9),n=4);q['th'][1]=q['th'][0];q['cap']=4;s.throw(q);s.force=s.ask(q);return s.post(c,block([]),'th')      # one coin for two groups
        p=s.plan(c,r.choice(s.K))
        if p and p['q']['lm']==99: s.cover(c,[s.deposit(c,2,ss={0:i['s'] for pt,w,_ in wit(c,p,c.t,None)[1] for i in w['in'] if not i['re']})],'race')
    # ---- false covers
    def alts(s,x,k=None):      # a second opening, one element changed, stub kept or remade
        r0,b=x['rec'],x['body'];k=k or s.pick('fee','l','cm0','nf','m','m','m','m','rt','R','zid','ty','u','o','o','m2','m2',*PF);X_={a:v for a,v in r0['x'].items() if a[0]!='_'};f=dict(X_['f']);ty=r0['ty'];b2=dict(b,pt=dict(b['pt']));gi=r0['gi']
        if k in('fee','l'): f[k]+=1
        elif k=='cm0': f[k]=R()
        elif k=='nf': f[k]=f[k][::-1]
        elif k=='m': j=r.choice(SIGNED);f[j]=f[j]+1-2*(j=='n') if isinstance(f[j],int) else f[j][:-1]+(b'x'*len(pby(f[j][-1])),)
        elif k in('rt','zid'): X_[k]=R()
        elif k=='R': X_[k]=X_[k]+((0,()),)
        elif k=='ty': ty=ty[:2]+(ty[2]+2,)
        elif k=='u': gi+=2
        elif k=='o': b2['o']=orc(None)
        elif k=='m2': j=r.choice((1,2));b2['ms']=b['ms'][:j]+[R()]+b['ms'][j+1:]
        elif k in b2['pt']: b2['pt'][k]=R()
        X_['f']=f;r2=s.noid(r0,ty=ty,x=X_,gi=gi);r2.update(nx=nxf(X_),hist=nrf(X_['R']),pub=pubf(X_,gi));md=r.choice((0,7,7,6,4,1,2))
        return dict(r2,stub=tuple(top(r2,b2,i,u) if md>>i&1 else r0['stub'][i] for i,u in enumerate(cs_(r2,b2,rtf(b2['o'],b2['ip']),3)))),b2
    def noid(s,d,**k): d=dict(d,**k);d.pop('id',None);return d
    def reval(s,N,x): return s.noid(N['rec'],nv=(nat(N['rec']['hd'],0,recs(x),N['rec']['rho']),)+N['rec']['nv'][1:])
    def a_cov(s,c):
        br=branch(c.t);k=s.pick(*('amb','amb','amb','plain','omit','omitg','seal','sfld','sfld','head','head','bare','kind')+('junk','late','lst','adm','nalt','nalt','nalt','nmnv','nmg','snode','place','notop','hg')*(br>0));one=lambda x:merge(nty(br,c.t),[([x],hdr([x]))])
        if k=='head' or s.sub=='hp':      # a true leaf whose names are not its ports'
            S=[o for o in s.notes(s.Z,c) if o['v']>6]
            if not S: return
            f0,pw=s.zspend(c,[r.choice(S)]);f,p2=s.fake(f0,pw,(0,1));F=release(c,f,pw);x=F['L'][0];j=s.pick('true','swap','hx','h1','lv','none','hp');y=x
            if not br or r.random()<.2: return s.post(c,block([(items(F['L']),None)]),'cov tie')
            if j=='swap': x['head']['pt']=p2[0][0]
            if j=='hx': y=dict(x,rec=s.noid(x['rec'],pub=pubf(xof(c,f0),0)))
            if j=='hp': F=release(c,f,pw+[(p2[0][0],None,p2[0][2])]);x,gh=F['L'];F['L']=[x];y=dict(x,rec=s.noid(x['rec'],gi=1),head=gh['head'])
            if j=='h1': y=release(c,f,[(p2[0][0],None,p2[0][2])])['L'][0]
            I=items(one(x)+F['L'][1:]);I2=[(a,y if b is x else b) for a,b in I if j not in('lv','none') or b is not x];return s.post(c,block([(I if j!='none' else I2,seal(I2))]),'cov head '+j)
        f,pw=s.mint(c,7 if k=='nmg' else 4 if k=='omitg' else 2)
        if f['br']==0: pw[-1][0]['ew']=(R(),R())
        F=release(c,f,pw[:-1]+[(pw[-1][0],None,pw[-1][2])]+[(pw[0][0],None,pw[0][2])]*(k=='place'));x=F['L'][len(pw)-1];rest=[y for y in F['L'] if y is not x];D=s.deposit(c,2);g=D['L'][0]
        if k=='place': gh=rest.pop(0);x['body']['alt']=(x['rec'],dict(gh['body'],pl=1));return s.cover(c,[x]+rest,'cov place')
        if k=='amb': x['body']['alt']=s.alts(x);return s.cover(c,[F],'cov amb')
        if k=='plain': return s.cover(c,[F],'cov plain')
        if k in('omit','omitg'): return s.post(c,block([(items(rest+D['L']),None)],[x]),'cov '+k)
        if k=='bare': return s.post(c,block([([('head',x)]+items(rest),None)]),'cov bare')
        if k=='kind': return s.post(c,block([([('full',x)]+items(rest),seal([('head',x)]+items(rest)))]),'cov kind')
        if k=='seal': return s.post(c,block([(items(F['L']),seal(items(D['L'])))]),'cov seal')
        if k=='sfld':
            j=r.choice(('rho','lk','hist','pub','ty','stub','stub','gi','nx'));a,b=x['rec'],x['body']
            if j in('stub','nx'): a2,b=s.alts(x,'o' if j=='stub' else'fee');a=s.noid(a,**{j:a2[j]})
            else: a=s.noid(a,**{j:dict(rho=(R(),)*3,lk=R(),hist=R(),pub=dict(a['pub'],fee=99),ty=a['ty'][:2]+(9,),gi=a['gi']+2**sd(a))[j]})
            return s.post(c,block([(items([x]+rest),seal(items([dict(x,rec=a,body=b)]+rest)))]),'cov sfld')
        K=fill([x,g]);hd=hdr(K);reval=s.reval
        if k=='notop':
            N=merge(nty(br,c.t),[(K,hd)])[0];I=items([N]+rest)
            return s.post(c,block([(I[1:],None)],logs=[N]) if r.random()<.5 else block([(I,seal(I[1:]))]),'cov notop')
        if k=='junk': N=merge(nty(br,c.t),[([None,g],hd)])[0];N['sl'][0]=x
        elif k in('late','nmg'): g2=r.choice((s.deposit(c,2),release(c,f,pw)))['L'][0] if k=='late' else F['L'][2];N=merge(nty(br,c.t),[([g2,g],hdr([g2,g]))])[0];N['sl'][0]=x;N['rec']=reval(N,x);N['body']['late']={0:(recs(x),recs(g2))}
        elif k=='lst': N=merge(nty(br,c.t+16),[(K,hd)])[0];N['body']['late']={0:(recs(x),None)}
        elif k=='adm': N=merge(nty(br,c.t),[(K,dict(hd,tys=(hd['tys'][0][:1]+(aty(br),)*P['SG'],)+hd['tys'][1:]))])[0];N['body']['late']={0:(recs(x),None)}
        elif k=='hg':      # group 1 true but untied; the seal opens group 0 twice
            S=[o for o in s.notes(s.Z,c) if o['v']>6]
            if not S: return
            o=r.choice(S);f0,pw=s.zspend(c,[o],n=4,ins=[None,None,o,None]);f=dict(f0,nf=f0['nf'][:2]+s.fake(f0,pw,(0,1))[0]['nf'][2:]);F=release(c,f,pw);I=items(one(F['L'][1])+F['L'][:1]+F['L'][2:])
            return s.post(c,block([(I,seal([(a,F['L'][0] if a=='head' else b) for a,b in I]))]),'cov hg')
        elif k=='nalt':
            N=merge(nty(br,c.t),[(K,hd)],dep=r.choice((1,2)),extra=1)[0];r0,b=N['rec'],N['body'];j=r.choice(HF+('ty','j','pj','kap','m2','lk','plen','om'));y=N['xs'][0]
            if j in HF: a=s.noid(r0,hd=dict(hd,**{j:hd[j][:3]+(R(),)})),b
            elif j=='ty': a=s.noid(r0,ty=('N',7,3,4)),b
            elif j=='j': a=s.noid(r0,stub=tuple(y['st'])),y
            elif j=='pj': a=r0,y
            elif j=='m2': a=r0,dict(b,ms=[0,R()]+b['ms'][2:])
            elif j=='lk': a=s.noid(r0,cl=(r0['cl'][0]+1,)+r0['cl'][1:]),b
            elif j=='om': a=s.noid(r0,cl=r0['cl'][:-1]+(R(),)),b
            elif j=='plen': a=r0,dict(y,pa=[z[1:] for z in b['pa']])
            else:
                st=[]
                for u,d,pa in zip(es_(y),r0['stub'],b['pa']):
                    for t,z in pa: u=h('ck',z,u) if t else h('ck',u,z)
                    st.append((u,)+d[1:])
                a=s.noid(r0,stub=tuple(st)),dict(y,pa=b['pa'])
            b['alt']=a
        elif k=='nmnv':
            C=merge(nty(br,c.t),[([None,g],hd)])[0];N=one(C)[0];C2=dict(C,rec=reval(C,x),sl=K);N['sl'][0]=C2;N['rec']=reval(N,C2);N['body']['late']={0:([C2['rec']],[C['rec']])}
            return s.post(c,block([(items([N]+rest),None)]),'cov nmnv')
        else:
            N=merge(nty(br,c.t),[([None,g],hd)])[0];T=N['rec'];N=dict(N,sl=K,rec=reval(N,x))
            if r.random()<.6: T=s.noid(N['rec'],**r.choice((dict(hd=dict(hd,pi=hd['pi'][:3]+(1,))),dict(cl=(99,)+T['cl'][1:]))))
            I=items([N]+rest);return s.post(c,block([(I,seal([('top',dict(N,rec=T))]+I[1:]))]),'cov snode')
        s.cover(c,[N]+rest,'cov '+k)
    def a_rule(s,c):      # true payments, odd covers
        br=branch(c.t);D=[s.deposit(c,2) for _ in range(3)];g=[F['L'][0] for F in D];k=s.pick('Q','ty','pi','pig','pid','piv','sc','deep','list','Rlo','Rhi','skip','once','both','slot2','twice','bare','root','root2','dep','take','lists','empty','gL','top2','mneg','nonce','tout','vb','fee','Q','full','gA','life','exp','mt','place','kind','full','dep2','tops','br','gN','part','vd','m3','dead','mn','nodes','low','m2');b1=br or 1
        mk=lambda K,dep=None,ty=None,**kw:merge(ty or nty(b1,c.t),[(K,dict(hdr(K),**kw))],dep=dep)[0];K=g[:2];ty=hdr(K)['tys'];nt=(nty(br,c.t),);T=None;I=None
        if k=='Q': N=mk(K,ty=nty(br,c.t))
        elif k=='ty': N=mk(K,ty=nty(3-b1,c.t))
        elif k=='pi': N=mk([mk(K)],pi=(r.choice((9,16,wup(16)+1)),0,0,0))
        elif k=='pig': N=mk(K,pi=r.choice(((8,0,8,9),(8,8,-9,50),(8,8,7,9),(9,8,8,9))),tys=ty[:2]+(ty[0],nt))
        elif k=='pid': N=mk(K,pi=r.choice(((8,8,-9,50),(8,8,8,9))),tys=ty[:2]+(nt,nt))
        elif k=='piv': N=mk(K,pi=r.choice(((8,8,-9,50),(8,8,1,9))),tys=ty[:3]+(nt,))
        elif k=='sc': N=mk(K,pi=(8,8,0,P['SC']-r.choice((15,16))),tys=ty[:3]+(nt,))
        elif k=='list': N=mk(K,pi=(8,8,0,9),tys=ty[:3]+(r.choice((nt+nt,(nty(3-b1,c.t),),(nty(b1,c.t+9),))),))
        elif k=='deep': N=mk([mk([mk([mk(K)] if P['HB']>2 else K)])])
        elif k=='nodes': T=[mk([mk([mk([x])])]) for x in g[:2]]
        elif k=='low': p=s.zs(req(s.Z,br,[],[],-9,s.coin(9),n=7));T=release(c,*wit(c,p,c.t,floor(dict(p['f'],l=c.t))-1))['L']
        elif k=='br': q=req(s.Z,3-br if br else 1,[],[],-9,s.coin(9));f,pw=wit(c,s.zs(q),c.t,None);T=release(c,f,pw,{0:appr(br,mf(f),0,s.zk.z,q['k'][0])})['L']
        elif k=='place': N=merge(nty(b1,c.t),[(K,hdr(K))],grind=8)[0]
        elif k in('life','exp'): q=req(s.Z,br,[],[],-9,s.coin(9),exp=max(1,c.t-r.randrange(2))*(k=='exp'));T=release(c,*wit(c,s.zs(q),max(0,c.t-(rule(br)[1]-r.randrange(2))*(k=='life')),None))['L']
        elif k in('vb','fee'): v=MAXV-(k=='fee');T=release(c,*wit(c,s.zs(req(s.Z,br,[],[(s.to(),99)],-v,s.coin(v))),c.t,MAXV if k=='fee' else None))['L']
        elif k=='nonce': N=merge(nty(b1,c.t),[(K,hdr(K))],grind=r.choice((5,6,7)))[0]
        elif k=='tout': T=s.deposit(c,2,**r.choice((dict(more=1),dict(tp=s.coin(1)),dict(tp=(0,99,0)),dict(tp=(0,99,0)),dict(tp=s.coin(99),more=-1))))['L']
        elif k=='kind': N=mk(K,tys=(ty[0][:1]+(aty(br),)*P['SG'],)+ty[1:])
        elif k=='full': T=[y for n in r.choice(((7,P['RM']-7-len(c.mints(c.t-P['MAT']))-r.randrange(2)),)*2+((3,3,3),(5,5),(5,3,2))) for y in s.deposit(c,max(n,2))['L']]
        elif k=='dep2': N=merge(nty(b1,c.t),[(K,hdr(K))],dep=0,grind=9)[0]
        elif k=='tops': T=[mk([x]) for x in g[:2]+s.deposit(c,7)['L']]
        elif k=='gN': N=merge(nty(b1,c.t),[(K,hdr(K))],grind=r.randrange(3))[0]
        elif k=='gA' and not P['SG']: y=g[0]['ap'];attach(D[0],comp(aty(br),y['rec']['x'],[({},ORC[y['body']['o']],y['body']['ip'])],0),br);T=g
        elif k=='part': T=s.deposit(c,2,part1=b'x'*P['PL'])['L']
        elif k=='Rlo': T=s.deposit(c,4,R=1)['L']
        elif k=='Rhi': T=s.deposit(c,7,R=4)['L']
        elif k=='skip': g[1]['skip']=1;N=mk(K)
        elif k=='dead': N=mk(K);N['sl'][1]=None
        elif k=='once': T=g+g[:1]
        elif k=='both': I=[(a if y is not g[0] else'full',y) for a,y in items([mk(K),g[2]])]
        elif k=='slot2': I=items([mk(K),mk([g[0],g[2]])]);I.remove(('head',g[0]))
        elif k=='twice': C=mk(K);T=[mk([dict(C,sl=fill(K[:1]))]),mk([dict(C,sl=fill([None,K[1]]))]),g[2]]
        elif k=='top2': N=mk(K);I=items([N,g[2]])+[('top',N)]
        elif k=='bare': T=[mk([None,None])]
        elif k=='dep': N=mk(K,dep=P['DK']+1)
        elif k=='gL': F=D[0];F2=release(c,F['f'],[(g[0]['body']['pt'],ORC[g[0]['body']['o']],g[0]['body']['ip'])],grind=r.randrange(3));T=F2['L']
        elif br: N=mk(K,dep=0)
        else: T=g
        I=I or items(T or[N,g[2]]);b=block([(I,None)] if k!='lists' else[([x],None) for x in I+items(s.deposit(c,2)['L'])]);o,q=r.choice(list(s.hd))
        if k=='full' and r.random()<.6: b=block([(items(F['L']),None) for F in{id(y['F']):y['F'] for y in T}.values()])
        if k=='empty': b=block([([],None)])
        if k=='root': b['roots']+=[(R(),1) for _ in range(3)]
        if k=='root2' and br: A,B=merge(nty(br,c.t),[([x],hdr([x])) for x in g[:2]],dep=1);b=block([(items([A,B,g[2]]),None)]);b['roots'].append(b['roots'][0]);b['log'][1][3][0]=(3,b['log'][1][3][0][1])
        if k=='vd' and br: o_=b['log'][0];o_[5][3]=('D',R(),R())
        if k=='mt': b['mints'].append((o,1,q))
        if k=='take': b['out']+=1
        if k=='mneg': v=r.choice((-5,MAXV));b['mints'].append((o,v,q));b['out']-=v
        if k=='m3': b['mints']+=[(o,0,q)]*3;b['out']-=2*P['FL']
        if k=='m2': b['mints']+=[(o,0,q)]*2
        if k=='mn': b['mints']+=[(o,0,q)]*r.choice((12,P['MN']+1));b['out']=0
        s.post(c,b,'rule '+k)
    def step(s):
        c=s.tip();x=r.random()
        if x<.10: s.rels.append(s.deposit(c))
        elif x<.25: p=s.plan(c);p and s.prove(c,p)
        elif x<.29: s.plans and s.prove(c,r.choice(s.plans[-5:]))
        elif x<.31 and s.plans: s.again(c)      # clone, reset: the same call again
        elif x<.33 and not P['SG']:      # the other order: prove, then press
            A=r.choice(s.H);S=s.notes(A,c)[:3]
            if 6<sum(o['v'] for o in S)<MAXV:
                q=req(A,branch(c.t),S,[],cap=7);f,pw=wit(c,core(q),c.t,None);F=release(c,f,pw);p=s.ask(q)
                if p: attach(F,[APP[(p['m'],g,pw[g][2])] for g in range(f['R'])],branch(c.t));s.cover(c,[F],'prove first') or c.t>=22 or s.tr[-1][2] in('v.room','v.time','v.tops','v.recs','v.life','v.K','v.end','v.eras') or s.hit('Live','order')
        elif x<.35: s.ops(c)
        elif x<.37: s.unite(c)
        elif x<.38 and c.F and not s.forge and cites(c.t,c.t): s.joiner(c)
        elif x<.45: s.mergers(c)
        elif x<.58: s.mine(c)
        else: getattr(s,'a_'+(s.fam if s.fam and r.random()<.8 else r.choice(('mint','dbl','thf','dev','host','frz','cov','cov','rule'))))(c)
def run(seed,steps=150,**k):
    s=World(seed,**k);s.cover(s.g,[s.deposit(s.g,4) for _ in range(2)],'fund')
    for _ in range(steps):
        s.step()
        if s.ev or getattr(s,'dead',0): break
    return s
