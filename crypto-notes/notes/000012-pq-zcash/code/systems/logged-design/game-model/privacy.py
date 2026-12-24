# the environment Z, one script run in both worlds, and the differ
from ideal import *
from adversary import base,branch
import ledger,proofs
class Z:
    def __init__(s,seed,cls):
        reset(seed); ledger._lc.clear(); w.cnt=getattr(w,'cnt',None) or collections.Counter(); s.R=R=random.Random(seed); s.n=0; s.V=[]; s.zk=H('cpk',s.z())
        B=OPT.get('branches'); rs=[base(R.choice('QQM' if B else 'QMM'),R.choice([1,2,2]),Cap(900,12,9,9,30,900,5))]; s.brs=set()
        if B: rs.append(branch(R,rs[0],R.randint(5,7)))
        if R.random()<.5: rs.append(branch(R,rs[1],rs[1].t0+R.randint(1,4)) if B else branch(R,rs[0],R.randint(5,12)))
        g=start(tuple(rs)); dks=lambda: frozenset(x for x in ((p,i) for p in PARS for i in range(NK)) if R.random()<.35); po=OPT.get('open') or R.choice([.2,.5,.9,.97]); s.o=lambda: R.random()<po
        s.A=[Acc(0,s.o(),1,((0,('s',0)),),0,dks()),Acc(1,s.o(),1,((0,('s',HAC)),),HAC,dks()),Acc(2,s.o(),1,((1,('s',HAC)),),HAC,dks()),Acc(3,s.o(),R.choice([2,2,3]),tuple((i,('m','x')) for i in range(3)),None,dks())]
        s.W=cls(seed,s.A,g); s.tips=[g]; s.am={}; s.nt={}; s.pl={}; s.objs=[]; s.hs=[]; s.sl=[]; s.strs=[]; s.han=[]; s.jobs=[]; s.aps=collections.defaultdict(dict); s.told=set(); s.hp={}; s.pcs=[]
        s.zz=s.z(); s.ZF=File(1,(leaf(Fk(s.zz),0),),s.z()); s.zs=[Str(p,mkpk(fkd(s.ZF),s.z(),s.z()),H('ek',s.z(),PARS[p]),s.z(),s.z()) for p in PARS]; s.rc={}; s.rels=[]; s.kr=[s.z(),s.z()]; s.tw={}; s.mo=[]; s.kp={}
    def z(s): s.n+=1; t=H('$z',s.n); t.rnd=hc(s.n); return t
    def do(s,k,*a):
        y=getattr(s.W,k)(*a)
        if OPT.get('branches') and k=='Release' and y is not None and y is not False: s.brs.add(s.W.pll[a[0]]['br'])
        s.V.append((k,y if k!='Post' else (a[1],bool(y)))); w.cnt[k+('+' if y is not None and y is not False else '-')]+=isinstance(s.W,Real); return y
    def tip(s): return s.tips[-1] if s.R.random()<.87 else s.R.choice(s.tips[-4:])
    def anc(s,t): c=[l for l in range(t.t+1) if citable(t,t.t,l)]; return s.R.choice(c[-2:] if s.R.random()<.7 else c) if c and s.R.random()<.93 else s.R.randint(0,t.t)
    def addr(s,k=None):
        R=s.R; A=R.choice(s.A[1:] if k else s.A); k=k or ('h' if A.num!=0 and R.random()<.3 else 'a'); nk=s.o(); mk=dict(sa=s.o() or R.random()<.3,nk=nk,bl=nk and A.open and R.random()<.8,rcm=s.o()); par=R.choice(list(PARS)); fr=R.randint(0,3)
        a=s.do('Addr',A,par,fr,k,mk); s.am.setdefault(a,dict(mk,A=A,par=par,kind=k,i=hc(s.W.seed,(A.id,par,fr,k))%NK)); return a
    def show(s,a=None):
        a=s.R.choice([x for x in s.am if not isinstance(x,tuple)]) if a is None else a; m=s.am[a]
        if m['kind']=='h': s.han.append(s.do('Show',a))
        elif m['sa']: s.strs.append((s.do('Show',a),a))
    def tellm(s):
        R=s.R; k=R.randrange(8); A=R.choice(s.A); N=list(s.nt)
        if k==0 and A.dk:
            pi=R.choice(sorted(A.dk)); d,ek=s.do('View',A,*pi)
            for o in s.objs[-8:]:
                for _,f,_ in o.forms:
                    for J,(ln,p) in enumerate(f.parts):
                        y=J and isinstance(p,tuple) and unX(G(decaps(d,p[1]),'mask',pi[0],H('he',ek),mkal(f.a,J//2),J),p[2])
                        if y: x=Str(pi[0],R.choice(s.pcs)[0] if s.pcs else s.z(),ek,y[0],s.z()); s.zs.append(x)
        if k==1: a=R.choice(list(s.am)); s.am[a]['nk'] and s.do('Pak',a)
        if k==2: s.do('Key',R.choice(A.keys))
        if k==3 and N: s.do('List',R.choice(N),R.randint(0,4),R.random()<.5)
        if k==4 and N: i=R.choice(N); s.nt[i]['ro'] and s.pcs.append(s.do('Tell',i))
        if k==5 and s.told: p=R.choice(sorted(s.told)); [s.pcs.append(s.do('TellOut',p,i)) for i in range(len(s.pl[p][0].outs)) if s.pl[p][1]['rcm'][i+1]]
        if k==6: s.do('Coin',A,R.randint(0,1))
        if k==7 and s.pl: p=R.choice(list(s.pl)); s.do('Dname',p,R.randrange(s.pl[p][0].n),R.randint(0,1),R.randint(0,3))
    def scan(s,t=None,A=None,b=None):
        R=s.R; A=A or R.choice(s.A); t=t or s.tip(); c=s.do('Scan',A,t,b or R.choice(list(BID))); ch=chain(t)
        for ps,i,a,v,*_ in c:
            if a not in s.am: continue
            p=s.hp.get(ch[ps[0]].blk.forms[ps[1]][1].a) if ps[1]>=0 else None
            s.nt[i]=dict(A=A,a=a,v=v,ro=s.am[a]['rcm'] if ps[1]<0 else True if p is None else s.pl[p][1]['rcm'][perm(s.W.seed,p,'o',s.pl[p][0].n-1)[ps[2]-1]+1 if ps[2] else 0])
        x=[y for y in c if y[6]]
        if x and R.random()<.5: y=R.choice(x); J=R.randint(1,len(y[6])); s.do('Rebuild',A,s.tip(),y[1],J,R.choice([y[6][J-1][2] or s.zs[0],s.string()[0]]),R.choice(list(BID)))
        return c
    def string(s):
        R=s.R; k=R.random(); ad=[a for a,m in s.am.items() if m.get('kind')=='a']; op=lambda a: s.am[a]['sa'] and (s.am[a]['par'],s.am[a]['i']) in s.am[a]['A'].dk
        if k<.4 and ad: a=R.choice(ad); return ('A',a),op(a)
        if k<.6 and s.strs: x,a=R.choice(s.strs); return x,op(a)
        if k<.8 and s.strs:
            x=R.choice(s.strs)[0]; f=R.choice(Str._fields); y=x._replace(**{f:getattr(R.choice([a for a,_ in s.strs]+s.zs),f)})
            if y not in [a for a,_ in s.strs]: return y,True
        if OPT.get('meet') and s.strs: x=R.choice(s.strs)[0]; return x._replace(sa=H('alias',x.sa)),True
        return R.choice(s.zs),True
    def plan(s):
        R=s.R; t=s.tip(); br=t.rules.index(rule(t,t.t)) if R.random()<.93 else R.randrange(len(t.rules))
        if s.pl and R.random()<.3:      # an earlier intent again, one thing moved
            I_,mk,b,bu,fr=s.pl[R.choice(list(s.pl))]; k=R.randrange(14); o=I_.outs
            I_=[I_,I_._replace(lent=True),I_._replace(cap=I_.cap+1),I_._replace(lmax=I_.lmax+1),I_._replace(exp=30),I_._replace(signers=I_.signers[::-1]),I_._replace(bids=('b2',)*3),I_._replace(par='pB'),I_._replace(outs=tuple((a,v,('q','q')) for a,v,x in o)),I_._replace(n=I_.n+1,cap=I_.cap+5),I_._replace(signers=tuple(R.sample(range(len(I_.acc.keys)),I_.acc.t))),I_,I_,I_][k]
            if k in (0,13) and len(I_.cv)==2: I_=I_._replace(cv=((s.zk,I_.cv[0][1]+1),(s.zk,I_.cv[1][1]-1)))
            if k==11: c=[i for i,x in s.nt.items() if I_.ins and x['A']==I_.acc and i not in I_.ins and x['v']==s.nt[I_.ins[0]]['v']]; I_=I_._replace(ins=(c[0],)+I_.ins[1:]) if c else I_; mk=dict(mk,open=False)
            if k==12 and I_.tp: I_=I_._replace(tp=(I_.tp[0],I_.tp[1]+((s.zk,0),)),cap=I_.cap+2*R.randint(0,1))
            br,bu,fr=R.choice([(b,bu,fr)]*3+[(br,bu,fr),(b,1-bu,fr),(b,bu,fr+1)]); mk=dict(mk,rcm=mk['rcm']+[False])
        else:
            A=R.choice(s.A); c=[x[1] for x in s.scan(t,A,'b0') if x[5]] if R.random()<.8 else [i for i,x in s.nt.items() if x['A']==A]; u={i for p in list(s.pl)[-6:] for i in s.pl[p][0].ins}; c=[i for i in c if i not in u] or c if R.random()<.8 else c; c=R.sample(c,min(len(c),R.choice([1,1,2]))); ti=[];to=[]
            if (not c or R.random()<.15) and t.utxo: ti=R.sample(list(t.utxo.items()),min(len(t.utxo),R.choice([1,1,2])))
            n=min(NMAX-1,max(2,2*A.t-1,len(c))+R.choice([0,0,1,2,3])); tot=sum(s.nt[i]['v'] for i in c)+sum(v[1] for _,v in ti); outs=[]; rc=[s.o()]
            if R.random()<.2: to=[(s.zk,R.choice([3,32]))]; tot-=to[0][1]
            for _ in range(R.randint(0,min(n-1,2))): x,o=s.string(); v=R.choice([0,40,max(0,tot//3)]); tot-=v; outs.append((x,v,(R.choice('ab'),R.choice('ab')))); rc.append(o or s.o())
            op=bool(c) and all(s.nt[i]['ro'] and s.am[s.nt[i]['a']]['bl'] for i in c) and R.random()<.7; nk=s.o(); mk=dict(open=op,nk=nk,bl=nk and A.open and R.random()<.8,rcm=rc+[False]*n); bu=R.randint(0,1); fr=R.randint(0,1)
            I_=Int(A,R.choice(list(PARS)),n,tuple(c+c[:R.random()<.03]),tuple(outs),tuple(R.sample(range(len(A.keys)),A.t)),tuple(R.choice(['b0']*6+['b1','b2']) for _ in range(3)),op or R.random()<.2,sum(v for _,v in to)-sum(v[1] for _,v in ti),R.choice([0,0,0,t.t+2]),(tuple(k+(v[2],) for k,v in ti),tuple(to)) if ti or to else None,tuple(v[:2] for _,v in ti),tot+(R.random()<.03),min(tot,t.rules[br].pr*(5*n+4)),t.t+R.randint(0,7))
        p=s.do('Plan',I_,br,bu,fr,mk)
        if p is not None:
            if p not in s.pl: s.pl[p]=(I_,mk,br,bu,fr); s.am['c',p]=mk
            s.release(p)
    def got(s,o):
        o=o._replace(forms=tuple((k,f._replace(sigs=s.sig(f)),st) for k,f,st in o.forms)); s.objs.append(o); return o
    def sig(s,f): x=H('sig',s.zk,mk_m(f)); w.sigs.add(x); return (x,)*len(f.tp[0] if f.tp else ())
    def release(s,p=None):
        R=s.R
        if not s.pl: return
        if p is None and s.rels and R.random()<.5: a=list(R.choice(s.rels[-4:])); k=R.randrange(1,9); a[k%8]=[a[0],s.tip(),a[2]+1,a[3]-1,1-a[4],1-a[5],tuple(1-x for x in a[6]),not a[7]][k%8]; p=a[0]
        else: p=R.choice(list(s.pl)[-4:]) if p is None else p; t=s.tip(); a=[p,t,s.anc(t),s.pl[p][0].cap-R.randint(-1,9)//3,s.pl[p][3] if R.random()<.8 else 1,R.randint(0,1),tuple(R.choice([0,0,1]) for _ in range(s.pl[p][0].n)),R.random()<.4]
        to=R.choice('zccj' if s.pl[p][1]['open'] else 'zcc'); y=s.do('Release',*a,to)
        if y is None: return
        s.rels.append(a)
        if to=='c': s.hs.append(y); s.rc[y]=p; return
        s.told.add(p); s.hp[(y.forms[0][1] if to=='z' else y[0]).a]=p
        if to=='j': s.jobs.append((p,y)); [s.aps[p].__setitem__(g,s.do('Reply',p,g)) for g in range(s.pl[p][0].acc.t) if R.random()<.85]
        else: s.got(y); st=dict(y.forms[0][2]); s.aps[p].update({k[2]:(st['a',k[2]],v[1]) for k,v in y.mat.items() if v[1]})
    def fin(s,t,P,l,fee,ss,se,ap):
        f,x,wi=finish(t,P,l,fee,ss,se)
        if x.K is None or len(ap)<f.R: return
        pr=provef(x,wi,s.z())
        if pr: s.got(release(fkey(f,release(0,f,*pr,ap).forms[0][2]),f,*pr,ap))
    def reprove(s):
        if not s.jobs: return
        R=s.R; p,(f,wi,fa)=R.choice(s.jobs[-3:]); t=s.tip(); ins=[(W_.kd,i) for W_ in wi for i in W_.ins][:f.n]; k=R.random()<.5
        s.fin(t,Pl(f,mk_m(f),0,0,tuple(Op(kd,*i[1:7]) if i.real else None for kd,i in ins),0,wi,0),s.anc(t),wi[0].cap-R.randint(-1,5)//2,{J:i.s if k else s.z() for J,(_,i) in enumerate(ins)},{g:(W_.seat.Y,W_.seat.uw,W_.seat.k) for g,W_ in enumerate(wi)},{**s.aps[p],**fa})
    def foreign(s):
        R=s.R; t=s.tip(); r=rule(t,t.t); co=[x for x in t.utxo.items() if x[1][3]<=t.t and x[1][1]>30]
        if not co: return
        k,v=R.choice(co); both=R.random()<.25; mk=None
        c=[(o,f) for o in s.objs[-6:] for _,f,_ in o.forms if f.tp and f.tp[1] and f.tp[1][0][1]>30]
        if c and R.random()<.5: mk,f=R.choice(c); k,v=(mk_m(f),0),f.tp[1][0]+(0 if f.tp[0] else t.t+1,0); both=False
        n=R.randint(2,3); outs=[]; tot=v[1]; seen=[f for o in s.objs[-6:] for _,f,_ in o.forms]; C=C_(n)
        for J in range(1,n):
            x=s.string()[0]; y=R.choice([0,40,tot//3]); tot-=y; ow=[H('ow',c[2],c[0]) for c in s.pcs]+[h[0] for h in s.han]+[o for _,j in s.jobs for o in j[1][0].ow]+[s.z()]
            outs.append(('s',x,y,('z','z')) if isinstance(x,Str) and R.random()<.8 else ('f',R.choice(ow),R.choice(R.choice(seen).parts) if seen else (1,0),y))
        q=Req(0,None,'pA',r.name,0,n,min(C,r.Rs),-v[1],0,((k+(v[2],),),()),(),(None,)*n,tuple(outs),tot,r.pr*20,LB-1,s.z(),tuple(s.z() for _ in range(C)),(0,)+(None,)*(C-1),0,0,0,())
        for ov in ((),((('part',1),(1,s.z())),),(('part0',(lambda p: (p[0],p[1][:2]+((s.z(),p[1][2][1]),)) if isinstance(p[1],tuple) and isinstance(p[1][2],tuple) and R.random()<.5 else p)(R.choice(seen).parts[0]) if seen else (1,0)),))[:R.choice([1,2,3])]:
            P=build(q._replace(over=ov),s.ZF,fkd(s.ZF)); kk=s.z(); js=[i.s for _,j in s.jobs for i in j[1][0].ins if not i.real]
            s.fin(t,P,t.t if both else s.anc(t),q.cap,{J:R.choice(js) if js and J==0 and R.random()<.4 else s.z() for J in range(n)},{g:(Fk(s.zz),0,kk) for g in range(C)},{g:aprove(r.name,P.m,g,s.zz,kk,s.z()) for g in range(q.R)})
            if both and s.objs and passes(t,s.objs[-1]): s.post(t,close(t,s.objs[-1]),-1)
        if mk: s.objs.append(join(mk,s.objs[-1]))
    def corrupt(s):
        R=s.R; t=s.tip(); r=rule(t,t.t); sh=R.random()<.5; nm=('m','y') if sh else ('s',1); sd=s.W.seedof(0,nm); e=entry(sd,'y') if sh else None; b=Bid('b0',r,*BID['b0'])
        if sh: e[0].rnd=1; s.ZF.lv[0].rnd=2; ro=Ros('y',2,(e,(s.ZF.lv[0],0)))
        F=shared(ro) if sh else solo(sd,1); lb=s.z(); G(F.vr,'i','pA',lb).rnd=0; s.zs.append(mkstr(F,'pA',lb)); fl=lambda: ('f',s.z(),(1,0),0)
        q=Req(None if sh else 1,ro if sh else None,'pA',r.name,b,3,2,0,0,None,(),(Inp('pA','a',lb,s.z(),50,s.z(),0),None,None),(fl(),fl()),50,40,9,s.z(),(s.z(),s.z()),(0,1 if sh else None),0,s.kr[0],0,())
        s.V.append(('dev',(e,F.vr,Fk(kz(sd,nm)),UW,s.zs[-1],Approve(sd,q),Approve(sd,q._replace(cap=41)))))
    def keeper(s,ms,rd):
        s.V.append(('keep',ms))
        if s.kk==4+rd: raise Bad('a path that does not climb')
        y=s.kr[s.kk] if s.kk<2 else s.kr[rd-1] if s.kk==3 else H('root' if rd==1 else 'root2',s.dp,*ms) if s.kk==4 else H('zr',*ms); return y if all([s.kp.setdefault((y,rd,s.dp,i),m) is m for i,m in enumerate(ms)]) else H('zr',*ms)     # a root binds one message a place
    def carry(s):
        R=s.R; t=s.tip(); k=R.randrange(10); r=rule(t,t.t); y=None
        if k==0 and s.objs:
            o=R.choice(s.objs[-6:]); c=c_take(t,o)
            if c and R.random()<.5: o=c_cut(c,[R.randint(0,3)]).o if R.random()<.6 or r.stage=='Q' else c_merge(r,[c],[(r.Ks[-1],1,[0])],R.randint(0,1),0,None)[0].o
            y=s.do('Take',o,t) if o.forms else None
        if not s.hs: k=-1
        else:
            c=s.hs[-10:]
            if R.random()<.8: c=[h for h in c if s.do('Seal',h,t) is not None] or c
            if k in (6,7) and R.random()<.8: c=[h for h in c if s.W.ntops(h)==1 and h not in s.rc] or c
            a,b=R.choice(c),R.choice(c)
        if k in (1,2): y=s.do('Join',a,b,t)
        if k==3: y=s.do('Cut',a,[R.randint(0,3) for _ in range(R.randint(1,2))],t)
        if k in (4,5):
            if s.sl and R.random()<.4: hs,sp,pg,dp,kp=R.choice(s.sl[-3:]); j=R.randrange(7); hs,sp,pg,dp=[(hs,sp,pg,dp),(hs[::-1],sp[::-1],pg,dp),(hs[:1],sp[:1],pg,dp),(hs,sp,1-pg,dp),(hs,sp,pg,2),(hs,[(r.Ks[-1],)+x[1:] for x in sp],pg,dp),(hs[:-1]+[a],sp,pg,dp) if s.W.ntops(a)==s.W.ntops(hs[-1]) else (hs,sp,pg,dp)][j]
            else:
                hs=[a,b][:R.randint(1,2)]; sp=[]; pg=0; dp=1; kp=R.random()<.2
                for h in hs: m=s.W.ntops(h); sh=3 if m>1 or R.random()<.5 else 1; ix=R.sample(range(m),min(m,sh)); sp.append((R.choice([step(r,era(r,t.t)) or 6]*3+list(r.Ks)),sh,ix+[None]*(sh-len(ix))))
            if R.random()<.5: j=R.randrange(len(hs)); hs=[s.tw.get(h,h) if i==j else h for i,h in enumerate(hs)]
            s.kk=R.randrange(7); s.dp=dp; x=s.do('Merge',hs,sp,pg,dp,s.keeper if kp else None,t)
            if x: s.hs+=x; s.mo+=x; s.sl.append((hs,sp,pg,dp,kp))
        if k==6 and s.mo:
            a,b=R.choice(s.mo[-5:]),R.choice(s.mo[-5:])
            a,b=[h if x is None else x for h in (a,b) for x in [s.do('Cut',h,[R.randint(0,3)],t) if R.random()<.6 else None]]
        if k in (6,7): y=s.do('Unite',a,b,t)
        if k==8:
            o=s.got(s.do('Publish',a))
            if a in s.rc: s.told.add(s.rc[a])
            if R.random()<.4:
                y=s.do('Take',o,t)
                if y is not None: s.tw[a]=y
        if k==9:
            x=s.do('Seal',a,t)
            if x is not None and R.random()<.1*s.pw+.1: s.post(t,s.do('Publish',x))
        if y is not None: s.hs.append(y)
    def post(s,t=None,b=None,mint=0,take=None):
        R=s.R; t=t or s.tip()
        if b is None:
            o=NOOBJ
            for x in R.sample(s.objs[-8:],min(len(s.objs),4)):
                if passes(t,join(o,x)): o=join(o,x)
            b=close(t,o)
            if R.random()<.05 and s.objs: b=b._replace(forms=b.forms+s.objs[-1].forms)
        mi=[(R.choice(s.han) if R.random()<.9 else (R.choice(s.han)[0],s.z()))+(R.choice([40,48]),) for _ in range(mint or R.choice([0,0,1]))]
        for _,f,_ in b.forms:
            if f.a not in s.hp:
                for p in s.pl:
                    if f.a==(s.W.pll[p]['P'].f.a if isinstance(s.W,Real) else s.W.sim.P.get(s.W.op('plan',p),[f._replace(a=0)])[0].a): s.hp[f.a]=p
        n=s.do('Post',t,b._replace(mints=tuple(mi),take=take))
        if n: s.tips.append(n)
    def run(s,N):
        R=s.R; s.pw=R.choice([5,8,12] if OPT.get('branches') else [1,3,8])
        for i in range(4): s.show(s.addr('h')); s.addr()
        for i in range(4): s.post(s.tips[-1],None,4,tuple((s.zk,R.randint(40,110)) for _ in range(3*(i<3))))      # the first coinbases fund Z's clear key
        for i in range(N):
            R.choices([s.addr,s.show,s.tellm,s.scan,s.plan,s.release,s.reprove,s.foreign,s.corrupt,s.carry,s.post],[3,4,8,5,14,10,6,5,1,44,s.pw] if not OPT.get('open') else [3,4,12,8,14,14,14,5,3,16,9])[0]()
            if s.tips[-1].t>22: break
class Res: pass
def play(seed,N=130):
    OFF.add('A.depkey'); OPT['sl']=1; PT.clear(); o=Res(); o.win=set(); o.why=''; a=Z(seed,Real); a.run(N); pa=pattern(a.V)
    if OPT.get('branches'): rr=a.tips[0].rules; w.cnt['two branches']+=len(a.brs)>1; w.cnt['both stages']+=len({rr[i].stage for i in a.brs})>1
    b=Z(seed,Ideal); err=None
    try: b.run(N)
    except Halt as e: err=('halt',str(e))
    except Exception as e:
        import traceback; err=('crash',traceback.format_exc()[-300:])
    k=min(len(a.V),len(b.V))
    for i in range(k):
        x,y=a.V[i],b.V[i]
        if x[0]!=y[0] or (x[1] is None)!=(y[1] is None) or (isinstance(x[1],(int,bool)) and x[1]!=y[1]) or (x[0]=='Post' and x[1][1]!=y[1][1]): o.win.add('bit '+x[0]); o.why=(i,x[0],y[0],y[1] is None); return o
    if err: o.win.add(err[0]); o.why=err[1]; return o
    pb=pattern(b.V); w.cnt['moves']+=k
    for i in range(k):
        if pa[i]!=pb[i]: o.win.add('view '+a.V[i][0]); o.why=diff(pa[i],pb[i]); return o
    return o
