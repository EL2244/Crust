# adversary: world, requests, rings, covers
from events import *
import ledger
def base(stage,Rs=2,cap=CAP): return mkrule(None,0,stage,1,3,tuple(range(4,29,4)),5,(1,3,6),Rs,1,12,cap)
def branch(R,par,t0):
    if R.random()<.5: g0,L,cu,dp=par.g0,par.Lam,par.cuts,par.depth
    else:
        g0,L=R.randint(0,2),R.randint(1,4); cu=[c for c in par.cuts if c<t0]; dp=par.depth+(R.random()<.3)
        while len(cu)<FMAX: cu.append(max(t0,(cu[-1] if cu else 0)+(g0+L if on('B.gap') else 1))+R.randint(0,1))
    return mkrule(par,t0,'M' if par.stage=='M' or R.random()<.7 else 'Q',g0,L,tuple(cu),dp,R.choice([(1,3,6),(2,4,6),(6,)]),R.choice([1,2,3]),R.choice([1,1,2]) if on('B.pr') else 0,12,par.cap)
class World:
    def __init__(s,seed,allknown=False,stage=None,nbr=None):
        reset(seed); ledger._lc.clear(); s.R=R=random.Random(seed*7+1); w.canon={}; w.cnt=getattr(w,'cnt',None) or collections.Counter()
        s.hon=[new('H') for _ in range(3)]; s.rev=[new('A') for _ in range(2)]; s.all=allknown
        names=R.random()<.3
        w.inH=lambda sd,nm: not allknown and sd in s.hon and not (names and nm in (('s',1),('m','y')) and sd is s.hon[2])
        rs=[base(stage or R.choice('QMM'),R.choice([1,2,2]),CAP if R.random()<.6 and not OPT.get('tight') else Cap(R.randint(30,70),R.randint(2,5),R.randint(1,3),1,R.randint(2,5),R.randint(25,60),4) if OPT.get('tight') else Cap(R.randint(52,90),R.randint(4,5),R.randint(2,3),1,4,R.randint(55,75),4))]
        for _ in range(R.choice([0,1,2]) if nbr is None else nbr): rs.append(branch(R,rs[-1],rs[-1].t0+R.randint(1,9)))
        s.ak=H('cpk',new('ak'))
        s.tip=start(tuple(rs)); s.tips=[s.tip]; s.pool=[]; s.k=0; s.win=set(); s.own=[]; s.plant=[]; s.ext=[]; s.raw={}
        s.z=new('z'); s.AF=File(1,(leaf(Fk(s.z),0),),new('vr')); s.raw[s.AF.lv[0]]=(s.z,0); s.ros=[]; s.founded=[]
        for nm,mem,t in (('x',s.hon[:2]+s.rev[:1],2),('y',s.hon+s.rev[:1],R.choice([2,3,4])),('v',s.hon[:1]+s.rev,R.choice([2,3]))):
            ent=[entry(m,nm) if m in s.hon else (entry(m,nm)[0],new()) for m in mem]      # a hostile member picks its part
            if R.random()<.3 and len(ent)<PL: ent.append((leaf(Fk(kz(mem[0],('m',nm))),new()),new()))    # honest Y, other uw
            ro=Ros(nm,t,tuple(sorted(ent,key=lambda e:e[0].rnd))); s.ros.append(ro); s.founded.append(ro)
        z=new(); lf=leaf(Fk(z),1); s.raw[lf]=(z,1); e=entry(s.hon[0],'x')
        s.ros.append(Ros('x',2,tuple(sorted([e,(lf,new())],key=lambda e:e[0].rnd))))      # false roster
        s.bad=[Ros('x',1,(e,)),Ros('x',2,(e,e)),Ros('x',2,(e,(pad(1),0),(lf,1))),Ros('x',3,s.ros[-1].ent),Ros('x',2,s.ros[-1].ent[::-1]),Ros('x',2,tuple((a,new()) for a,_ in s.ros[0].ent))]
        s.srcs=[('s',sd,a) for sd in s.hon+s.rev[:1] for a in SOLO]+[('r',r) for r in s.ros]*2+[('s',s.hon[0],3),('s',s.hon[0],4)]+[('r',r) for r in s.bad]
        s.strs=[];s.hans=[]
        for _ in range(14): s.addr()
    def bid(s,r,full=False): return Bid('b0',r,('pA','pB'),('pA','pB')) if full or s.R.random()<.7 else s.R.choice([Bid('b1',r,('pA',),('pA',)),Bid('b2',r,('pA','pB'),('pB',))])
    def file(s,src): return shared(src[1]) if src[0]=='r' else solo(src[1],src[2])
    def owner(s,lf,nm):
        for sd in s.hon+s.rev:
            if kleaf(sd,nm) is lf: return sd
    def addr(s):
        R=s.R; src=R.choice(s.srcs); h=R.random()<.4; par=R.choice(['pA','pB']); b=s.bid(s.tip.rules[0]); lab=R.choice([new('lb'),'L0'])
        if src[0]=='s': o=Addr(src[1],b,par,lab,acct=src[2],handle=h)
        else:
            ro=src[1]; p=R.randrange(len(ro.ent)); sd=s.owner(ro.ent[p][0],('m',ro.name))
            o=sd and Addr(sd,b,par,lab,Xb=ro,pl=p,ta=tau(sd,ro.name,Wd(ro,ro)),handle=h)
        if not o and R.random()<.5: o=(mkhan if h else mkstr)(s.file(src),par,lab)       # holders of vr compute strings
        if o: (s.hans if h else s.strs).append(o)
    def notes(s,F,st,live=True):
        c=ScanF(F,st,list(PARS))
        for x in c: w.canon[o_cm(x.o)]=x.o
        return [x for x in c if x.live or not live]
    def anchor(s,st,lo=0):
        c=[l for l in range(lo,st.t+1) if citable(st,st.t,l)]
        return s.R.choice(c) if c and s.R.random()<.9 else s.R.randint(0,st.t)
    def filler(s,par='pA'): return ('f',s.R.choice([new('ow'),0]),(PARS[par],(new(),H('ct',new(),new()),new())),0)
    def req(s,src,st,dep=False):
        R=s.R; F=s.file(src); r=rule(st,st.t); t=F.t; c=[] if dep else s.notes(F,st,R.random()<.85)
        if not c and not dep: return None
        c=R.sample(c,min(len(c),R.randint(1,3))); n=max(2,2*t-1,len(c))+R.choice([0,0,1,2]); n=min(n,NMAX-1); C=C_(n)
        ins=[x.inp for x in c]+[None]*(n-len(c)); R.shuffle(ins); tot=sum(x.o.v for x in c); ti=[];cv=[];to=[]
        if src[0]=='s' and (dep or R.random()<.2):
            co=[(k,v) for k,v in st.utxo.items() if v[0] in (clear(src[1],src[2]),s.ak) and v[3]<=st.t]; R.shuffle(co)
            for k,v in co[:R.randint(1,2)]: ti.append(k+(v[2],)); cv.append(v[:2])
        tot+=sum(v for _,v in cv); par=R.choice(['pA','pB']); Rr=max(t,min(C,r.Rs)); Rr=min(C,Rr+(R.random()<.2))
        if R.random()<.25: to.append((R.choice([s.ak,clear(s.hon[0],0)]),R.randint(0,max(0,tot//3))))
        tot-=sum(v for _,v in to); outs=[]
        for J in range(1,n):
            if R.random()<.6 and s.strs: v=R.randint(0,max(0,min(tot//2,VB-1))); tot-=v; outs.append(('s',R.choice(s.strs),v,(R.choice('ab'),R.choice('ab'))))
            else: outs.append(s.filler(par))
        tp=(tuple(ti),tuple(to)) if ti or to else None
        fl=r.pr*fbytes(n,Rr,1,tp,[n]+[o[2][0] if o[0]=='f' else PARS[o[1].par] for o in outs])
        pl=R.sample(range(len(F.lv)),min(t,len(F.lv))); gs=R.sample(range(Rr),len(pl)) if len(pl)<=Rr and not dep else range(len(pl)); se=[None]*C
        for g,p in zip(gs,pl): se[g]=p
        return Req(src[2] if src[0]=='s' else None,src[1] if src[0]=='r' else None,par,r.name,s.bid(r),n,Rr,sum(v for _,v in to)-sum(v for _,v in cv),R.choice([0,0,0,st.t+2]),tp,tuple(cv),tuple(ins),tuple(outs),tot,R.randint(fl,max(fl,min(tot,fl+4))),st.t+R.randint(0,5),(R.choice([new('r'),'R1']),R.choice([new('r'),'R0'])) if not OPT.get('narrow') else R.choice([new('r'),'R0']),tuple(new('th') for _ in range(C)),tuple(se),0,new('k'),fkd(s.AF),())
    def mut(s,q,st,k=None):
        R=s.R; C=C_(q.n); J=R.randrange(q.n); g=R.randrange(C) if k not in (19,20,21) else C-1; J=max(J,k==22); o=list(q.outs); i=list(q.ins); se=list(q.seats); j=R.randrange(q.n-1); d=R.choice([1,-1,3,MOD,-VB,VB])
        real=[x for x in range(q.n) if i[x]]; dum=[x for x in range(q.n) if not i[x]]; k=R.randrange(34) if k is None else k; ov=lambda a,b: q._replace(over=q.over+((a,b),))
        if k==0: return q._replace(w=q.w+d)
        if k==1: return q._replace(cap=R.choice([0,q.cap-1,q.cap+3,q.w,q.w+1,VB]))
        if k==2: return q._replace(lmax=R.choice([0,q.lmax+4,LB,LB-1]))
        if k==3: return q._replace(R=R.randint(0,C+1))
        if k==4: return q._replace(exp=R.choice([0,1,st.t+9]))
        if k==5: return q._replace(par=R.choice(['pA','pB','pX']))
        if k==6: return q._replace(br=R.choice(st.rules).name,bid=s.bid(R.choice(st.rules)))
        if k==7: o[j]=('s',R.choice(s.strs),o[j][2] if o[j][0]=='s' else 0,('c','d')); return q._replace(outs=tuple(o))
        if k==8 and o[j][0]=='s': o[j]=o[j][:2]+(o[j][2]+d,o[j][3]); return q._replace(outs=tuple(o),w=q.w-d)
        if k==9 and o[j][0]=='f': o[j]=('f',H('ow',new(),mkpk(fkd(s.AF),1,1)),o[j][2],R.choice([0,2])); return q._replace(outs=tuple(o),w=q.w-o[j][3])
        if k==10 and real and dum: i[dum[0]]=i[real[0]]; return q._replace(ins=tuple(i),w=q.w+i[real[0]].v)
        if k==11 and real: x=i[real[0]]; i[real[0]]=None; return q._replace(ins=tuple(i),w=q.w-x.v)
        if k==12: R.shuffle(i); return q._replace(ins=tuple(i))
        if k==13: se[g]=R.choice([None,0,1,2,3]); return q._replace(seats=tuple(se))
        if k==14: R.shuffle(se); return q._replace(seats=tuple(se))
        if k==15: return q._replace(g=g)
        if k==16: return q._replace(r=(new(),q.r[1]) if isinstance(q.r,tuple) else new())
        if k==17: return ov('ow0',H('ow',new(),mkpk(fkd(s.AF),2,2)))
        if k==18: return ov('sm',R.choice([1,MOD]))
        if k==19 and g: return ov(('w',g),R.randint(0,3))
        if k==20 and g: return ov(('cap',g),R.randint(1,300))
        if k==21 and g: return ov(('lmax',g),R.choice([0,LB,q.lmax+1]))
        if k==22 and J: return ov(('part',J),s.filler()[2] if R.random()<.5 or q.par not in PARS else mkpart(R.choice(s.strs),new(),40,('e','e'),mkal(s.plan(s.cur,q).f.a,J//2),J)[0])
        if k==23: return ov('part0',(q.n,(new(),new(),new())))
        if k in (24,25) and dum and (s.plant or s.own):
            x=R.choice(s.plant+s.own); i[dum[0]]=Inp('pA','a',0,*x[3:]); q=q._replace(ins=tuple(i),w=q.w+x.v,over=q.over+((('keys',dum[0]),x[1:3]),))
            return q._replace(over=q.over+((('kd',dum[0]),x.kd),)) if k==24 else q
        if k==26 and q.tp: ti,to=q.tp; return q._replace(tp=(ti,tuple((s.ak,v) for _,v in to)+((s.ak,0),)))
        if k==27: ti,to=q.tp or ((),()); return q._replace(tp=(ti,to+((s.ak,2),)),vbal=q.vbal+2*R.randint(0,1),w=q.w-2*R.randint(0,1))
        if k==28:
            co=[(a,v) for a,v in st.utxo.items() if v[3]<=st.t]
            if co: a,v=R.choice(co); ti,to=q.tp or ((),()); b=R.randint(0,1); return q._replace(tp=((a+(v[2],),)+ti,to+((s.ak,v[1]),)*b),cv=(v[:2],)+q.cv,vbal=q.vbal-v[1]*(1-b),w=q.w+v[1]*(1-b))
        if k==29 and q.cv: return q._replace(cv=((q.cv[0][0],q.cv[0][1]+1),)+q.cv[1:],vbal=q.vbal-1,w=q.w+1)
        if k==30 and o[j][0]=='s': o[j]=('s',o[j][1]._replace(**{R.choice(['pk','ek','lb','sa']):new()}),)+o[j][2:]; return q._replace(outs=tuple(o))
        if k==31 and o[j][0]=='s': o[j]=('s',o[j][1]._replace(par='pA' if o[j][1].par=='pB' else 'pB'),)+o[j][2:]; return q._replace(outs=tuple(o))
        if k==32: return q._replace(kd=fkd(s.file(R.choice(s.srcs))),acct=q.acct if q.ros else R.choice(SOLO+(3,4,4)))
        if k==33 and real:
            c=[x.inp for x in s.notes(shared(q.ros) if q.ros else solo(s.cur,q.acct),st) if x.inp not in i]
            if c: x=R.choice(c); dv=x.v-i[real[0]].v; i[real[0]]=x; return q._replace(ins=tuple(i),w=q.w+dv)
        return q
    def replies(s,P,q,sd0,r,call=True):
        """g -> Ent or (Y,uw,k,d,body): devices asked, own keys proved directly"""
        rep={}; dep=not any(P.os); F=s.AF if dep else P.F; nm=('m',q.ros.name) if q.ros else ('s',q.acct)
        for g,p in enumerate(q.seats):
            if p is None or p>=len(F.lv): continue
            lf=F.lv[p]; sd=s.owner(lf,nm); k=new('k')
            if lf in s.raw or (sd and (s.all or sd in s.rev) and s.R.random()<.5):
                z,u=s.raw.get(lf) or (kz(sd,nm),UW); rep[g]=(Fk(z),u,k)+aprove(r.name,P.m,g,z,k,new())
            elif sd and call and Approve(sd,q._replace(g=g,k=k,bid=q.bid if s.R.random()<.7 else s.bid(q.bid.br,True))) and w.log[-1].reply: rep[g]=w.log[-1]
        return rep
    def flat(s,rep,R_,C,br,m):
        se={};ap={}
        for g in range(C):
            y=rep.get(g)
            if isinstance(y,Ent): y=(Fk(kz(y.sd,y.nm)),UW,y.q.k)+y.reply
            if y is None: z,k=new(),new(); y=(Fk(z),0,k)+aprove(br,m,g,z,k,new())
            se[g]=y[:3]; ap[g]=y[3:]
        for g in range(C,R_): ap[g]=ap[0]
        return se,ap
    def sigs(s,st,tp,m):
        o=[]
        for a in (tp[0] if tp else ()):
            ow=st.utxo.get(a[:2],(0,))[0]; x=H('sig',ow,m); o.append(x)
            if ow is s.ak: w.sigs.add(x)
        return o
    def obj(s,f,x,wits,ap,free=None):
        s.k+=1; pr=provef(x,wits,new(),free)
        if pr is None:
            st=[];bd={}
            for u in range(-(-len(wits)//SH)):
                d,b=commit(x,u,{g:(new(),s.tied(x,g),ap[g][1].pc if g<f.R else new(),new()) for g in range(len(wits)) if g//SH==u}); st.append((('s',u),d)); bd.update(b)
            pr=st,bd
        return release(s.k,f,pr[0],pr[1],ap)
    def tied(s,x,g):
        a=[slot(x,g,j) for j in (0,1)]; return (tuple(y[1].a[0] for y in a),tuple(y[2].a[0] if x.p else 0 for y in a),x.f.a[g].a[0],x.f.a[g-1].a[0],0)
    def blocks(s,st,o):
        r=rule(st,st.t); b=close(st,o,force=True)
        if not b: return
        yield b; yield b._replace(seals=())
        if r.stage!='M': return
        c=joint(st,o.forms)
        for mode in range(4):
            y=o
            for t in o.tops:
                if isinstance(t,Node): continue
                i=y.tops.index(t); ty=(r.name,c[t[1:]].x.K,1)
                if mode==1:
                    ch=child(y,c,t); n,bd=mknodes([(ty,[ch[:4]+(None,None,new())])])[0]; n=n._replace(slots=(n.slots[0]._replace(ch=t),)); m=dict(y.mat); m[nname(n)]=bd; m[('head',)+t[1:]]=head(m[('full',)+t[1:]][0]); y=Obj(y.forms,y.tops[:i]+y.tops[i+1:]+(n,),m)
                else: y=merge(st,[y],[(ty,[i])])[0]
                if mode==2: h=y.mat[('head',)+t[1:]]; y.mat[('head',)+t[1:]]=h._replace(ports=s.tied(c[t[1:]].x,t[2]))
            if mode<3: yield close(st,y,force=True)
            nt,it=items(y)
            for drop in ('head','top'):
                I=[i for i in it if i[0]!=drop]; se=[seal(r,[i],[a],[m]) for i,a,m in zip(I,*resolve(y,c,nt,I))]
                if all(se): yield Block(y.forms,(),None,tuple(nt),roots(nt),tuple(se))
    def push(s,st,o):
        for b in s.blocks(st,o):
            n=ok(st,b)
            if n: s.adopt(n); return n
    def adopt(s,n):
        s.tip=n; s.tips.append(n)
        if n.blk.forms or n.blk.take or (n.t>MD and n.mints[n.t-1-MD]):
            v=events(n); s.win|={x for x in v if not s.all or x[:3] in ('Sup','Dbl','Dev','Los')}
