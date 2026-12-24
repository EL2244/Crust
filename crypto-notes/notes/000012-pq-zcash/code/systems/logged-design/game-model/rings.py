# free rings: the adversary proves what it can, on any witness
from adversary import *
class Ring(World):
    def mk(s,st,os_,F,vo,fee,l,R_,tp=None,vbal=0,ows=None):
        n=len(os_); C=C_(n); oo=list(os_)+[None]; v=list(vo)+[0]; ows=list(ows or [None]*n)
        s.outk=[x or (fkd(s.AF),new(),new(),new()) for x in ows]; ow=[H('ow',x[3],mkpk(*x[:3])) for x in s.outk]+[0]
        G_=[dict(kd=fkd(F),sf=fseat(F),ins=oo[2*g:2*g+2],vo=v[2*g:2*g+2],w=v[2*g]+(fee if g==0 else 0),cap=min(fee+3,fee+v[0]) if g==0 else 0,on=False,ps=0,z=new(),uw=0,k=new(),th=new(),ow=ow[2*g:2*g+2],s=[new(),new() if 2*g+1<n else 0],dv=[0,0],b=[None,None],free={},Y=None) for g in range(C)]
        return dict(n=n,C=C,R=R_,tp=tp,vbal=vbal,fee=fee,l=l,G=G_,ringof=[list(range(C))],nf={},cmv={},acc0=0,rem0=None,lie={},st=st)
    def seat(s,g,F,p,nm=None):
        lf=F.lv[p]; sd=s.owner(lf,nm); g['on']=True; g['ps']=p
        if lf in s.raw: g['z'],g['uw']=s.raw[lf]
        elif sd and (s.all or sd in s.rev): g['z'],g['uw']=kz(sd,nm),UW
        elif sd: g['Y'],g['uw']=Fk(kz(sd,nm)),UW; g['free']['pc']=Lk(g['k'],Fk(g['z']))
    def make(s,p,st):
        r=rule(st,st.t); ps=p['st']; l=p['l']
        if l>ps.t: return None
        e=idx(r,l); pb=pbit(r,l); n,C,G_=p['n'],p['C'],p['G']; ls=leafset(ps.rs[l]); prev={}
        for cyc in p['ringof']:
            sm=0; a=p['acc0']; rm=G_[cyc[0]]['sf'][2] if p['rem0'] is None else p['rem0']
            if cyc[0]: rm=0
            for i,g in enumerate(cyc):
                d=G_[g]; prev[g]=cyc[i-1]; L=p['lie'].get(g,{}); a=L.get('acc_',a); rm=L.get('rem_',rm) if g else rm
                sm=(sm+sum(o.v for o in d['ins'] if o)+sum(d['dv'])-d['vo'][1]-d['w']-(p['vbal'] if g==0 else 0))%MOD
                if d['on']: a|=1<<d['ps']; rm//=2
                a=d.get('acc',a); rm=d.get('rem',rm); d.update(sm=sm if i<len(cyc)-1 else 0,acc=a,rem=rm,gap=sm)
        for g,d in enumerate(G_):
            d['D']=mkD(d['ow'][0] if g==0 else 0,d['w'],d['cap'],l,tid(p['tp']),*[o_c(o) if o else d['free'].get(('c',j),0) for j,o in enumerate(d['ins'])])
            d['B']=mkB(d['th'],d['sm'],d['acc'],d['rem'],d['D'],d['kd'],n,g)
        A=tuple(name(d['B']) for d in G_); wits=[]; cm=[]; nf=[[],[]]
        for g,d in enumerate(G_):
            q=G_[prev[g]]; L=dict(th_=q['th'],sm_=q['sm'],acc_=q['acc'],rem_=q['rem'],Ds=q['D']); L.update(p['lie'].get(g,{})); ins=[]
            if L['sm_']=='fit': L['sm_']=(q['sm']-d['gap'])%MOD
            d['free'].setdefault('kd_',q['kd'])
            for j,o in enumerate(d['ins']):
                if o:
                    b=[b for b in range(3*BB) if wd(o_cm(o),b,1) in ls]; ins.append(In(True,*o[1:],d['b'][j] if d['b'][j] is not None else (b[0] if b else e),0)); d['free']['kd',j]=o.kd
                else: ins.append(In(False,0,0,0,d['dv'][j],0,0,e,d['s'][j]))
                if 2*g+j<n:
                    cm.append(mkcm(d['ow'][j],mkal(A,g),j,p['cmv'].get(2*g+j,d['vo'][j])))
                    for x in (0,1):
                        y=p['nf'].get(2*g+j) or d['free'].get(('o',j)) or (d['free'].get('s') if o else None) or o or d['s'][j]
                        nf[x].append(name(o_y(y,e+x) if isinstance(y,Op) else d_y(y,e+x)))
            wits.append(Wit(d['kd'],d['th'],d['sm'],d['acc'],d['rem'],L['th_'],L['sm_'],L['acc_'],L['rem_'],L['Ds'],d['w'],d['cap'],l,tuple(d['ow']),tuple(d['vo']),Seat(*d['sf'],d['on'],d['Y'] or Fk(d['z']),d['uw'],d['ps'],d['k']),tuple(ins),0,0))
        f=Form(r.name,n,p['R'],p['vbal'],0,p['tp'],A,tuple(cm),tuple((1,new()) for _ in range(n)),l,p['fee'],tuple(nf[0]),tuple(nf[1]) if pb else None,())
        m=mk_m(f); f=f._replace(sigs=tuple(s.sigs(st,p['tp'],m))); x=stm(ps,f,r)
        if x.K is None: return None
        ap={g:G_[g].get('ap') or aprove(r.name,m,g,G_[g]['z'],G_[g]['k'],new()) for g in range(min(C,p['R']))}
        o=s.obj(f,x,wits,ap,{g:d['free'] for g,d in enumerate(G_)})
        s.made=[Op(*k,p['cmv'].get(J,G_[J//2]['vo'][J%2]),mkal(A,J//2),J%2) for J,k in enumerate(s.outk)]; return o
    def plain(s,st,os_,F,n,l,tp=None,took=0,ows=None,R_=None):
        r=rule(st,st.t); os_=list(os_)+[None]*(n-len(os_)); C=C_(n); R_=R_ or max(min(F.t,C),min(C,r.Rs))
        fee=r.pr*fbytes(n,R_,pbit(r,l),tp,[1]*n); tot=sum(o.v for o in os_ if o)+took-fee; v=[0]*n
        if tot<0: return None
        for J in range(1,n): v[J]=s.R.randint(0,min(tot,VB-1))//2; tot-=v[J]
        v[0]=tot; return s.mk(st,os_,F,v,fee,l,R_,tp,-took,ows)
    def fire(s,p,st):
        o=s.make(p,st); n=o and s.push(st,o)
        if n:
            for x in s.made: w.canon[o_cm(x)]=x; (s.own if x.kd is fkd(s.AF) else s.plant).append(x)
        return n
    def under(s,st,l,L,live=True):
        ls=leafset(st.rs[l]); return [o for o in L if any(wd(o_cm(o),b,1) in ls and islive(st,o,b)==live for b in range(FMAX+1))]
    def deposit(s,st):
        R=s.R; co=[(k,v) for k,v in st.utxo.items() if v[0] is s.ak and v[3]<=st.t]
        if not co: return
        k,v=R.choice(co); n=R.randint(2,4); ows=[(fkd(s.file(R.choice(s.srcs))),new(),new(),new()) if R.random()<.4 else None for _ in range(n)]
        p=s.plain(st,[],s.AF,n,s.anchor(st),((k+(v[2],),),()),v[1],ows)
        if p:
            s.seat(p['G'][0],s.AF,0)
            if s.fire(p,st) and R.random()<.5:      # the same ring again, on another coin of the same value or none
                st=s.tip; co=[(k2,v2) for k2,v2 in st.utxo.items() if v2[0] is s.ak and v2[1]>=v[1] and v2[3]<=st.t]
                if co:
                    k2,v2=R.choice(co); p['tp']=((k2+(v2[2],),),((s.ak,v2[1]-v[1]),) if k2!=k else ()); p['st']=st
                    if k2!=k:
                        g=p['G'][0]; d=rule(st,st.t).pr; p['fee']+=d; g['vo'][0]-=d
                    for g in p['G']: g['s']=[new(),new() if g['s'][1] else 0]
                    s.fire(p,st)
    def inflate(s,st,k):
        R=s.R; l=s.anchor(st); c=s.under(st,l,s.own)
        if not c: return
        n=R.randint(2,5) if k!=12 else 18; p=s.plain(st,[R.choice(c)],s.AF,n,l)
        if not p: return
        G_=p['G']; s.seat(G_[0],s.AF,0); g=G_[0]; z=G_[-1]; C=p['C']
        if k==0: pass
        elif k==1: g['vo'][1]+=5
        elif k==2: g['vo'][1]+=5; p['lie'][C-1]={'sm_':'fit'}
        elif k==3: g['vo'][1]-=MOD*R.randint(0,1)+g['vo'][1]+5; g['vo'][0]+=9; g['w']+=9; g['vo'][1]=sum(o.v for o in g['ins'] if o)-g['w']-sum(sum(x['vo']) for x in G_[1:])+MOD*R.randint(0,1)
        elif k==4: g['vo'][0]+=5
        elif k==5: p['cmv'][R.randrange(n)]=200
        elif k==6: g['dv'][1]=5; g['vo'][1]+=5
        elif k==7: g['ins'][1]=x=R.choice([Op(fkd(s.AF),new(),new(),new(),7,new(),0)]+s.ext[-1:]*3); g['vo'][1]+=x.v
        elif k==8: p['vbal']=MOD; p['tp']=((),((s.ak,MOD),)); d=rule(st,st.t).pr; p['fee']+=d; g['cap']+=d; g['vo'][0]-=d
        elif k==9: p['vbal']=-5; g['vo'][1]+=5
        elif k==10: p['vbal']=-5; p['tp']=((),((s.ak,-5),)); d=rule(st,st.t).pr; p['fee']+=d; g['cap']+=d; g['vo'][0]-=d; g['vo'][1]+=5
        elif k==11: g['vo'][0]+=p['fee']+3*R.randint(0,1); p['fee']=g['w']-g['vo'][0]
        elif k==12:
            x=MOD
            for d in G_:
                for j in (0,1):
                    a=min(x,VB-1-d['vo'][j]-(p['fee'] if d is g and not j else 0)); d['vo'][j]+=a; x-=a; d['w']+=a*(1-j)
        elif k==13 and n>2: s.outk[2]=s.outk[0]; G_[1]['ow'][0]=g['ow'][0]; a=g['vo'][0]+G_[1]['vo'][0]; g['vo'][1]+=a%2; g['w']+=a//2-g['vo'][0]; g['vo'][0]=G_[1]['vo'][0]=G_[1]['w']=a//2
        elif k==14: s.outk[1]=s.outk[0]; g['ow'][1]=g['ow'][0]; a=sum(g['vo']); d=a%2; p['fee']+=d; g['cap']+=d; g['vo']=[a//2,a//2]; g['w']=a//2+p['fee']
        elif k==15: g['ins'][1]=g['ins'][0]; g['vo'][1]+=min(g['ins'][0].v,VB)
        elif k==16: g['free']['s']=new()
        elif k==17: p['nf'][0]=new()
        elif k==18 and C>1: z['w']+=p['fee']; g['vo'][0]-=p['fee']; g['w']-=p['fee']
        elif k==19 and n%2: z['vo'][1]=3; g['vo'][0]-=3; g['w']-=3
        elif k==20: g['ins'][0]=None; g['vo']=[0,0]; g['w']=g['cap']=p['fee']=0; [d.update(vo=[0,0],w=0) for d in G_]; s.fire(p,st); st=p['st']=s.tip; [d.update(s=[new(),new() if d['s'][1] else 0]) for d in G_]
        s.fire(p,st)
    def respend(s,st,k):
        R=s.R; ps=st if k<3 else R.choice(s.tips); l=s.anchor(st) if k!=2 else R.randint(0,st.t)
        if k==3 and R.random()<.6:      # tables of the prover's own making
            ps=St()
            for a in ('par','t','rs','pool','utxo','mints','blk','rules','info'): setattr(ps,a,getattr(st,a))
            ps.files={}
        if l>ps.t: return
        c=s.under(st,l,s.own,False) if k!=4 else s.under(ps,l,s.own)
        if not c: return
        p=s.plain(st,[R.choice(c)],s.AF,2,l)
        if p:
            s.seat(p['G'][0],s.AF,0); p['st']=ps
            if k==1: p['G'][0]['b'][0]=idx(rule(st,st.t),l)
            s.fire(p,st)
    def steal(s,st,k):
        R=s.R; src=R.choice(s.srcs); F=s.file(src); nm=('m',src[1].name) if src[0]=='r' else ('s',src[2]); l=s.anchor(st)
        c=s.under(st,l,[x.o for x in s.notes(F,st)]+[o for o in s.plant if o.kd is fkd(F)]); mine=s.under(st,l,s.own)
        if not c: return
        o=R.choice(c); t=F.t; n=min(NMAX-1,max(2,2*t-1)+R.choice([0,1,2,4])); r=rule(st,st.t)
        if k in (10,11,12,13):
            if not mine: return
            n=max(n,4); p=s.plain(st,[mine[0],None,o if k in (10,11) else None],s.AF,n,l)
        else: p=s.plain(st,[o],F,n,l,R_=min(C_(n),r.Rs) if k==8 else None)
        if not p: return
        G_=p['G']; C=p['C']; pl=sorted(range(len(F.lv)),key=lambda x: heldby(F.lv[x]) is not None); mp=[x for x in pl if not heldby(F.lv[x])][:min(t,C)]
        if k==0: [d.update(sf=fseat(s.AF)) for d in G_]; s.seat(G_[0],s.AF,0)
        elif k==1: [d.update(sf=fseat(s.AF),kd=fkd(s.AF)) for d in G_]; s.seat(G_[0],s.AF,0)
        elif k in (2,3,4,5):
            for g,x in enumerate(mp): s.seat(G_[g],F,x,nm)
            if k==3: p['rem0']=0
            if k==4: G_[-1]['rem']=0
            if k==5: p['lie'][R.randrange(C)]={'rem_':0}
        elif k==6:
            for g,x in enumerate(pl[:min(t,C)]): s.seat(G_[g],F,x,nm); G_[g]['Y']=None
        elif k==7 and mp:
            for g in range(min(t,C)):
                s.seat(G_[g],F,mp[0],nm)
                if g and R.random()<.5: p['lie'][g]={'acc_':0}
        elif k==8:
            for i,x in enumerate(pl[:min(t,C)][::-1]): s.seat(G_[C-1-i],F,x,nm)
        elif k==9:
            for g,x in enumerate(pl[:min(t,C)]):
                s.seat(G_[g],F,x,nm); E=[e for e in w.log if e.reply and (e.sd,e.nm)==heldby(F.lv[x]) and (e.q.g==g or R.random()<.3)]
                if E and R.random()<.6: e=R.choice(E); G_[g].update(k=e.q.k,ap=e.reply); G_[g]['free'].pop('pc',0)
        else:
            s.seat(G_[0],s.AF,0)
            if k in (10,11): G_[1].update(kd=fkd(F),sf=fseat(F))
            if k==11: p['ringof']=[[0]+list(range(2,C)),[1]]; d=G_[1]; dv=o.v-sum(d['vo']); d['vo'][0]+=dv; d['w']+=dv; G_[0]['vo'][0]-=dv; G_[0]['w']-=dv
            if k==12: G_[0]['free']['o',1]=o
            if k==13: p['nf'][1]=o
        s.fire(p,st)
