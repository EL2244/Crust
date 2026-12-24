# Random hostile plays (rows, members, mergers, servers, co-payers) on the full model (full FROM TO) and on each mutant (power SEEDS).
import sys, random, collections
from rule_attacks import *
class Pruned:
    "pruned validator with span and records: two sets, held anchors, two frontiers, one root, one record"
    def __init__(s,P): s.P=P; s.h=0; s.old=set(); s.cur=set(); a=P.an(0,0,0,0); s.anc={0:a}; s.nt=Fr(P,'nd',P.dd); s.sf=Fr(P,'span',P.ds); s.sf.push(a); s.pr=0; s.rec=0
    def apply(s,b,lv,ls):
        P=s.P; h=s.h; y=h//P.E; cur=set(s.cur)
        for f,l in zip(b,ls):
            if l not in s.anc or not y-1<=f.e<=P.ep(l): raise Refuse('N2')
            for t0,t1 in f.pairs:
                if (t0 in cur) if f.e==y else (t0 in s.old or t1 in cur): raise Refuse('N4')
                cur.add(t0 if f.e==y else t1)
        c=copy.copy(s); c.h=h+1; c.nt=copy.copy(s.nt); c.nt.a=list(s.nt.a); c.sf=copy.copy(s.sf); c.sf.a=list(s.sf.a); c.nt.push(P.T('nd',P.d,lv))
        if y>=1 and h==y*P.E+P.L: c.rec=P.rec(s.rec,y-1,y-1,P.T('hn',P.d,P.file(s.old))); c.pr=c.sf.a[-1] or c.sf.root(); c.sf=Fr(P,'span',P.ds)
        c.old,c.cur=(cur,set()) if (h+1)%P.E==0 else (s.old,cur); a=P.an(P.ep(h+1),c.nt.root(),c.rec,P.H('span',c.pr,c.sf.root())); c.sf.push(a)
        c.anc={l:x for l,x in s.anc.items() if P.ep(l)>=(h+1)//P.E-1}; c.anc[h+1]=a; return c
def table(R,jo):
    tm=R.choice([2,3,4]); rows=[]; K=R.choice([1,2,4]); h=0
    for i in range(R.choice([1,2,3,3])):
        au=R.choice(['qu','spread','spread','cycle','cycle','e','e']); C=R.choice([1,2,2,3]); r=tm if au!='spread' else R.choice([r for r in(1,2,3) if r<=tm<=r*(6//C)])
        rows.append(Row(br=i+1,h0=h,au=au,r=r,tmax=tm,C=C,K=K,vers=R.choice([(2,),(4,)]),joint=jo)); h+=R.randint(2,9); K+=R.choice([0,3])
    return rows
full_=full; pick_=pick
def walk(seed,off=(),steps=60,cnt=None):
    R=random.Random(seed); cnt=cnt if cnt is not None else collections.Counter()
    w=W.__new__(W); E=R.choice([2,2,4]); jo=R.random()<.15; CFG.update(t=1,n=1,bad=0,dev='whole'); P=w.P=Par(E=E,L=R.randrange(E),nu=15,off=off,salt=seed,rows=table(R,jo),memo_on=not jo and R.random()<.4); P.addrs=[]; jo or tableok(P); objs=[]; cas=[]; w.notes=[]; w.sw=[]
    t_=R.randint(1,P.rows[0].tmax); w.al,w.bo,w.ev=Acct(P,t=t_,n=R.randint(t_,4) if t_>1 else 1,bad=R.randint(0,t_-1)),Acct(P),Acct(P,False); P.addrs=[(a,a.adr(v,y),v) for a in(w.al,w.bo,w.ev) for v in(2,4) for y in(0,1)]; w.i=100; who=[w.al,w.bo,w.ev]; C=P.C; full=not off
    tips=[(Chain(P),Pruned(P))]; notes=[]; drafts=[]; plans=[]; forms=[]; gr=[]; oc=[]; ids=[0,1]; al=set(); seen=set()
    def name(d,fee):
        for N in d.outs()+[d.chg(fee)]:
            for a in who:
                for k in (0,1):
                    if N.pk==a.pk(k) and (N.pk,N.v,N.psi,N.rcm) not in seen and 0<=N.v: seen.add((N.pk,N.v,N.psi,N.rcm)); notes.append(a.full(k,N))
    def learn(d):
        drafts.append(d)
        for c in d.cells:
            gr.append((c.rho,c.tau,c.g)); oc.extend(a for a in c.acts if a.kind=='o')
    def wit(ch,f):
        "2 witnessed, 1 V only, 0 neither"
        f.C=P.use(P.row(f.br)).C
        try:
            N1(P,f)
            for j in range(len(f.As)): V(P,ch.anc[f.l][0],f,j,f.VW[j])
        except (Refuse,IndexError): return 0
        try:
            leafs(P,f,ch.anc[f.l][0]); objs.extend((x,ch.anc[f.l][0] if k=='v' else 0) for k,x in lvs(P,f))
        except (Refuse,IndexError): return 1
        return 2
    def offer(ch,f):
        k=wit(ch,f)
        if k: forms.append((ch.anc[f.l][0],f,k)); cnt['witnessed%d'%k]+=1
    def mine(t,b,ms=(),st=None):
        ch,pr=t
        try:
            if st is None and len(b)>1 and R.random()<.6: st=[ch.close(b,R.choice([None,len(ch)]))]; cnt['merged stamps']+=1
            if st is None and b and R.random()<.3: st=[ch.close([f],len(ch)) for f in sorted(b,key=P.tx)]; cnt['lifted stamps']+=1
            c=ch.apply(b,ms,st); why=None
        except (Refuse,IndexError) as e: c=None; why=str(e)
        cnt['refused '+why if why else 'blocks']+=1; p=None
        if full:
            try: p=pr.apply(b,c.lv[-1] if c else [],[next(x.l for x in st if any(f is g for g in x.fs)) if st else f.l for f in b])
            except Refuse: pass
            if (c and not p) or (p and why in('N4p0','N4p1','N2age','N2idx','N2known')): al.add('prune.verdict')
            if c and p:
                cnt['pruned steps']+=1; acts=max([1]+[sum(f.n for f in x) for x in c.blocks])
                if p.anc[len(c)]!=c.anc[-1][0] or len(p.anc)>2*E or len(p.old)+len(p.cur)>(2*E-1)*acts: al.add('prune.state')
        if c:
            tips.append((c,p)); cnt['forms mined']+=len(b); cnt['mined '+P.at(len(ch)).au]+=len(b); cnt['mined wide']+=sum(f.SW[0].t>P.at(len(ch)).r for f in b); cnt['mined by cache']+=sum('cache' in v.get('ev',()) for f in b for v in f.VW if v)
            if P.memo_on:
                for a in who:
                    for j,N,*_ in a.found(c):
                        if (N.pk,N.v,N.psi,N.rcm) not in seen and N.pk==a.pk(j): seen.add((N.pk,N.v,N.psi,N.rcm)); notes.append(a.full(j,N))
            if b or ms:
                pend=[f for an,f,k in forms if f.l<=len(c) and c.anc[f.l][0]==an]; cnt['pending checked']+=len(pend)
                al.update(monitor(P,c,notes,pend,[f for an,f,k in forms[-14:] if k==2]))
        return c
    def pick():
        t=tips[-1] if R.random()<.75 else R.choice(tips[-8:]); return t
    def anchor(ch):
        h=len(ch); y=R.random(); live=[l for l in range(h+1) if h<(P.ep(l)+2)*E]
        return h if y<.45 else R.choice(live) if y<.88 else max(0,live[0]-1) if y<.94 else R.randint(0,h)
    def split(tot,k): c=sorted(R.randint(0,tot) for _ in range(k-1)); return [b-a for a,b in zip([0]+c,c+[tot])]
    def nid():
        if R.random()<.3: return R.choice(ids)
        ids.append(w.nid()); return ids[-1]
    def expect(pl,ch,l,fee):
        e=P.ep(l); h=len(ch); ins=[[a.N for a in c.acts if a.kind=='s'] for c in pl.cells]
        if pl.hd.br!=P.at(h).br or 0<pl.hd.exp<h or not pl.ok: return False
        if not(l<=h<(e+2)*E and e<=pl.cells[0].eb and fee<=pl.fn[3] and h+1<2**P.dd and (pl.hd.id==0 or pl.hd.id not in ch.ids)): return False
        for c in ins:
            if not all(credited(ch,N) and any(ncm(P,N) in x for x in ch.lv[:l]) for N in c) or sum(max(e-birth(ch,ncm(P,N)),0) for N in c)>pl.R.K: return False
        return True
    for st in range(steps):
        if al: break
        t=pick(); ch=t[0]; h=len(ch); x=R.random()
        if h+1>=2**P.dd: break
        P.cur=(P.at(h) if R.random()<.93 else R.choice(P.rows)).br; Rw=P.use(P.row(P.cur)); C=P.C; u_=R.random(); LW=lambda c,lo,hi:[c.lw(*p) for p in c.hops(lo,hi)]
        if u_<.04:   # mints, own and hostile
            a=R.choice(who); i=R.choice([w.nid(),w.nid(),w.i]); d_=R.randint(1,2); j,N=Memo(P,1).mintn(a.avk,a.vr,d_,i,R.randint(0,31)); o=R.choice(oc) if oc and gr else None
            if mine(t,[],[(i,P.kap(N.rcm,N.pk),N.v,(gr[-1][0],o.s) if o else (i,0),d_)]): notes.append(a.full(j,N)); cnt['mints']+=1
            continue
        if u_<.05 and len(w.al.bad())+1<w.al.t: R.choice([d for d in w.al.devs if d.honest]).corrupt(); cnt['corrupted']+=1; continue
        if u_<.13 and objs and Rw.cyc:   # strangers: any step on any objects, then any stamp
            for _ in range(6):
                o,q=R.choice(objs[-12:]),R.choice(objs[-12:]); c2=R.choice(tips[-6:])[0]; l2=R.randint(0,len(c2)); l1=R.randint(max(0,l2-E),l2); y=R.random()
                try:
                    if y<.4: objs.append(join(P,R.choice([o,(0,0)]),q,R.choice([o[1],q[1],c2.anc[l2][0]]),R.choice(['sn','ls'])))
                    elif y<.7 and l1<l2: lw=c2.lw(l1,l2); objs.append(lift(P,o,c2.anc[l2][0],R.choice([lw,lw.cp(low=o[1]),lw.cp(low=o[1],op=lw.op[:3]+(P.climb('span',o[1],lw.path),))])))
                    else: objs.append(pick_(P,o,q[0],R.choice(objs)[0],R.randint(0,1),R.choice(['sn','ls','DR'])))
                    cnt['stranger steps']+=1
                except Refuse: cnt['stranger refused']+=1
            fs=sorted([f for an,f,k in R.sample(forms,min(len(forms),R.randint(1,2)))],key=P.tx); a_=ch.anc[h][0]; P.use(P.at(h))
            try:
                for f in fs: full_(P,[(x_,next(an for an,g,k in forms if g is f) if k_=='v' else 0) for k_,x_ in lvs(P,f)],lambda p,q:join(P,p,q,a_))
                ws=words(P,fs); y_=(0,a_)
                for x_ in ws: y_=join(P,y_,(x_,R.choice([a_,0])),a_,'ls')
            except (Refuse,IndexError): pass
            mine(t,fs,st=[Rec(fs=fs,l=h,a=a_)]); continue
        if u_<.25 and notes and Rw.cyc:   # caches and servers, on any fork
            for _ in range(5):
                c2=R.choice(tips[-8:])[0]; l2=R.randint(0,len(c2)); e2=P.ep(l2); a_=c2.anc[l2][0]; ka=P.ka(nmk(P,R.choice(notes))); lo=R.randint(0,e2); y=R.random(); l0=R.randint(0,l2); F_=[x_ for c in cas for x_ in c.fs if x_] or [('un',0,e2,ka)]; fz=lambda x_:x_ if R.random()<.7 else R.choice([(x_[0],0)+x_[2:],x_[:2]+(e2,x_[3]),x_[:3]+(ka,),('un',)+x_[1:]])
                try:
                    if y<.5 or not cas:
                        sv=R.random()<.35; k=1; rows=[]; kk=R.choice([ka,ka,ka,5])
                        for g_ in range(e2-1,lo-1,-1):
                            q=P.fin(kk,g_); r_=c2.read(q,g_,99)
                            if r_ is None: q=9; r_=c2.read(9,g_,99)
                            rows.append(r_.cp(ka=k if sv else kk,q=q,live=True,go=bool(rows),out=None)); k=P.H('dg',k,P.u('i_dg_q',q),P.u('i_dg_f',g_))
                        if rows: rows[-1].out=0
                        cas.append(hs(P,R.choice([a_]*9+[ch.anc[h][0]]),c2.op(l2),R.choice([c2.anc[l0][0]]*9+[c.a for c in cas[-1:]]),LW(c2,l0,l2),[(k if sv else R.choice([kk,ka]),R.choice([lo]*5+[0]),bool(rows) or R.random()<.2)],rows,sv,te=e2+1))
                    elif y<.8: nw,od=R.choice(cas[-6:]),R.choice(cas[-6:]); x0,x1=fz(od.fs[0] or R.choice(F_)),fz(nw.fs[0] or R.choice(F_)); cas.append(up(P,nw,od,[(R.random()<.7,R.random()<.7,x0,x1[1],x1[2])],R.random()<.1))
                    else: od=R.choice(cas[-6:]); x0=od.fs[0] or R.choice(F_); cas.append(bd(P,od,[R.choice([(1,ka,x0[2],x0[2]-x0[1],x0[1]),(x0[3],ka,x0[2],0,x0[1])])]))
                    cnt['cache steps']+=1
                except Refuse: cnt['cache refused']+=1
            continue
        if u_<.33 and Rw.cyc and Rw is P.at(h):   # a spend on a cache built epoch by epoch; spent notes try false joints
            L_=[N for N in notes if N.avk==w.ev.avk and ch.leaf(ncm(P,N)) and birth(ch,ncm(P,N))<P.ep(h) and N.v<=P.M]
            if not L_: continue
            N=R.choice(L_); ka=P.ka(nmk(P,N)); b=birth(ch,ncm(P,N)); e2=P.ep(h); fst=lambda x_:min(i for i in range(h+1) if P.ep(i)==x_); c=None; live=credited(ch,N); ok=False
            try:
                for x_ in range(b+1,e2+1):
                    q=P.fin(ka,x_-1); s2=ch; r_=ch.read(q,x_-1,99); sv=R.random()<.4; k2=ka; y=R.random(); l1,l0=fst(x_),fst(x_-1)
                    if r_ is None:
                        if y<.4: s2=R.choice(tips)[0]; s2=s2.to(max(h,len(s2))); P.use(Rw); r_=s2.read(q,x_-1,99)
                        if r_ is None: k2=5; q=P.fin(5,x_-1); r_=s2.read(q,x_-1,99)
                    L2=P.H('dg',1,P.u('i_dg_q',q),P.u('i_dg_f',x_-1)); n_=hs(P,R.choice([s2,ch]).anc[l1][0],s2.op(l1),R.choice([s2,ch]).anc[l0][0],LW(s2,l0,l1),[(L2 if sv else R.choice([k2,ka]),x_-1,1)],[r_.cp(ka=1 if sv else k2,q=q,live=True,go=False,out=0)],sv)
                    if sv: n_=bd(P,n_,[(1,ka,x_,1,x_-1) if k2==ka or y<.7 else (L2,ka,x_,0,x_-1)])
                    c=n_ if c is None else up(P,n_.cp(a0=c.a) if y>.9 else n_,c,[(1,k2==ka or y<.8,c.fs[0],x_-1,x_)])
                cas.append(c); f=w.withdraw(N).form(ch,h); f.VW[0].ev=Rec(ports=[(ka,b,1)],picks=[0],cache=c,lws=LW(ch,fst(e2),h),facts=[R.choice([c.fs[0],('un',b,e2,ka)])]); ok=bool(mine(t,[f]))
            except Refuse: pass
            cnt['cache spends owed' if live else 'cache respends tried']+=1
            if live and not ok: al.add('use.cache')
            continue
        if u_<.5 and Rw.joint and C==2 and Rw is P.at(h):   # co-payers
            cr=lambda a:[N for N in notes if N.avk==a.avk and credited(ch,N)]; ow=[w.al,w.bo,w.ev]; R.shuffle(ow)
            if w.al.t>Rw.r or not all(cr(a) for a in ow): continue
            ins=[R.choice(cr(a)) for a in ow]; vb=R.choice([0,R.randint(-9,9)]); tot=sum(N.v for N in ins)-vb; sh=[split(N.v,4) for N in ins]; v=[sum(x_[i] for x_ in sh) for i in range(3)]; yy=[x_[3] for x_ in sh]
            vb=yy[0]+yy[1]+R.randint(0,yy[2]); L={(j,1):[(i,sh[i][j],0) for i in range(3) if i!=j] for j in range(3)}; L['f']=[(0,0,yy[0]),(1,0,yy[1])]; H_={i:[k for k in L if any(e_[0]==i for e_ in L[k])] for i in range(3)}; fn=(sum(yy)-vb,0)
            if R.random()<.7:
                j,i=R.sample(range(3),2); d_=R.randint(0,v[j]); v[j]-=d_; v[i]+=d_; k=R.choice(list(L)); y=R.random()
                if y<.3: H_[2 if k=='f' else k[0]].append([k,'hide'])
                elif y<.5: H_[j]=H_[j]+H_[j][:1]
                elif y<.7: L[k]=[(a_,x_+R.randint(0,d_),y_+R.randint(0,1)*d_) for a_,x_,y_ in L[k]]
                elif y<.85: H_[j]=[[q,[(j,)+e_[1:] for e_ in L[q]]] for q in H_[j]]
            w.ch=ch; w.go=lambda d,fee=0:0; bd_=None
            if w.al.t>1: i=ow.index(w.al); bd_={'s':4,i:{'ze':P.H('bind',4,(fn[0],vb-yy[0]-yy[1]) if i==2 else (0,yy[i]),tuple(sorted((ow[j].pk(1),v[j],sh[i][j]) for j in range(3) if j!=i)))}}; H_[0]=[(None,H_[0])]
            try: d=jt(w,[[('s',N),('o',a.pk(1),u)] for N,a,u in zip(ins,ow,v)],ow,L,hand=H_,vb=vb,fn=fn,bind=bd_); learn(d); name(d,0); f=d.form(ch,h); offer(ch,f); cnt['joint mined']+=bool(mine(t,[f]))
            except Refuse as e_: cnt['joint refused '+str(e_)]+=1
            del w.go; continue
        if x<.17:
            for _ in range(R.choice([1,1,E,2*E])):
                if len(tips[-1][0])+2<2**P.dd and mine(t,[]): t=tips[-1]
        elif x<.37:   # honest plan
            a=R.choice(who[:2]); mine_=[N for N in notes if N.avk==a.avk and (credited(ch,N) or R.random()<.1)]; R.shuffle(mine_); ins=mine_[:R.randint(0,3)]
            id=nid() if not ins or R.random()<.2 else 0; tot=sum(N.v for N in ins); vb=-R.randint(0,30) if id and R.random()<.8 else R.randint(0,min(tot,30)); k=R.randint(0 if ins else 1,3); v=split(tot-vb,k+1)
            ex_=R.choice([0,h+R.randint(0,6)]); kw=dict(vb=vb,id=id,exp=ex_,eb=INF if ex_ and R.random()<.7 else h//E+R.randint(0,3),z=R.choice([None,None,1]),Q=sorted(R.sample(range(len(a.devs)),max(a.t,1))) if ins else None,sign=False); lie=P.memo_on and R.random()<.3
            if id>100 and R.random()<.5 and a.t==1 and id==ids[-1] and id not in P.lown and not any(d.hd.id==id for d in drafts): P.lown[id]=a
            def ed(X,d,m): i=R.randrange(1,len(m)); j=R.randrange(len(m[i])); return m[:i]+[m[i][:j]+(m[i][j]^R.choice([1,B64,B128]),)+m[i][j+1:]]+m[i+1:]
            bk=[x_[1] for x_ in P.addrs if x_[2]==Rw.vers[0]]; adr=lambda:(lambda x_:x_ if not lie or R.random()<.6 else x_.cp(**R.choice([{'ek':5},{'j':x_.j^1},{'pk':0},{'tau':1},{'j':x_.j+128*B120},{'pk':w.ev.pk(0),'j':x_.j+128*B120}])))(R.choice(bk))
            try: pl=(a.pay([(N.k,N) for N in ins],[(adr(),u,(R.randint(0,1),)*Memo(P,Rw.vers[0]).t) for u in v[2:]],R.randint(0,v[0]),v[1:2],edit=ed if lie and R.random()<.5 else None,**kw) if P.memo_on else a.plan([(N.k,N) for N in ins],[(R.choice(who).pk(R.randint(0,1)),u) for u in v[1:]],(R.choice(who).pk(0),v[0],R.randint(0,v[0])),memo=R.randint(0,1),**kw))
            except Refuse: continue
            pl.ok=P.lown.get(id,a) is a
            try: a.press(pl.req(0,len(pl.cells)))
            except Refuse as e_:
                pl.ok=False; cnt['plan refused '+str(e_)+(' (lie)' if lie else '')]+=1
                if not lie: al.add('use.device')
            plans.append(pl); learn(pl); cnt['plans']+=1; x=.4
        if .37<=x<.52 and plans:   # prove, re-prove, change the fee: accepted exactly when due
            pl=plans[-1] if x==.4 else R.choice(plans); l=anchor(ch); fee=R.randint(0,pl.fn[3]+(R.random()<.1)); ex=expect(pl,ch,l,fee)
            # Three in ten due forms are proved but held back, so that a later move can mine them. For those this move tests only that Prove answers.
            try: f=pl.owner.prove(pl,ch,l,fee); f.pl=pl; name(pl,fee); offer(ch,f); ok=True if R.random()<.3 and ex else bool(mine(t,[f]))
            except Refuse: ok=False
            cnt['prove owed' if ex else 'prove not owed']+=1
            if ex and not ok: al.add('use.prove')
            if ok and not ex and full and pl.ok: al.add('use.converse')
        elif .52<=x<.62 and forms:   # held forms again, several a block; the last is owed if still due
            b=[f for an,f,k in R.sample(forms,min(len(forms),R.randint(1,3)))]; f=b[-1]
            try: pre=ch.apply(b[:-1])
            except (Refuse,IndexError): pre=None
            ow=pre and 'pl' in f and f.pl.ok and f.br==P.at(h).br and not 0<f.exp<h and f.l<=h<(f.e+2)*E and ch.anc[f.l][0]==next(an for an,g,k in forms if g is f) and len(leaves(b))<=P.nu and (f.id==0 or f.id not in pre.ids) and all(credited(pre,a.N) for c in f.pl.cells for a in c.acts if a.kind=='s')
            ok=mine(t,b); cnt['mine owed']+=bool(ow)
            if ow and not ok: al.add('use.prove')
        elif .62<=x<.82:   # hostile draft
            pool=[N for N in notes if ch.leaf(ncm(P,N)) or R.random()<.1]; ins=[R.choice(pool) for _ in range(R.randint(0,3))] if pool else []
            ins=[Note(N,**R.choice([{'v':R.randint(0,30)},{'nk':5},{'rcm':5},{'psi':5},{'ak':w.ev.ak(0),'be':w.ev.be(0),'avk':w.ev.avk}])) if R.random()<.06 else N for N in ins]
            for N in ins: N.pk=P.pk(N.ak,N.nk)
            id=nid() if (not ins and R.random()<.9) or R.random()<.2 else 0; tot=sum(N.v for N in ins); vb=-R.randint(0,30) if id else R.randint(0,min(tot,30)); k=R.randint(0 if ins else 1,3); v=split(tot-vb,k+1)
            y=R.random()
            if y<.05: v[-1]+=R.randint(1,9)
            elif y<.10: d_=R.randint(1,20); v[R.randrange(k+1)]-=d_; v[R.randrange(k+1)]+=d_; v=[u%256 if y<.08 else u for u in v]
            elif y<.12: vb+=256
            elif y<.13 and tot-vb<=14: v=[tot-vb+16]+[30]*8
            outs=[]
            for u in v[1:]:
                o=R.choice(oc+[a[3] for a in outs if len(a)>3]) if oc and R.random()<.5 else None
                outs.append(('o',o.pk if R.random()<.8 else w.ev.pk(0),u,Rec(s=o.s,rcm=o.rcm,pk=o.pk)) if o else ('o',R.choice(who).pk(R.randint(0,1)),u))
            acts=[('s',N) for N in ins]+outs; R.shuffle(acts)
            if R.random()<.7: acts.sort(key=lambda a:str(a[1].avk) if a[0]=='s' else '')
            cells=[acts[i:i+C] for i in range(0,len(acts),C)]; c=len(cells); own=[next((next(a_ for a_ in who if a_.avk==a[1].avk) for a in l if a[0]=='s'),None) for l in cells]
            dflt=next((o for o in own if o),R.choice(who)); own=[o if o and R.random()<.93 else (dflt if R.random()<.7 else R.choice(who)) for o in own]; rn=[]; j=0; cut=R.choice([.9,.9,.3])
            while j<c:
                e_=j+1
                while e_<c and own[e_] is own[j] and R.random()<cut: e_+=1
                rn+=[(j,e_,own[j])]*(e_-j); j=e_
            ov={}; kw={}
            if gr and R.random()<.45:
                g0=R.choice(gr)
                for j in range(c):
                    o={}
                    if R.random()<.5: o['rho']=g0[0]
                    if R.random()<.3: o.update(tau=g0[1],g=g0[2])
                    if R.random()<.3: o['new']=R.random()<.5
                    if R.random()<.3: o['clr']=R.random()<.5
                    if j and R.random()<.1: o['prev']=(lambda i,u:lambda p:p[:i]+(u,)+p[i+1:])(*R.choice([(2,g0[0]),(4,0),(3,R.randrange(256))]))
                    ov[j]=o
                if R.random()<.3: kw['o0']=1
                if R.random()<.4: kw['tau']=g0[1]
            if id==0 and not ins: kw.update(g=P.pub(0),gj=0)
            for j in range(c):
                o=ov.setdefault(j,{}); o['eb']=h//E+R.randint(0,3)
                if own[j] is w.al and B(w) and st%2:
                    o['Q']=(sorted(B(w)+[R.choice(B(w))]*4)[:w.al.t] if R.random()<.5 else B(w)+B(w)[-1:]*(w.al.t-len(B(w))))
                    if R.random()<.4: o.update(R.choice([{'b':R.randrange(4)},{'sj':R.randrange(3)},{'hi':c+1},{'raw':1}]))
                if R.random()<.1: o.update(R.choice([{'link':1},{'inside':1}]))
                if R.random()<(.08 if cut>.5 else .3): lo,hi,_=R.choice(rn); o.update(R.choice([{'slo':lo,'shi':hi},{'slo':0,'shi':c},{'savk':w.ev.avk},{'lo':lo,'hi':hi}]))
            fo=R.choice(drafts).fn if drafts and R.random()<.3 else (R.choice(who).pk(0),P.fresh())
            d=w.D(cells,fn=fo[:2]+(v[0],R.randint(0,max(v[0],0)) if R.random()<.93 else 30),ov=ov,rngs=rn,vb=vb,id=id,exp=R.choice([0,0,h+R.randint(0,4)]),**kw); learn(d); cnt['drafts']+=1
            for lo,hi,a in dict.fromkeys(rn+([(R.randrange(c),c,R.choice(who)),(0,R.randint(1,c),R.choice(who))] if R.random()<.2 else [])):
                if a is w.ev or R.random()<.15: continue
                q=d.req(lo,hi); y=R.random()
                if y<.05: q=q.cp(hd=d.hd.cp(**{R.choice(['n','vb','id','exp','ext']):R.randint(0,9)}))
                elif y<.15:
                    ce=R.choice(q.cells); z=R.random()
                    if z<.3 and ce.fn: ce.fn=R.choice([None,(w.al.pk(0),)+ce.fn[1:],ce.fn[:2]+(ce.fn[2]+1,ce.fn[3]),ce.fn[:3]+(0,)])
                    elif z<.45: ce.eb=0
                    elif z<.6: ce.acts=ce.acts[:-1]
                    else: k_,N,th=ce.acts[0]; ce.acts=[R.choice([('o' if k_=='s' else 's',N,th),(k_,Note(N,v=N.v+1),th),(k_,Note(N,pk=w.bo.pk(1)),th)])]+ce.acts[1:]
                try: a.press(q,None if R.random()<.6 else R.sample(range(len(a.devs)),1)); cnt['presses']+=1
                except Refuse as e: cnt['device '+str(e)]+=1
            x=.83
        if .82<=x<.93 and drafts:   # hostile proof of any draft or plan, with edits
            d=drafts[-1] if x==.83 else R.choice(drafts); y=R.random()
            if y<.2 and x!=.83:
                d=w.redo(d,**R.choice([{'memo':7},{'ext':7},{'id':nid()},{'act':swap(w)},{'fn':(w.ev.pk(0),)+d.fn[1:]},{'fn':d.fn[:3]+(d.fn[2],)},{'cell':{'eb':99}},{'cell':{'avk':w.ev.avk,'Q':None}},{'cell':{'savk':w.ev.avk,'Q':None}},{'exp':0},{'exp':h+3},{'cell':{'inside':1}}]+[{'br':r.br} for r in P.rows if r.C==d.R.C]+[{'fn':d.fn[:2]+(0,0),'vb':d.hd.vb+d.fn[2]}])); learn(d)
            src=ch if R.random()<.9 else R.choice(tips)[0]; l=anchor(ch); src=src.to(max(l,len(src))); fee=R.randint(0,max(d.fn[3],0)) if R.random()<.9 else R.randint(-2,31)
            f=d.form(src,l,fee,e=None if R.random()<.9 else max(0,P.ep(l)+R.choice([-1,1,2])),last=R.random()<.5); name(d,fee)
            if src is not ch: f.an=src.anc[l][0]
            for v_ in f.VW:
                for p,a in enumerate(v_.pos):
                    if a.kind!='s': continue
                    mk=posnote(P,v_,p)[4]; eh=P.ep(l)
                    for g in range(P.index(a.path)//E,min(f.e,eh)):
                        if g not in a.reads:   # a spent note: try every false read
                            z=R.random(); q=P.nf(mk,g); F=sorted(src.F.get(g,()))
                            if z<.3 and q in F: a.reads[g]=src.gapread(g,eh,F.index(q)+R.randint(0,1))
                            elif z<.45: a.reads[g]=src.read(q,R.randrange(eh),eh)
                            elif z<.6: a.b=g+1
                            elif z<.75: a.mkr=5; a.reads={u:src.read(P.nf(5,u),u,eh) for u in range(eh)}
                            elif z<.9:
                                o=R.choice(tips)[0]; o=o.to(max(l,len(o)))
                                if len(o)>=l:
                                    a.reads={u:o.read(P.nf(mk,u),u,eh) for u in range(eh)}
                                    if R.random()<.5: v_.hist=o.anc[l][2]
            for v_,s_ in zip(f.VW,f.SW):
                sp=[(p,P.ka(posnote(P,v_,p)[4]),P.index(a.path)//E) for p,a in enumerate(v_.pos) if a.kind=='s']; cs=[c for c in cas if sp and c.fs[0] and (c.fs[0][3]==sp[0][1] or R.random()<.1)]
                if cs and len(sp)==1 and R.random()<.7:
                    c=R.choice(cs[-4:]); i=next((i for i in range(l+1) if src.anc[i][0]==c.a and P.ep(i)>=P.ep(l)-1),l); v_.ev=Rec(ports=[(sp[0][1],sp[0][2],1)],picks=[0 if a.kind=='s' else None for a in v_.pos],cache=R.choice([c]*5+[c.cp(a=src.anc[l][0])]),lws=LW(src,i,l),facts=[R.choice([c.fs[0]]*3+[('un',0,f.e,sp[0][1])])]); cnt['val tried']+=1
                if R.random()<.15: s_.update(R.choice([{'t':1},{'b':3},{'bP':0},{'rows':[x_.cp(lk=R.random()<.5) for x_ in s_.rows]},{'rows':s_.rows[:-1]},{'o':(f.ot,P.fS(P.runs[-1].q.hd,0) if P.runs else 1,len(f.As))},{'o':(f.ot,P.fS(f,0),s_.hi)},{'rows':s_.rows[::-1]},{'rows':s_.rows[:1]*len(s_.rows)},{'g':s_.cp(wipe=1)},{'g':s_.cp(need=1)},{'g':s_.cp(need2=0)},{'g':s_.cp(msg=P.runs[-1].m if P.runs else 1)},{'avkP':w.ev.avk}]))
            if R.random()<.08: f.update(R.choice([{'tw':TH},{'ot':P.uk(3,5),'tw':TH},{'tw':f.tw.cp(tk=5)}]))
            y=R.random()
            if y<.12 and f.pairs:
                i=R.randrange(len(f.pairs)); ws=[P.fresh()]+[u for an,g,k in forms[-6:] for p in g.pairs for u in p]; p=list(f.pairs[i]); p[R.randint(0,1)]=R.choice(ws); f.pairs[i]=tuple(p)
            elif y<.15: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f.cmx=ncm(P,X)
            elif y<.17: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f.pairs.append((ncm(P,X),P.fresh()))
            elif y<.18: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f=w.D([]).form(ch,h); f.cmx=ncm(P,X)
            if f.l<=h: offer(ch,f)
            mine(t,[f])
        elif .93<=x<.97 and len(forms)>1:   # splice cells of two forms
            f,g=[u[1] for u in R.sample(forms,2)]; C=f.C; i,j=R.randint(0,len(f.As)),R.randint(0,len(g.As)-1); y=R.random()
            if y<.3 and len(f.As)==len(g.As): s_=g.cp(As=f.As,SW=f.SW,cmx=f.cmx,fee=f.fee,memo=f.memo,ext=f.ext,VW=[a.cp(prev=b.prev,fn=b.fn) for a,b in zip(g.VW,f.VW)])
            else: s_=f.cp(As=f.As[:i]+g.As[j:],VW=f.VW[:i]+g.VW[j:],SW=f.SW[:i]+g.SW[j:],pairs=f.pairs[:i*C]+g.pairs[j*C:],fee=g.fee,cmx=g.cmx); s_.n=len(s_.pairs)
            s_.pop('pl',None)
            if s_.l<=h: offer(ch,s_)
            mine(t,[s_])
        elif x>=.97:
            for N in notes:
                for a in who[:2]:
                    if N.avk==a.avk or 'wPk' in P.off:
                        cnt['sweeps']+=1
                        if not sweep(P,ch,a,N.k,N): al.add('use.sweep')
    cnt['sweep owed']+=getattr(P,'sw',0); cnt['net checked']+=getattr(P,'nc',0); cnt['deliveries checked']+=getattr(P,'dl',0); cnt['rows crossed']+=P.at(len(tips[-1][0])).br-1
    return al
if __name__=='__main__':
    mode,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[-1])
    if mode=='full':
        def one(s): c=collections.Counter(); return s,sorted(walk(s,cnt=c)),c
        r=pmap(one,range(a,b)); bad=[x[:2] for x in r if x[1]]
        print('walks',b-a,'alarms',bad[:20],len(bad)); print(sorted(total(x[2] for x in r).items()))
    if mode=='power':
        def W_(s,o):
            try: return walk(s,off=(o,))
            except Refuse: return None
        T=switches(); r=pmap(lambda o:next(((s,sorted(x)) for s in range(a) for x in [W_(s,o)] if x),None),T)
        for o,n in zip(T,r): print(o,n)
        print('switches found',sum(n is not None for n in r),'of',len(T))
