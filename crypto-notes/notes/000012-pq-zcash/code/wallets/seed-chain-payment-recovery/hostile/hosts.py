# clones, rollbacks, restores, drops, forks, a hostile host and a vr holder. Small Lam, epochs, beta.
# hosts.py WORLDS LEDGER,MODE.. ; modes intact clone replay host sync (restore through the reader, beta 24), or a device test to switch off
import sys,os,random,collections,copy; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../reader')
import sync as sy; from wallet import *
from multiprocessing import Pool
def mint(a,i,v): J=N(i,9,0,3); ps=H(24,N(i),a.avk); rc=H(25,N(i),a.vr); ak,nk,pk=a.own(J); return dict(h=0,cm=cmv(rc,pk,ps,v),J=J,v=v,psi=ps,rcm=rc,text=b'',ch=None)
def fields(y):
    o=[]
    for r in range(len(y.A)):
        v=View(y,r); f,k,l,dt=shape(v); c=cut(v); o+=[('o',dt,c[4][:5])]+([('u',c[3]),('d',dt,c[5][:5]),('t',v.mem(l[4]+1671*k,7)),('ct',v.mem(l[4]+1671*k+103,16))] if f else [('n',dt,c[3][:5])])+[('box',v.mem(l[3]+71*r,8))]
    return o
def run(a_):
    seed,ledger,MU=a_; R=random.Random(seed); sy.setup(ledger=ledger,lgL=7,beta=24 if 'sync' in MU else 5,lgE=6,lag=7); sy.Q.small=seed%2*4; sy.Q.rclear=300; sy.Q.deep=7; sy.Q.cut=[64,4][seed%3==0]; sy.Q.clear=[1,3000][seed%5==0]; SIG.clear(); S=collections.Counter(); off=[m for m in MU if m in OFF]
    Pa,Q=Acct(b'P%d'%seed),[Acct(b'Q%d'%seed,i) for i in(0,1)]; M=Acct(b'M'); M.vr=Pa.vr; M.re()      # M holds vr, its own avk
    ad=[(q,q.addr(R.getrandbits(56))[0]) for q in Q+Q+[Pa]]; fq={F(14,s[1:33],hrof(s)):q for q,s in ad}; co=lambda:R.randbytes(16)
    C=sy.Node() if 'sync' in MU else Chain(); P.life=(0,56,100,16384); pubs=[pubout(Pa,i,3*10**6,b'x') for i in range(5)]; mm=[mint(M,i,10**6) for i in range(25)]; gift=[mint(Pa,100+i,10**6) for i in range(3)]
    C.add(outs=pubs,mints=[n['cm'] for n in mm+gift]); [C.add() for _ in range(18)]
    hosts=[Host(Pa)]; hosts[0].lost=False; snaps=[]; waiting=[]; tips=[]; pr={}; evs=[]; blind='clone' in MU; shownf={}
    def rel(p,kind,view=None,C0=None):
        r=press(p,off)
        if not isinstance(r,dict):
            S['refused '+kind]+=1; return
        y=form(p,p.b+(p.b&1))[0]
        if 'MEMO' not in off and (r['memo'],r['txid'])!=(y.memo,y.txid()) and kind=='honest': S['FLAG host != device']+=1
        pr[r['txid']]=(r,p,kind,view); waiting.append(p); S['press '+kind]+=1
        if kind=='honest':
            for f in fields(y):
                if f in shownf and shownf[f] is not p: S[('repeat blind ' if blind else 'FLAG repeat intact ')+f[0]]+=1
                shownf[f]=p
    def step(C,ps):
        fs=[]
        for p in ps:
            al=R.choice([p.b+(p.b&1),len(C.bl),max(len(C.bl)-R.randrange(20),0)]); p.w['hs']=list(range(max(p.b-2,0),p.b+3)); fs.append(form(p,al,R.choice([10000,20000,40000])))
        C.add(fs)
    for _ in range(260):
        u=R.random()
        if u<.16:
            h=R.choice(hosts); V=C if R.random()<.85 or not tips else R.choice(tips[-3:]); b=V.base(); Rb=Rec(Pa).scan(V,0,b); st=copy.deepcopy(Rb.state()); par={f:[t['h'] for t in l] for f,l in Rb.par.items()}
            Ra=Rb.scan(V,b,max((len(V.bl)-3)//8*8,b)); fr=[i for i,c in Ra.coins.items() if i not in Ra.spent and not any(p.head['id']==i and p.expiry>=b for p in h.plans)]
            to=[(s,R.choice([40000,50000,200000]),b't') for q,s in R.sample(ad,R.choice([0,1,1,1,1,2]))]; pb_=R.choice(fr) if fr and (R.random()<.25 or not Ra.notes) else None
            if pb_: to=[]
            if not to and not pb_: continue
            p=h.send(V,to,co() if 'replay' not in MU else b'same',pub=pb_,R=Ra)
            if isinstance(p,str): S[p]+=1; continue
            S['redraw']+=p.redraw; S['cells']+=len(p.head['A']); p.lead=p.ins[:1]
            for y in p.pays:
                if ('s' in y)!=(not any(t<b and p.expiry<=t+128 for t in par.get(y['fp'],[]))): S['FLAG type']+=1
                S['fat' if 's' in y else 'thin']+=1
            rel(p,'honest',(b,st))
        elif u<.19 and blind:
            k=R.choice(['clone','back','seed','snap'])
            if k=='snap': snaps.append(R.choice(hosts).copy())
            elif k=='clone': hosts=(hosts+[R.choice(hosts).copy()])[-3:]
            elif k=='back' and snaps: hosts[R.randrange(len(hosts))]=R.choice(snaps).copy()
            else: hosts[R.randrange(len(hosts))]=Host(Pa)
        elif u<.30 and 'host' in MU:   # hostile host, or the vr holder with its own funds
            V=C if R.random()<.8 or not tips else R.choice(tips[-3:]); n=len(V.bl)-R.choice([0,0,3,10]); n=n//8*8 if ledger==2 or R.random()<.5 else n; who=Pa if R.random()<.7 else M
            Ra=Rec(Pa).scan(V,0,n); Rm=Rec(M); [Rm.credit(0,y['cm'],y['J'],y['v'],y['psi'],y['rcm'],b'',None) for y in mm]; Rm.scan(V,0,n); Rg=Rec(Pa); [Rg.credit(0,y['cm'],y['J'],y['v'],y['psi'],y['rcm'],b'',None) for y in gift]; Rg.scan(V,0,n)
            for X_ in (Rg,Rm):
                for l in X_.par.values():
                    for t in l[-2:]:
                        if ledger==1 or t['h']|7<n: evs.append((t,X_.notes[t['in'][2]],V,n))
            src=Rg if who is Pa else Rm; fr=[y for c,y in src.notes.items() if c not in src.spent and y['v']>200000]
            if not fr: continue
            ins=R.sample(fr,min(len(fr),R.choice([1,1,2]))); pays=[]
            for _ in range(R.choice([1,1,2])):
                if evs and R.random()<.7:
                    t,nt,V2,n2=R.choice(evs[-12:]); same=len(V.bl)>t['h'] and V.bl[t['h']] is V2.bl[t['h']] and (t['h']|(7 if ledger==2 else 0))<n
                    if R.random()<.15: nt=R.choice(list(Rg.notes.values()))
                    ev=V.evidence(t,nt,n) if same and R.random()<.8 else V2.evidence(t,nt,n2); ph=t['ph'] if R.random()<.9 else (lambda s:s[1:33]+hrof(s))(R.choice(ad)[1])
                    pays.append(dict(v=R.choice([39999,40000,60000]),text=b'h',ph=ph,ch=t['ch'],ev=ev,fp=F(14,ph[:32],ph[32:]),src=(V2,n2)))
                else:
                    s=R.choice(ad)[1]
                    if R.random()<.2: s2=R.choice(ad)[1]; i,j=R.choice([(1,33),(33,65),(65,81),(81,817),(817,2385)]); s=s[:i]+s2[i:j]+s[j:]
                    pays.append(dict(v=R.choice([39999,40000,60000]),text=b'h',s=s,i=R.randrange(32),fp=F(14,s[1:33],hrof(s))))
            x=R.choice([1,1,2]); z=R.random(); sr=next((y['src'] for y in pays if 'src' in y),None)
            def edit(stg,k):
                if stg=='head':
                    if ledger==1: k['expiry']=n+R.choice([5,56,90,120,140])
                    if z<.25 and sr: k['X']=sr[0].rt(sr[1]); k['anc']=sr[0].anc(sr[1])
                    if z<.12 and ledger==1: k['X2']=R.choice([Z,V.rt(n)])
                    if .25<z<.3: k['expiry']=0
                    if .3<z<.35: k['x']=0
                elif who is M and R.random()<.6 or 'MEMO' in off and R.random()<.5:
                    i=R.randrange(1,len(k['memo'])); k['memo'][i]^=1+R.randrange(255); k['memo'][2]^=who is M and R.random()<.5; k['tail']=B(len(k['memo'])//32,2)+bytes(k['memo']) if who is Pa else b''
            p=plan(who,V,n,ins,pays,co(),x=x,edit=edit)
            if who is M: sign(p); waiting.append(p); S['plants']+=1
            else: rel(p,'hostile')
        elif u<.94: step(C,[p for p in waiting[-8:] if R.random()<.3]+[p for p in waiting[-20:] if p.expiry==len(C.bl) and R.random()<.5])
        else:
            tips.append(C); n=len(C.bl); C=C.fork(max(1,n-R.choice([1,3,9,17,25])))
            while len(C.bl)<n+1: step(C,[p for p in waiting[-14:] if R.random()<.25])
    for e in tips+[C]:
        if 'sync' in MU: Rd=sy.Reader(Q+[Pa]); n_,_,st_=Rd.sync(sy.blank(0),sy.Server(e)); S['restores by reader']+=1; S['FLAG reader '+st_]+=st_!='ok'; S['FLAG reader != bodies']+=st_=='ok' and any(x.state()!=Rec(x.a).scan(e,0,n_['a']).state() for x in Rd.recs(n_))
        G={q.avk:Rec(q).scan(e,0,len(e.bl)) for q in Q+[Pa]}; g=G[Pa.avk]; op=collections.defaultdict(list)
        for h,bk in enumerate(e.bl):
            for y in bk['bodies']:
                if y.txid() not in pr: continue
                r,p,kind,vw=pr[y.txid()]; S['mined '+kind]+=1; S['mined thin '+kind]+=sum('s' not in t for t in p.pays); cms={c for c,_ in y.pairs}
                for fp,v,tx in r['lines']:
                    if fp in fq and not any(c in cms and n['h']==h and (n['v'],n['text'])==(v,tx) for c,n in G[fq[fp].avk].notes.items()): S['FLAG strand '+kind]+=1
                if y.cmchg not in g.notes or g.notes[y.cmchg]['v']<r['kept']: S['FLAG fee note']+=1
                if any(n['cm'] in g.notes and g.spent.get(n['cm'])!=h for n in p.ins) or y.id!=Z and g.spent.get(y.id)!=h: S['FLAG unmarked']+=1
                if vw and R.random()<.3: S['views']+=1; S['FLAG view']+=Rec(Pa).scan(e,0,vw[0]).state()!=vw[1]
                if kind=='honest':
                    for t in p.pays:
                        if 's' in t:
                            for h2,p2,i2 in op[t['fp']]:
                                if h2>=p.b:
                                    S['blind openings both mined']+=1; S['  same label']+=i2==t['i']
                                    if not blind and 'host' not in MU: S['FLAG intact double opening']+=bool(p2.ins)
                                elif i2==t['i']: S['FLAG ordered label repeat']+=1
                            op[t['fp']].append((h,p,t['i']))
    return +S
if __name__=='__main__':
    n=int(sys.argv[1])
    with Pool(int(os.environ.get('JOBS',1))) as pl:
        for a in sys.argv[2:]:
            m=a.split(','); S=collections.Counter()
            for s in pl.imap_unordered(run,[(i,int(m[0]),set(m[1:])) for i in range(n)]): S+=s
            print(a,{k:v for k,v in sorted(S.items()) if k[:4]!='FLAG'},'FLAGS',{k[5:]:v for k,v in sorted(S.items()) if k[:4]=='FLAG'},flush=True)
