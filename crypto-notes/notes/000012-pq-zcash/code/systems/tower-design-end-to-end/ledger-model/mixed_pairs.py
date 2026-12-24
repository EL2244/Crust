# Lemma 10(b): with an anchor for each group, and groups mixed across releases, both sides of the privacy game give views
# with the same distribution. pairs FROM TO plays the game; drop FROM TO removes one of its conditions at a time.
# WEAK=1 checks no path, history, nonce, range or id at mining, to test that privacy does not rely on those rules.
import os, sys
sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','hash-signature-ledger'))
from privacy import *
import model
WEAK=int(os.environ.get('WEAK',0))
OFF={'V7','V8cover','V8lo','V8hi','V8at','V8in','V8K','N6','V4a','V4b','V4c','V4d_rho','V4d_g','V5v','V5fee','V5cap','V5w'}
CUR=[None]; ST=collections.Counter()
def bycell(P,an,f):
    P.tx(f); tab={a[0] for a in CUR[0].anc}
    if not len(f.VW)==len(f.SW)==len(f.As)==len(f.get('ans',f.As)): raise Refuse('N5')
    for j in range(len(f.As)):
        a=f.ans[j] if 'ans' in f else an
        if a not in tab: raise Refuse('table')
        model.V(P,a,f,j,f.VW[j]); model.S(P,f,j,f.SW[j])
model.proofs=bycell
_ap=Chain.apply
def apply(s,b):
    CUR[0]=s; o=s.P.off
    if WEAK: s.P.off=o|OFF
    try: return _ap(s,b)
    finally: s.P.off=o
Chain.apply=apply
class Side:
    "runs one side of a script"
    def __init__(s,par,orders=None):
        s.w=w=World((),0,**par); s.P=P=w.P; s.ch=[Chain(P)]; s.pl=[]; s.rel=[]; s.hn=[]; s.pks=[]; s.ev=Acct(P,False); w.atoms.add(s.ev.sk); w.show('eve',s.ev.sk); s.x=W.__new__(W); s.x.P=P; s.x.ev=s.ev; s.nf={}; s.pe={}; s.rp={}
        it=iter(orders or []); P.force=lambda n:next(it,list(range(n)))
    def note(s,n): return s.hn[n[1]] if n[0]=='h' else s.pl[n[1]].chg(n[2]) if n[0]=='c' else s.pl[n[1]].byreq[n[2]]
    def pk(s,p): return s.w.acc[p[0]].pk(p[1]) if isinstance(p,tuple) else p
    def owner(s,N): return next(((i,k) for i,a in enumerate(s.w.acc) for k in (0,1) if a.pk(k)==N.pk),None)
    def do(s,m):
        "returns (verdict, facts that the game compares)"
        w,P=s.w,s.P; k=m[0]; pl=lambda x:w.place.get(x,'new') if w.node(x) else x
        if k=='addr': x=s.pk(m[1]); r=pl(x); w.show(k,x); s.pks.append(x); return 1,r
        if k=='give':
            _,i,v,id,co,c=m; d=s.x.D([[('o',s.pks[i],v,{'s':co,'rcm':co+1})]],vb=-v,id=id,tau=co+2); s.hn.append(d.outs()[0]); s.rel.append(d.form(s.ch[c],len(s.ch[c]))); return 1,0
        if k=='plan':
            _,a,ins,outs,chg,vb,id,eb,zz=m; zf=w.z(); f0=P.force; od=f0(len(ins)+len(outs)); P.force=lambda n:od
            try: p=w.acc[a].plan([(j,s.note(n)) for j,n in ins],[(s.pk(q),v) for q,v in outs],(s.pk(chg[0]),)+chg[1:],vb,id,eb=eb,z=zz or zf)
            except Refuse: p=None
            P.force=f0; w.show(k,p is not None)
            if p: acts=[x for c in p.cells for x in c.acts]; p.byreq=[acts[od[len(ins)+i]].N for i in range(len(outs))]; s.pl.append(p)
            return p is not None,p is not None and any(q.rd[0]==p.rd[0] for q in s.pl[:-1])
        if k=='rel':
            _,i,c,l,fee=m; p=s.pl[i]
            try: f=p.owner.prove(p,s.ch[c],l,fee)
            except Refuse: w.show(k,0); return 0,0
            sp=[(x,(i,j)) for j,a in enumerate(a for ce in p.cells for a in ce.acts) if a.kind=='s' for x in f.pairs[j]]
            rep=any(s.nf.setdefault(x,n)!=n for x,n in sp); one=s.pe.setdefault(i,f.e)==f.e; s.rp.setdefault(i,[]).append((f,s.ch[c].anc[l][0])); s.rel.append(f); w.show(k,c,w.body(f)); return 1,(rep,one)
        if k=='mix':
            _,i,rs,l=m; L=[s.rp[i][r] for r in rs]; f=L[-1][0]; C=P.C
            s.rel.append(f.cp(l=l,ans=[a for _,a in L],VW=[g.VW[j] for j,(g,_) in enumerate(L)],pairs=[p for j,(g,_) in enumerate(L) for p in g.pairs[j*C:(j+1)*C]])); return 1,0
        if k=='mine':
            try: s.ch.append(s.ch[m[1]].apply([s.rel[i] for i in m[2]]).skip(m[3])); ok=1; ST['mixed mined']+=any('ans' in s.rel[i] and len(set(s.rel[i].ans))>1 for i in m[2]); ST['twin psi']+=len({N.psi for N in s.hn if s.ch[-1].leaf(ncm(P,N))})<len({ncm(P,N) for N in s.hn if s.ch[-1].leaf(ncm(P,N))})
            except Refuse: ok=0; s.ch.append(s.ch[m[1]])
            w.show(k,ok); return ok,0
        N=s.note(m[1])
        if k=='open': r=(N.v,pl(N.pk),pl(N.rcm)); w.show(k,N.pk,N.v,N.psi,N.rcm); s.pks.append(N.pk); return 1,r
        a=w.acc[m[2][0]]
        if k=='list': x=P.nf(nmk(P,a.full(m[2][1],N)),m[3]); rep=x in s.nf; s.nf[x]='list'; w.show(k,m[3],x); return 1,rep
        if k=='credit': v=bool(a.accept(m[2][1],N,s.ch[m[3]])); w.show(k,v); return v,0
def replay(par,sc,orders=None):
    s=Side(par,orders)
    for m in sc: s.do(m)
    return s
def pair(seed,lax='',cnt=None):
    R=random.Random(seed); E=R.choice([1,2,3,3]); par=dict(C=2,E=E,L=R.randrange(E),K=2 if lax=='K' else R.choice([2,4,6,12])); sc=([],[]); S_=[Side(par),Side(par)]; ad=[(i,k) for i in (0,1) for k in (0,1)]; sz=[]; fees=collections.defaultdict(set); nxt=None
    for st in range(70):
        x=R.random(); s0=S_[0]; c=len(s0.ch)-1 if R.random()<.8 else R.randrange(len(s0.ch)); np_=len(s0.pl); fo=nxt if R.random()<.8 else None; nxt=None
        if st<8 and not fo: x=[.0,.1,.0,.1][st//2]
        if fo: x,c=fo
        h=len(s0.ch[c])
        names=[[('h',i) for i in range(len(s.hn))]+[('o',i,j) for i,p in enumerate(s.pl) for j in range(len(p.byreq))]+[('c',i,f) for i in fees for f in fees[i]] for s in S_]
        if x<.08 or not s0.pks: m=[('addr',R.choice(ad)) for _ in S_]
        elif x<.2: co=R.choice([10,20,1000+10*st]); m=[('give',R.randrange(len(s0.pks)),R.randint(1,6),co+500,co,c)]*2
        elif x<.36:
            if len(sz)>=4: continue
            n=R.choice([1,2,3,3,3]); id=R.choice([0,0,0,300+st]); vb=-R.randint(0,6) if id else R.randint(0,2); m=[]
            for s,nm in zip(S_,names):
                a=R.randint(0,1); pool=[(s.owner(s.note(u))[1],Note(s.note(u),nm=u)) for u in nm if (s.owner(s.note(u)) or (9,))[0]==a and (s.w.acc[a].accept(s.owner(s.note(u))[1],s.note(u),s.ch[c]) or R.random()<.05)]
                for _ in range(12):
                    q=rplan(R,s,a,pool,ad+[55],n,vb,id)
                    if not m or not q or {v for _,v in q[1]}&{v for _,v in m[0][3]} or q[2][1]==m[0][4][1]: break
                if q: m.append(('plan',a,[(j,N.nm) for j,N in q[0]],q[1],q[2],vb,id,R.choice([3,9,9]),R.choice([0,0,1,2])))
            if len(m)<2: continue
        elif .47<x<.56 and s0.rp:
            cd=[i for i in sorted(s0.rp) if len(s0.pl[i].ws)>1 and len({a for _,a in s0.rp[i]})>1]
            if cd: i=cd[-1]; m=[('mix',i,R.sample(range(len(s0.rp[i])),2),h)]*2
            else: i=max(s0.rp); l0=s0.rp[i][-1][0].l; m=[('rel',i,c,min(h,max(0,l0+R.choice([-1,1,1,2,3]))),R.choice([0,1]))]*2
        elif x<.56:
            if not np_: continue
            m=[('rel',np_-1 if fo else R.randrange(np_),c,h if R.random()<.4 else R.randint(max(0,h-2),h),R.choice([0,0,1,2]))]*2
        elif x<.78:
            if h>22: continue
            m=[('mine',c,[len(s0.rel)-1] if fo else R.sample(range(max(0,len(s0.rel)-4),len(s0.rel)),min(len(s0.rel),R.choice([0,1,1,1,2]))),R.choice([0,0,0,1,E]))]*2
        elif x<.88:
            if not np_: continue
            i=R.randrange(np_); cand=[[u for u in nm if u[0]!='h' and u[1]==i] for nm in names]; cand=[(u,v) for u in cand[0] for v in cand[1] if (u[0]==v[0]=='o' or u==v or lax=='kind') and (lax=='v' or S_[0].note(u).v==S_[1].note(v).v)]
            if not cand: continue
            m=[('open',u) for u in R.choice(cand)]
        else:
            if not names[0] or not names[1]: continue
            k='list' if x<.93 else 'credit'; y=R.randint(0,6) if k=='list' else c; m=[]
            for s,nm in zip(S_,names): u=R.choice(nm); m.append((k,u,s.owner(s.note(u)) or R.choice(ad),y))
        k=m[0][0]; (v0,f0),(v1,f1)=[s.do(u) for s,u in zip(S_,m)]; ok=v0==v1 or k=='mine'
        if k=='plan': ok=ok and not(f0 or f1)
        if k=='addr': ok=f0==f1 or lax=='pk'
        if k=='open': ok=(f0[1]==f1[1] or lax=='pk') and (f0[2]==f1[2] or lax=='rcm')
        if k=='list': ok=not(f0 or f1) or lax=='nf'
        if k=='rel':
            def age(sd):
                ch=sd.ch[m[0][2]]; e=sd.P.ep(m[0][3]); r=0
                for ce in sd.pl[m[0][1]].cells:
                    for x_ in ce.acts:
                        if x_.kind=='s':
                            cm=ncm(sd.P,x_.N); bl=[i for i,lv in enumerate(ch.lv) if cm in lv]
                            if bl: r=max(r,e-bl[0]//sd.P.E)
                return r
            if max(age(S_[0]),age(S_[1]))*2>par['K'] and lax!='K': ok=False
            nsp=[sum(x_.kind=='s' for ce in sd.pl[m[0][1]].cells for x_ in ce.acts) for sd in S_]
            if ok and v0: ok=(not(f0[0] or f1[0]) or lax=='nf') and (f0[1] and f1[1] or nsp[0]==nsp[1] or lax=='e')
        if not ok: S_=[replay(par,u) for u in sc]; continue
        for u,y in zip(sc,m): u.append(y)
        cnt[k]+=1; cnt[k+' yes']+=bool(v0)
        if k=='plan': sz.append(len(m[0][2])+len(m[0][3])); cnt['plans with other kinds']+=len(m[0][2])!=len(m[1][2])
        if k=='rel' and v0: fees[m[0][1]].add(m[0][4]); cnt['second epoch']+=not f0[1]
        if v0 and k in('give','plan','rel','mix'): nxt={'mix':(.6,c),'give':(.6,c),'plan':(.4,c),'rel':R.choice([(.6,c),(.8,c),(.4,c),(.4,c),(.5,c),(.5,c)])}[k]
        if v0!=v1: return False
    od=list(itertools.product(*[list(itertools.permutations(range(n))) for n in sz]))
    if len(od)>150: cnt['skipped']+=1; return True
    law=[]
    for u in sc:
        L=collections.Counter()
        for o in od:
            try: s=replay(par,u,list(o)); L[hash(s.w.canon(s.w.view))]+=1
            except IndexError: L['other verdict']+=1
        law.append(L)
    cnt['pairs']+=1; cnt['runs']+=2*len(od); cnt['pairs with >1 view']+=len(law[0])>1
    return law[0]==law[1] and 'other verdict' not in law[0]
if __name__=='__main__':
    mode,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    def many(lax=''):
        def one(s): ST.clear(); return pair(s,lax=lax,cnt=ST),dict(ST)
        r=pmap(one,range(a,b)); return [x[0] for x in r].count(False),sorted(total(x[1] for x in r).items())
    if mode=='pairs': print('weak',WEAK,'scripts',b-a,'different laws',*many())
    if mode=='drop':
        for l in ['e','K','nf','v','pk','rcm','kind']: print('weak',WEAK,'condition dropped',l,many(l)[0],'of',b-a,flush=True)
