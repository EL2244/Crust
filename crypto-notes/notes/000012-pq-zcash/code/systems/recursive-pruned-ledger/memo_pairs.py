# The stop rule of the memo game as a signature of each side; plays with one signature must have one view, up to the order of pairs and entries.
# One KEM key an account, so that equal keys show accounts. View = closure on the table of hash calls. Usage: WORLDS DEEP [clauses to drop].
# ROW: mode. KEYS=hostile: payee keys of the ideal KEM that are flat (one ct, known ss) or copy the ct of another entry. PADA=1: pad 1 also reads the last descriptor.
import os, sys, random, itertools as I, hashlib, wallet
from rule_attacks import *
HK=os.environ.get('KEYS')=='hostile'; PADA=os.environ.get('PADA')=='1'
if HK:
    M=wallet.Memo; pad0,enc0,scan0,chk0,init0=M.pad,M.enc,M.scan,M.chk,wallet.Draft.__init__
    M.pad=lambda s,a,i,*x:pad0(s,a,i,*(x+(s.P.curA,) if PADA and a==1 else x))
    M.enc=lambda s,ek,m:s.P.flat[ek] if ek in getattr(s.P,'flat',{}) else enc0(s,ek,m)
    M.scan=lambda s,avk,vr,b,view=False:(setattr(s.P,'curA',b.As[-1]),scan0(s,avk,vr,b,view))[1]
    M.chk=lambda s,q,avk,vr:(setattr(s.P,'curA',q.hd.As[-1]),chk0(s,q,avk,vr))[1]
    def init(s,P,cells,fn,vb=0,id=0,ext=0,memo=0,*a,**k): init0(s,P,cells,fn,vb,id,ext,(lambda d:(setattr(P,'curA',d.hd.As[-1]),memo(d))[1]) if callable(memo) else memo,*a,**k)
    wallet.Draft.__init__=init
sm=lambda x:isinstance(x,(bool,str)) or x is None or -999<x<999
def flat(a): return [y for x in a for y in(flat(x) if isinstance(x,tuple) else [x])]
class World:
    def __init__(s,seed):
        R=random.Random(seed); w=mk(os.environ.get('ROW','qu'),(),memo_on=True,C=3,salt=seed); P=s.P=w.P; P.g=1; X=s.X=Memo(P,2); tt=1+seed%3 if 'ROW' in os.environ else 1; ac=dict(A=Acct(P,t=tt,n=min(2*tt-1,4),bad=0),B=Acct(P),V=Acct(P)); ik=X.key(ac['V'].vr,0,0); h=w.ev.adr()
        s.xs=R.choice(['AA','AB','BA','AB','AV','VA','VV','BV']); s.ad={k:(a,ac[a].adr(2,P.fresh())) for k,a in zip(('a0','b0','v0','x1','x2'),'ABV'+s.xs)}; s.ad['h']=(None,h); s.ad['hc']=(None,h.cp(ek=s.ad['a0'][1].ek)); s.ad['ht']=(None,s.ad['a0'][1].cp(tau=h.tau))
        z=[]; s.cp=None; s.bad=0
        if HK: z=[P.fresh() for _ in range(7)]; P.flat={z[0]:(z[1],z[2]),z[5]:(z[1],z[6])}; s.ad['hf']=(None,h.cp(ek=z[0])); s.ad['hg']=(None,h.cp(ek=z[5])); s.ad['hk']=(None,h.cp(ek=z[3]))
        nt={a:[(s.ad[k][1].j,Note(pk=s.ad[k][1].pk,v=3,psi=P.fresh(),rcm=P.fresh())) for _ in range(4)] for a,k in zip('ABV',('a0','b0','v0'))}; s.init=z+[ik,w.ev.devs[0].seed]+[x for k in('a0','b0','v0','h') for x in s.ad[k][1].values()]+[x for a in 'ABV' for j,N in nt[a] for x in(N.psi,N.rcm)]
        s.pl=[]; s.desc=[s.xs]; made=[]; s.lst=[('in',a,ac[a].full(*nt[a][0])) for a in 'AV']
        for n in range(R.choice([1,2,2,2] if HK else [1,1,2])):
            if n and HK: e=R.choice(X.parse(s.pl[0].d.hd.memo)[1]); P.flat[z[3]]=(e[-1],z[4]); p0=s.pl[0]; s.cp=next((i for i,(y,N) in enumerate(zip(p0.d.ys,p0.fit)) if (e[5]^X.pad(3,0,y.r,P.H('hct',e[-1])))%B64==N.v and (e[5]^X.pad(3,0,y.r,P.H('hct',e[-1])))//B192<9),-1)
            a=R.choice('ABV'); ins=[nt[a].pop(0) for _ in range(R.choice([1,1,2]) if not n else 1)]
            if made and R.random()<.6: a,x=R.choice(made); ins=[nt[a].pop(0),x]
            to=[(R.choice(['a0','v0','x1','hf','hf','hg','own']+['hk','hk']*n if HK else ['a0','v0','x1','x1','x2','h','hc','ht','own']),R.choice([1,1,0]),R.choice([0,0,1])) for _ in range(R.choice([0,1,1,2,2,2]))]; to.sort(key=lambda y:y[0]=='own'); vr=R.choice([0,1]); cap=sum(N.v for _,N in ins)-sum(y[1] for y in to)-vr
            if cap<1: vr,cap=0,cap+vr
            d=ac[a].pay(ins,[(s.ad[k][1],v,(t,)) for k,v,t in to if k!='own'],cap,[v for k,v,t in to if k=='own'],exp=9,eb=INF,sign=False); outs=d.outs(); fit=[next(N for N in outs if N==X.note(y.a.pk,N.psi,y.r,X.fp(y.a),N.v,y.text,X.hra(y.a))) for y in d.ys]; ret=next(N for N in outs if N.pk==d.fn[0]); jj=X.mine(ac[a].avk,ac[a].vr,d.hd)[0]
            s.pl.append(Rec(a=a,d=d,to=to,fit=fit,ret=ret,void=[N for N in outs if N.pk==0][:2],i=len(ins),f={(e,fee):d.form(w.ch,0,fee,e=e) for e in(0,1) for fee in(0,1)})); s.desc.append((a,len(ins),to,vr,cap))
            made+=[(a,(jj,ret)),(a,(jj,d.chg(0)))]+[(a if k=='own' else s.ad[k][0],(y.a.j,N)) for (k,_,_),y,N in zip(to,d.ys,fit) if k=='own' or s.ad[k][0]]
        for p in s.pl if HK else ():   # devices accept; true scans give the rows of the table
            P.off=P.off|{'dOwnMax'}; ac[p.a].press(p.d.req(0,len(p.d.cells))); f=p.f[0,0]
            for a in 'ABV':
                want={ncm(P,N) for (k,_,_),N in zip(p.to,p.fit) if (p.a if k=='own' else s.ad[k][0])==a}|({ncm(P,p.ret),f.cmx} if a==p.a else set()); s.bad+={ncm(P,g[1]) for g in X.scan(ac[a].avk,ac[a].vr,f)}!=want
        s.lst+=[('made',a,ac[a].full(*x)) for a,x in made[-2:]]; [P.nf(nmk(P,N),f) for *_,N in s.lst for f in(1,3)]; s.desc.append([x[:2] for x in s.lst])
        for k,(a,x) in s.ad.items(): X.fp(x)
        big=lambda x:[] if sm(x) or x==X.par else [x%B128] if x//B128<999 else [x]; s.call={v:(t,a) for (t,a),v in P.memo.items() if t not in('nd','hn','span','an','gap')}; s.use={}; s.need={}
        for v,(t,a) in s.call.items():
            q={y for x in flat(a) for y in big(x)}; s.need[v]=len(q)
            for y in q: s.use.setdefault(y,[]).append(v)
        pads=[v for v,(t,a) in s.call.items() if t=='mpad' and a[-1]!=5]; s.xor={}
        for p in s.pl:
            for y in p.d.hd.memo:
                for q in pads:
                    x=y^q
                    if x in s.call or x//B128<999 or(x%B64<999 and x//B192<999): s.xor[y]=(q,x,[] if sm(x) else [x%B128] if x//B128<999 else [x] if x in s.call else [x//B64%B128])
        s.mv=[('Show',k) for k in('x1','x2')]+[('List',i,f) for i in range(len(s.lst)) for f in(1,3)]
        for n,p in enumerate(s.pl): s.mv+=[(k,n,'fit',i) for i in range(len(p.fit)) for k in('Open','Tell')]+[('Open',n,'ret',0)]+[('Open',n,'void',i) for i in range(len(p.void))]+[('Open',n,'chg',f) for f in(0,1)]
    def play(s,rel,ms,drop=()):
        P,X=s.P,s.X; sh=list(s.init)+[s.ad[k][1].j for k in('x1','x2') if s.ad[k][0]=='V']; sig=[tuple(x=='V' for x in s.xs) if 'viewed' not in drop else 0]; pat={s.ad[k][1].pk:k for k in('a0','b0','v0','h')}; seen=['A','B','V']; sa=set(); nfs={}; num=[]
        if 'zero' not in drop: pat[0]='zero'
        new=lambda x:pat.setdefault(x,len(pat))
        def see(k,a):
            if a and k not in sa and k not in('a0','b0','v0'): sa.add(k); seen.append(a)
        def opn(kind,n,what,i):
            p=s.pl[n]; N=p.d.chg(i) if what=='chg' else p.ret if what=='ret' else p[what][i]; sh.extend([N.pk,N.psi,N.rcm]); g=[kind,n,what=='chg' and i+1,N.v,new(N.pk),new(N.rcm) if 'rcm' not in drop else 0]; num.append(N.v)
            if kind=='Tell':
                y=p.d.ys[i]; k=p.to[i][0]; g.append(n==0 and i==s.cp and any(t[0]=='hk' for t in s.pl[-1].to)); sh.extend([y.r,X.hr(y.a.ek,y.a.pk,y.a.tau),y.a.j]); num.append((y.text,y.own)); g+=[y.text if 'text' not in drop else 0,y.own if 'inner' not in drop else 0]; see((n,i) if y.own else k,(p.a if 'ownacct' not in drop else None) if y.own else s.ad[k][0] if 'toldacct' not in drop else None)
            sig.append(tuple(g))
        for n,p in enumerate(s.pl):
            ex=[i for i,(k,_,_) in enumerate(p.to) if k!='own' and s.ad[k][0] in(None,'V')]; sig.append(('Plan',p.d.hd.n,[p.to[i][0] for i in ex] if 'exposed' not in drop else len(ex),rel[n],p.i if len({e for e,_ in rel[n]})>1 and 'spends' not in drop else 0))
            for i in ex: opn('Tell',n,'fit',i)
        for m in ms:
            if m[0]=='Show': a,x=s.ad[m[1]]; sh.extend(x.values()); sig.append(('Show',new(x.pk),m[1] if a=='V' and 'lateshow' not in drop else 0)); see(m[1],a)
            elif m[0]=='List': q=P.nf(nmk(P,s.lst[m[1]][2]),m[2]); sh.append(q); sig.append(('List',m[2])); nfs.setdefault(q,set()).add(len(sig))
            else: opn(*m)
        if 'account' not in drop: sig.append(tuple(seen.index(a) for a in seen))
        un=[]
        for n,p in enumerate(s.pl):
            fs=[p.f[r] for r in rel[n]]; sh+=fs[0].As+list(fs[0].memo[1:3])+[f.cmx for f in fs]+([f.ot for f in fs] if P.R.eo else []); un+=list(fs[0].memo[3:])+[x for f in fs for q in f.pairs for x in q]
            for k,a in enumerate(x for c in p.d.cells for x in c.acts):
                if a.kind=='s': [nfs.setdefault(x,set()).add((n,k)) for f in fs for x in f.pairs[k]]
        if any(len(v)>1 for v in nfs.values()) and 'nf' not in drop: return None
        K=set(); op=set(); need=dict(s.need); todo=sh+un+[v for v,c in need.items() if c==0]; op.update(v for v,c in need.items() if c==0); ys=[y for y in sh+un if y in s.xor]
        while 1:
            while todo:
                x=todo.pop()
                if x in K: continue
                K.add(x)
                for v in s.use.get(x,()):
                    need[v]-=1
                    if not need[v]: op.add(v); todo.append(v)
            todo=[z for y in ys for q,x,fs in [s.xor[y]] for z in(fs if q in K else [q] if fs and all(f in K for f in fs) else []) if z not in K]+[m for c,(ek,m) in P.kem.items() if c in K and ek in op and m not in K]
            if not todo: break
        first={}
        for i,x in enumerate(sh): first.setdefault(x,i)
        memo={}
        def rec(x):
            if x not in memo: t,a=s.call[x]; memo[x]=hash((t,tuple(nm(y) for y in flat(a))))
            return memo[x]
        nm=lambda x:x if sm(x) else ('s',first[x]) if x in first else rec(x) if x in op else 'u'
        mult=collections.Counter(s.xor[y][0] for y in set(ys) if HK)
        view=[s.bad,num,[(nm(x),rec(x) if x in op else 0) for x in sh[len(s.init):]]]; cnt={}
        for x in un: cnt[x]=cnt.get(x,0)+1
        for n,p in enumerate(s.pl):
            fs=[p.f[r] for r in rel[n]]; pd=[]
            for k in range(fs[0].n): ws=[x for f in fs for x in f.pairs[k]]; pd.append(str([(nm(x),ws.index(x),cnt[x]) for x in ws]))
            def rd(y,fld=0):
                if y not in s.xor or s.xor[y][0] not in op: return (nm(y),cnt.get(y),mult.get(s.xor[y][0],1) if y in s.xor else 1)
                x=s.xor[y][1]; return x if sm(x) else (nm(x%B128),pd[x//B128]) if x//B128<999 else nm(x) if x in s.call else (x%B64,nm(x//B64%B128),x//B192 if fld else pd[x//B192])
            es=X.parse(fs[0].memo); view+=[sorted(pd),[rd(y,1) for y in es[0]],sorted(str([rd(y) for y in e]) for e in es[1])]
        return str(sig),str(view)
REL=[[(0,0)],[(0,0),(0,1)],[(0,0),(1,0)]]; hh=lambda x:hashlib.sha256(x.encode()).digest()[:8]
def run(a,b,drop,deep):
    T={}; n=0
    for seed in range(a,b):
        W_=World(seed); assert not W_.bad or not PADA, seed; R=random.Random(seed); seqs=[()]+[(m,) for m in W_.mv]+list(I.product(W_.mv,repeat=2)); seqs=(seqs if len(W_.pl)==1 else R.sample(seqs,150))+[tuple(R.choices(W_.mv,k=R.choice([3,3,4]))) for _ in range(deep)]
        for ms in seqs:
            rel=[R.choice(REL) for _ in W_.pl]; r=W_.play(rel,ms,drop)
            if r: n+=1; e=T.setdefault(hh(r[0]),{}).setdefault(hh(r[1]),[0,(seed,rel,ms)]); e[0]+=1
    return n,T
if __name__=='__main__':
    N,deep=int(sys.argv[1]),int(sys.argv[2])
    for drop in sys.argv[3:] or ['']:
        rs=pmap(lambda i:run(i,min(i+30,N),(drop,),deep),range(0,N,30))
        T={}
        for n,t in rs:
            for k,v in t.items():
                for x,e in v.items(): q=T.setdefault(k,{}).setdefault(x,[0,e[1]]); q[0]+=e[0]
        bad=[v for v in T.values() if len(v)>1]; tot=lambda v:sum(e[0] for e in v.values()); print('drop',drop or 'nothing','plays',sum(n for n,_ in rs),'signatures',len(T),'allowed pairs',sum(tot(v)*(tot(v)-1)//2 for v in T.values()),'signatures with two views',len(bad),flush=True)
        for v in sorted(bad,key=lambda v:sum(len(e[1][2])+3*len(e[1][1]) for e in list(v.values())[:2]))[:4 if not drop else 1]:
            for e in list(v.values())[:2]: print('   ',World(e[1][0]).desc,e[1])
