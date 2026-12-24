# Paired plays with memos (argument: pairs). The closure of the adversary is computed on the table of hash calls, with xor pads, packed fields,
# small numbers and ideal Dec; a frame is read up to places. Active part: copied and mauled entries must give no row.
import sys, random, collections
from rule_attacks import *
def close(P,shown,memos):
    K=set(shown); sm=lambda x:isinstance(x,(bool,str)) or x is None or (isinstance(x,int) and -999<x<999); pars={Memo(P,v).par for v in(1,2,4)}
    kn=lambda x:sm(x) or (all(map(kn,x)) if isinstance(x,tuple) else x in K or x in pars or (x//B128<999 and x%B128 in K)); op={}; ch=True; plain=set()
    while ch:
        ch=False
        for (t,a),v in list(P.memo.items()):
            if v not in op and all(map(kn,a)): op[v]=t; K.add(v); ch=True
        for c,(ek,m) in P.kem.items():
            if c in K and op.get(ek)=='kek' and m not in K: K.add(m); ch=True
        for (y,pad,x) in memos:     # y = x xor pad is shown
            fs=[x%B128] if x//B128<999 else [x//B64%B128] if x%B64<999 and x//B192<999 else [x]
            if pad in K and (y,x) not in plain: plain.add((y,x)); K.update(fs+[x]); ch=True
            if pad not in K and all(map(kn,fs)) and not sm(x): K.add(pad); ch=True
    return K,op,plain
def side(seed,b,row,off,drop):
    R=random.Random(seed); S=random.Random(seed*2+b); w=mk(row,off,memo_on=True,C=3,nmax=6,salt=(seed,b)); P=w.P; X=Memo(P,2); t=S.choice([1,2]); acc=[Acct(P,t=t,n=2*t-1,bad=0),Acct(P),Acct(P),Acct(P)]; vw=acc[3]; shown=[X.key(vw.vr,0,0),w.ev.devs[0].seed]; w.ev.adr()
    for i in(0,1): X.ek(X.dk(shown[0],i)); X.ek(X.dk(X.key(w.ev.vr,0,0),i))
    perm=[0,1,2]; S.shuffle(perm); held=[]; part=[R.randrange(3) for _ in range(3)]
    for y,g_ in enumerate(part): held.append(acc[perm[g_] if drop!='account' or not b else perm[0]].adr(2,P.fresh())); shown+=list(held[-1].values())
    va=vw.adr(2,P.fresh()); shown+=list(va.values()); forms=[]; told=[]; plans=[]
    for n in range(2):
        a=acc[S.choice([0,1,2,3])]; N=w.give(a,25); shown+=[N.pk,N.psi,N.rcm]; kinds=[R.choice(['shut','told','open','view','none']) for _ in range(2)]; to=[]; own=[]; tl=[]
        for k in kinds:
            v,tx=R.randint(1,5),R.randint(1,5); hi=R.randrange(3)
            if k=='none': k=S.choice(['none','shut','own'])
            if drop=='open' and b and k in('open','view'): k='shut'
            if drop=='value' and b: v+=1
            if drop=='text' and b: tx+=1
            if k=='told' and drop=='inner' and b: own.append(v); tl.append(-1); continue
            if k=='shut': to.append((S.choice(held+[acc[S.randrange(3)].adr(2,P.fresh())]),S.randint(1,5),(S.randint(1,5),)))
            if k=='told': tl.append(len(to)); to.append((held[hi if drop!='told' or not b else (hi+1)%3],v,(tx,)))
            if k in('open','view'): to.append((va if k=='view' else w.ev.adr(),v,(tx,)))
            if k=='own': own.append(1)
        ex=[w.give(a,1) for _ in range(S.randint(0,1))]; pad=[w.give(a,1)]*(len(to)+len(own)+len(ex)<2 and (drop!='cells' or not b)); ins=[N]+ex+pad
        if len(ins)+len(to)+len(own)<3 and (drop!='cells' or not b): ins.append(w.give(a,1))
        d=a.pay([(0,x) for x in ins],to,2,own[:1],exp=30,eb=INF); plans.append((a,d)); told+=[d.ys[i] for i in tl]
    w.to(14); memos=[]
    for a,d in plans:
        for fee in range(R.randint(1,2)):
            f=d.form(w.ch,14,fee); forms.append(f); shown+=f.As+[x for p in f.pairs for x in p]+[f.cmx]+list(f.memo)+([f.ot] if P.R.eo else [])
        pads={v for (t_,a_),v in P.memo.items() if t_=='mpad' and a_[-1]!=5}; vals=set(P.memo.values()); memos+=[(y,p,y^p) for y in f.memo for p in pads if (y^p) in vals or (y^p)//B128<999 or ((y^p)%B64<999 and (y^p)//B192<999)]
    for y in told: shown+=[y.r,y.a.pk,X.hr(y.a.ek,y.a.pk,y.a.tau),y.a.j]
    K,op,plain=close(P,shown,memos); cl=lambda x:next((i for i,h_ in enumerate(held+[va]) if x in h_.values()),None); sig=[]; pl=dict(plain); cnt=collections.Counter(x for f in forms for x in set(f.As+[u for p in f.pairs for u in p]+[f.cmx]+list(f.memo)))
    rd=lambda x:('n',x) if x<999 else ('jp',cl(x%B128),x%B128//B120) if x//B128<999 else ('box',x%B64,cl(x//B64%B128)) if x%B64<999 and x//B192<999 else ('w',cl(x),op.get(x))
    real=lambda y:y in pl and op.get(y^pl[y])=='mpad'
    for f in forms:
        es=X.parse(f.memo); e_=lambda e:tuple((rd(pl[y]) if real(y) else op.get(y),cnt[y]) for y in e)
        sig.append((f.n,len(f.memo),sorted(map(str,map(e_,f.pairs))),e_(f.As+[f.cmx,f.ot]),e_(es[0])+(pl[es[0][1]]//B192 if real(es[0][1]) else 0,),sorted(map(str,map(e_,es[1])))))
    two=collections.Counter(p for y,p,x in set(memos)); sig.append(('pad on two texts',max(two.values())>1))
    keys=tuple(h_.ek==g_.ek for h_ in held for g_ in held); flag=0
    for (a,d),f in [(p,p[1].form(w.ch,14,0)) for p in plans]:   # active: best use of what is known
        for e in X.parse(f.memo)[1]:
            pd={i:next((p for y,p,x in memos if y==e[i] and p in K),None) for i in range(5)}; made=P.kem[e[-1]][1] not in K
            for ad in held+[y.a for y in told]:
                def ed(X,d2,m):
                    y=w.ev._k['ys'][0]; p,c=next((p,c) for p,c in enumerate(d2.cells[0].acts) if c.kind=='o' and c.v==3); cm=ncm(P,c.N); hr=X.hr(ad.ek,ad.pk,ad.tau); box=X.entry(1,y,c.N,p,ct=e[-1])[5:]
                    In=((ad.j+B128*p)^(pd[0] or 0),y.r^(pd[1] or 0),e[2],ad.pk^(pd[3] or 0),e[4]); Out=((ad.j+B128*p)^X.pad(0,0,5),y.r^X.pad(6,0,5,cm),5^(pd[2] or 0),ad.pk^X.pad(7,0,5,cm),hr^(pd[4] or 0))
                    return [m[0],f.memo[1:3],(In if made else Out)+box]
                g_=w.ev.pay([],[(ad,3,(1,))],0,vb=-3,id=5,edit=ed).form(w.ch,14); off_=P.off; P.off=off_|{'sOut'}; flag+=any(X.scan(u.avk,u.vr,g_) for u in acc); P.off=off_
    return str(sig),keys,flag,len(set(part))
def trial(n,off=(),drop=None):
    df=fl=ok=0; ks=[collections.Counter(),collections.Counter()]
    for s in range(n):
        try: r=[side(s,b,['qu','sp','cy','e'][s%4],off,drop) for b in(0,1)]
        except Refuse: continue
        ok+=1; df+=r[0][0]!=r[1][0]; fl+=bool(r[0][2]+r[1][2])
        for b in(0,1): ks[b][r[b][3]==3 and sum(r[b][1])>3]+=1
    return 'pairs %d frames differ %d flags %d shared key across accounts %d/%d'%(ok,df,fl,ks[0][True],ks[1][True])
if __name__=='__main__':
    n=int(sys.argv[1]); print('full',trial(n),flush=True)
    for d_ in 'account open value text told inner cells'.split(): print('drop',d_,trial(40,(),d_),flush=True)
    for o in 'pad0.0 pad1.0 pad1.1 pad2.0 pad2.1 pad2.2 pad3.0 pad3.1 pad4.0 pad4.1 pad5.0 pad5.1 pad5.2 pad6.0 pad6.1 pad7.0 pad7.1 pad6.1+pad7.1 pad2.1+pad2.2 kc.0 kc.1 kc.2 kc.3 kc.2+kc.3 hr.at seed.hr fil.A i_own_rcm i_mk_nk'.split(): print('mutant',o,trial(40,tuple(o.split('+'))),flush=True)
