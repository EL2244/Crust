# Active search on memos (FROM TO [mutants]). In forms that the adversary can prove, Scan may list only rows read by In on a ct that is not closed, for a seen address.
import sys, random, itertools as I
from memo_frames import *
def play(seed,off):
    R=random.Random(seed); w=mk(['qu','cy','e'][seed%3],off,memo_on=True,C=3,salt=seed); P=w.P; X=Memo(P,2); a,b,vw=Acct(P),Acct(P),Acct(P); acc=[a,b,vw]; ikv=X.key(vw.vr,0,0); shown=[ikv,w.ev.devs[0].seed]; ea=w.ev.adr()
    for i in(0,1): X.ek(X.dk(ikv,i)); X.ek(X.dk(X.key(w.ev.vr,0,0),i))
    s1,s2,u1,t1=[b.adr(2,P.fresh()) for _ in range(4)]; v1,v2=vw.adr(2,P.fresh()),vw.adr(2,0); shown+=list(s1.values())+list(s2.values())+list(v1.values())+[v2.j,v2.ek]; fs=[]; chg=[]; told=[]; memos=[]; T=lambda:(R.randint(1,5),)
    for pay,to,own,tell,rel in((a,[s1,u1],(),[],1),(a,[t1,ea],(),[0],1),(a,[v1],(2,),[1],1),(vw,[s2],(1,),[0,1],0),(b,[],(),[],1)):
        d=pay.pay([(0,w.give(pay,25))],[(x,R.randint(1,5),T()) for x in to],2,own); f=d.form(w.ch,len(w.ch),1); told+=[d.ys[i] for i in tell]
        for N in d.outs()+[d.chg(1)]:
            if N.pk in(u1.pk,d.fn[0]) or any(N.pk==y.a.pk for y in told): shown+=[N.pk,N.psi,N.rcm]
        if rel:
            chg.append((d.fn[0],d.fn[1],f))
            fs.append(f); shown+=f.As+[x for p in f.pairs for x in p]+[f.cmx]+list(f.memo); pads={v for (t_,a_),v in P.memo.items() if t_=='mpad' and a_[-1]!=5}; vals=set(P.memo.values())
            memos+=[(y,p,y^p) for y in f.memo for p in pads if (y^p) in vals or (y^p)//B128<999 or ((y^p)%B64<999 and (y^p)//B192<999)]
    for y in told: shown+=[y.r,y.a.pk,X.hr(y.a.ek,y.a.pk,y.a.tau),y.a.j]
    K,op,plain=close(P,shown,memos); K|={x//B64%B128 for y,x in plain}; kn=lambda x:x if x in K else 77; seen={x.j for x in(s1,s2,v1,t1)}; n=fl=ok=0
    tg=[Rec(j=kn(x.j),pk=kn(x.pk),ek=kn(x.ek),hr=kn(X.hr(x.ek,x.pk,x.tau))) for x in [s1,u1,t1,v1,v2]+[y.a for y in told]]
    io=told[-1].a; tg+=[Rec(j=j,pk=pk,ek=ek,hr=X.hr(ek,pk,X.key(ikv,9,j,pk))) for j,pk,ek in((io.j,io.pk,X.ek(X.dk(ikv,X.key(ikv,5,io.j)%2))),(v2.j,v1.pk,v2.ek),(v2.j,ea.pk,v2.ek),(v1.j,v1.pk,X.ek(X.dk(ikv,1-X.key(ikv,5,v1.j)%2))))]+[tg[1].cp(ek=s1.ek,j=s1.j),tg[2].cp(ek=s1.ek),tg[2].cp(ek=s2.ek),tg[0].cp(ek=s2.ek),tg[-2].cp(ek=s1.ek)]+[Rec(j=kn(u1.j),pk=u1.pk,ek=e,hr=X.hr(e,u1.pk,0)) for e in(s1.ek,s2.ek)]
    ents=[(f,e) for f in fs for e in X.parse(f.memo)[1]]
    for ad in tg:
        for xi in [9]+[y.r for y in told]:
            j2=R.choice([ad.j,ad.j,ad.j^1]); sd=X.seed(xi,X.fp0(j2,ad.pk,ad.hr),3,(1,),ad.hr); d=w.ev.plan([],[(ad.pk,3,sd),(0,0),(0,0)],(fp_:=R.choice(chg))[0:1]+(0,0),vb=-3,id=5,sign=False); g=d.form(w.ch,len(w.ch)); p,N=next((p,c.N) for p,c in enumerate(d.cells[0].acts) if c.v==3); cm=ncm(P,N)
            fresh=X.enc(ad.ek,R.getrandbits(99)); cts=[(None,)+fresh]+[(None,88,X.dec(X.dk(ikv,i),88)[1]) for i in(0,1)]+[(e,e[-1],P.H('kK',*P.kem[e[-1]]) if P.kem[e[-1]][1] in K else None) for f,e in ents]
            for e,c,ss in cts:
                h=P.H('hct',c); want=(ad.j+B128*p,xi,5,ad.pk,ad.hr); mus=[5,X.pad(5,0,77,P.H('he',ad.ek),h)]+([X.pad(5,0,ss,P.H('he',k_),h) for k_ in {ad.ek,P.kem.get(c,(ad.ek,))[0]}] if ss else []); C_=[set() for _ in range(5)]
                for mu in mus: C_[0].add(want[0]^X.pad(0,0,mu)); C_[1].add(xi^X.pad(6,0,mu,cm)); C_[3].add(ad.pk^X.pad(7,0,mu,cm))
                C_[2].add(5^X.pad(1,0,77,h)); C_[4].add(ad.hr^X.pad(2,0,77,h,cm))
                for i in range(5):
                    if e: C_[i]|={e[i]}|{want[i]^q for y,q,x in memos if y==e[i] and q in K}|({e[0]^(B128*(p^o)) for o in range(6)} if i==0 else set())
                    C_[i]=C_[i] or {1}
                box=tuple(x^X.pad(3,i,xi,h) for i,x in enumerate((3+B64*ad.j+B192*p,1))); closed=bool(e) and ss is None; box2=(box[0]^(B64*(ad.j^j2)),box[1])
                In=[(x0,x1,1,x3,1) for x0,x1,x3 in I.product(C_[0],C_[1],C_[3])]; Out=[(x0,x1,x2,x3,x4) for x0,x1,x2,x3,x4 in I.product(*C_) if x2!=1]
                for ws in In+R.sample(Out,min(len(Out),40))+[(want[0]^X.pad(0,0,5),xi^X.pad(6,0,5,cm),x2,ad.pk^X.pad(7,0,5,cm),x4) for x2 in C_[2] for x4 in C_[4]]:
                    for bx in [box]+([e[5:-1]] if e else [(box[0]^7,box[1]),box2]):
                        f0=fp_[2]; rec=R.choice([f0.memo[1:3],(f0.memo[1]^fp_[1]^d.fn[1],f0.memo[2]^2),tuple(x^X.pad(4,i,77,g.As[-1]) for i,x in enumerate((d.fn[1],B64*kn(X.mine(a.avk,a.vr,f0)[0]))))]); g.memo=(X.par,)+rec+ws+bx+(c,); n+=1; o_=P.off; P.off=o_|{'sOut'}
                        for u in acc:
                            for r in X.scan(u.avk,u.vr,g):
                                good=not closed and r[0] in seen and r[1].pk==u.pk(r[0]) and c in P.kem and ncm(P,r[1])==cm and P.kem[c][0]==X.adr(u.avk,u.vr,r[0]).ek; ok+=good; fl+=not good
                        P.off=o_
            if fl: return n,ok,fl
    return n,ok,fl
def needed():
    "the pairs and the memo entries of one payment without which the payee is not credited"
    w=mk('cy',(),memo_on=True,C=3); P=w.P; X=Memo(P,2); d=w.al.pay([(0,w.give(w.al,9)),(0,w.give(w.al,9))],[(w.bo.adr(),5,(1,))],1); f=d.form(w.ch,2); got=lambda g:bool(X.scan(w.bo.avk,w.bo.vr,g))
    return 'pairs whose removal stops the credit %s (true %s); entries %s of %d'%([p for p in range(f.n) if not got(f.cp(pairs=f.pairs[:p]+[(1,2)]+f.pairs[p+1:]))],[i*3+p for i,c in enumerate(d.cells) for p,x in enumerate(c.acts) if x.kind=='o' and x.v==5],[i for i in range(2) if not got(f.cp(memo=f.memo[:3+8*i]+(1,)*8+f.memo[11+8*i:]))],2)
if __name__=='__main__':
    T=sys.argv[3:] or ['']; S_=range(int(sys.argv[1]),int(sys.argv[2])); it=iter(pmap(lambda x:play(x[1],tuple(x[0].split('+')) if x[0] else ()),I.product(T,S_)))
    for o in T: r=[next(it) for _ in S_]; print(o or 'full','plays',len(r),'memos tried',sum(x[0] for x in r),'allowed rows',sum(x[1] for x in r),'plays with a forbidden row',sum(x[2]>0 for x in r))
    if len(sys.argv)==3: print(needed())
