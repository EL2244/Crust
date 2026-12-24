# replays, moved change, kinds of items
zr=lambda p,ed=None,w=W,**k:zrel(Zh,p,w.F,ed,**k); news=lambda X:[i.update(s=rb(32)) for w in X for i in w['in'] if not i['re']]
def free(f,X): X[0].update(w=0,cap=0,vo=[0,0]); news(X); return refit(f.but(tp=b'',vbal=0,fee=0),X)
def fee0(): p=zp([],tin=[cz]); w=fork(W); a=zr(p,free,ts=[]); r=w.add(forge(w.F,[a])); b=zr(p,free,w,ts=[]); assert a.f.m==b.f.m and a.f.cm==b.f.cm; return r or tr(w,forge(w.F,[b]))
Pv('fee 0: a form with no input mined twice','vform.floor',fee0,'ln')
def twin(): p=zp([],tin=[cz]); w=fork(W); w.mine([ob(zr(p))]); return tr(w,forge(w.F,[zr(p,lambda f,X:(news(X),refit(f,X))[1],w)]))
Pv('a deposit mined twice on new dummies','',twin); o_=rb(64); same=lambda f,X:([w['ow'].__setitem__(j,o_) for g,w in enumerate(X) for j in(0,1) if g+j],refit(f,X))[1]
pos('equal ow, distinct cm',lambda:(lambda a,b:len(set(a.f.cm+b.f.cm))==8 and good(W,[a,b]))(zr(zp(NZ[:1],n=4),same),zr(zp(NZ[1:2],n=4),same))); th=rb(32)
def grp(f,X): I=sorted(X[0]['in']+X[1]['in'],key=lambda i:-i['re']); X[0]['in'],X[1]['in']=I[:2],I[2:]; X[1]['th']=th+X[1]['th'][32:]; X[1]['lm']=X[0]['lm']; return same(f,X)
pos('one group in two rings: equal a, distinct cm',lambda:(lambda a,b:a.f.a[1]==b.f.a[1] and len(set(a.f.cm+b.f.cm))==8 and good(W,[a,b]))(zr(zp(NZ[:1],n=4),grp),zr(zp(NZ[1:2],n=4),grp)))
def oneth(): p=A.plan(S,[],rb(32),ins=[],tin=[ca],n=4); p.q['th'][1]=p.q['th'][0]; p.f,p.I,p.ow,p.vo,p.G=build(A.a,p.q)[:5]; return good(W,zrel(A,A.ask(p),S,own=(),ts=p.ts))
pos('one coin th for two groups still proves',oneth)
Pv('w of 2^64 less a little','r.w r.vout r.v0',lambda:ways(W,zr(zp([],tin=[cz]),lambda f,X:(X[0].update(w=2**64-9,vo=[2**64-9-f.fee,V0+11]),refit(f,X))[1])),'l')
pdp=A.ask(A.plan(S,[(to(db),7,b'')],rb(32),ins=[],tin=[ca])); mvc=lambda f,X:(X[0]['ow'].__setitem__(0,rb(64)),refit(f,X))[1]
Pv('pressed deposit, change moved','tr.sig',lambda:ways(W,zrel(A,pdp,S,mvc,own=(),ts=pdp.ts))); Pv('pressed deposit, change moved, a kept','t.a t.ap',lambda:ways(W,zrel(A,pdp,S,lambda f,X:(mvc(f,X),f.but(cm=[cmf(X[0]['ow'][0],f.al[0],0,X[0]['vo'][0]),f.cm[1]]))[1],own=(),ts=pdp.ts)),'l')
def dc():
    w=fork(W); w.mine([ob(Zh.pay(S,[(to(da),0,b'')],rb(32),ins=NZ[:1])[0])]); w.mine(); o=[x for x in A.notes(w.F) if not x['v']]; p=A.ask(A.plan(w.F,[],rb(32),ins=o+NA[:1]))
    def ed(f,X): i=next(i for i in X[0]['in'] if not i['v']); i.update(re=0,s=rb(32),b=ix(f.l),rd=[]); d=X[0]['Dp']; g=refit(f,X); X[0]['Dp']=d; return f.but(nf=g.nf)
    Pv('pressed note of value 0 made a dummy','t.a',lambda:ways(w,zrel(A,p,w.F,ed,own=(),aps=p.ap)),'l')
dc()
if Mq:
    O=merge(S,ob(H[:2])); V('a top twice','vcover.once vnode.twice',lambda:forge(S,[Obj(O.fs,O.tops*2,O.x)])); o=node(S,ob(G4),ob(G4).tops); k=o.tops[0].s; V('the head of group 0 twice','',lambda:forge(S,[Obj(o.fs,o.tops,{k[0]:o.x[k[0]],k[1]:o.x[k[0]]})]))
    def notop(): I,_=items(P,[O.tops],(),O.ct(S)); s=P.close(I[0][1:],sctx(P,S.t,0)); drop(P,I); return forge(S,[O],seals=[s])
    V('seal on heads only','vseal',notop)
    def kind(): c=H[0].fill(S)[0]; c.ok(); return forge(S,[H[0]],seals=[P.close([(1,c)],sctx(P,S.t,0))])
    V('full item sealed as a head','vseal',kind)
V('seal with a pay field not null','vseal',lambda:forge(S,[H[0]],seals=[P.close([(0,H[0].fill(S)[0])],b'\1'+sctx(P,S.t,0)[1:])]))
thief=zrel(A,A.plan(S,[(to(dz),9,b'')],rb(32),ins=NA[:1]),S,own=()); many=[Zh.pay(S,[],rb(32),ins=[o])[0] for o in NZ[:ev('MANY',19)]]; pos('twin: long list',lambda:good(W,many+H[:1])); Pv('approval beside an unrelated leaf, long list','s.ap',lambda:ways(W,thief,many),'n')
