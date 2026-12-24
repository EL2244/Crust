# Attacks on the rules of the recursive ledger; each fails on the full model and wins with the named switches off.
from base_attacks import *
import re as RE, model, chain, wallet
ATK=[]
ROW=dict(qu=dict(au='qu'),sp=dict(au='spread',tmax=4),cy=dict(au='cycle',r=4,tmax=4),e=dict(au='e',r=4,tmax=4))
def at(name,rows,*offs,**par):
    def dec(fn):
        for o in offs:
            for r in rows.split(): ATK.append((name,r,tuple(o.split()),fn,par))
        return fn
    return dec
def mk(r,off,acct=(1,1,0),rk=({},{},{}),h=(0,3,6),**par):
    CFG.update(t=acct[0],n=acct[1],bad=acct[2],dev='whole'); rows=[Row(**{'C':par.get('C',2),**ROW[x],'br':i+1,'h0':h[i],**rk[i]}) for i,x in enumerate(r.split('>'))]
    w=W(off,rows=rows,**par); w.x=set(); w.P.addrs=[]; tableok(w.P) if not rows[0].joint else 0; return w
def runat(fn,r,off,par,t):
    try: w=mk(r,off,**par); w.t=t; fn(w)
    except Refuse as e: return 'refused '+str(e),set()
    return 'mined',w.alarms()|w.x
Z=lambda w:('o',E_(w),0)
def steal(w,c=1,ov={},edit=None,**k):
    N=w.give(w.al,20); d=w.D([[('s',N)]] if c==1 else [[('s',N),Z(w)]]+[[Z(w),Z(w)]]*(c-2)+[[Z(w)]],who=w.al,vb=20,ov=ov,**k); f=d.form(w.ch,len(w.ch))
    if edit: edit(f,d)
    w.mine(f)
def sw(**k):
    def e(f,d):
        for s in f.SW: s.update(k)
    return e
B=lambda w:w.al.bad()
at('threshold lowered','qu sp cy e','polKey','i_au_t',acct=(2,3,1))(lambda w:steal(w,ov={0:{'Q':B(w)}},edit=sw(t=1)))
@at('tree of the thief','qu sp cy e','polKey','i_au_root',acct=(2,3,1))
def _(w): T=Acct(w.P,False,2,2,2); steal(w,ov={0:{'savk':T.avk}},edit=sw(avk=w.al.avk,hv=w.al.hv))
def own(w,both):
    N=w.give(w.al,20); o=w.al.rw; w.al.rw=lambda i:o(i).cp(**({'key':70+i,'tk':80+i} if both else {'tk':80+i} if w.P.R.eo else {'key':70+i})); w.go(w.D([[('s',N)]],who=w.al,vb=20)); del w.al.rw
at('keys off the tree','qu sp cy e','inTree',acct=(2,3,1))(lambda w:own(w,1)); at('key not in the leaf','qu sp cy','i_kl_key',acct=(2,3,1))(lambda w:own(w,0)); at('token key not in the leaf','e','i_kl_tk')(lambda w:own(w,0))
at('one place twice','qu sp','rowSort',acct=(2,3,1))(lambda w:steal(w,ov={0:{'Q':B(w)*2}})); at('one place twice','cy','okMask',acct=(2,3,1))(lambda w:steal(w,ov={0:{'Q':B(w)*2}}))
at('quorum above the rows','qu','rowBound rowSlots',acct=(3,4,2),rk=({'tmax':4},))(lambda w:steal(w,ov={0:{'Q':B(w)}}))
W3=dict(acct=(3,4,2)); QQ=lambda w:B(w)+B(w)[-1:]
at('spread: too few cells','sp','ringRoom',**W3)(lambda w:steal(w,ov={0:{'Q':B(w)}}))
at('spread: place again in the next cell','sp','prevBound',**W3)(lambda w:steal(w,2,{j:{'Q':QQ(w)} for j in(0,1)}))
at('spread: bound below the last place','sp','rowBound',**W3)(lambda w:steal(w,2,{0:{'Q':QQ(w),'b':B(w)[0]},1:{'Q':QQ(w)}}))
at('spread: own bound free','sp','ownBlind','i_sq_b',**W3)(lambda w:steal(w,2,{0:{'Q':QQ(w),'b':B(w)[0]},1:{'Q':QQ(w)}},lambda f,d:f.SW[0].update(b=B(w)[1])))
at('spread: bound before free','sp','prevBlind','i_sq_b',**W3)(lambda w:steal(w,2,{j:{'Q':QQ(w)} for j in(0,1)},lambda f,d:f.SW[1].update(bP=B(w)[0])))
at('spread: range longer than the ring','sp','i_sq_j',**W3)(lambda w:steal(w,1,{0:{'Q':B(w),'hi':2}}))
@at('spread: thief holds the first cell','sp','prevAvk',**W3)
def _(w):
    N=w.give(w.al,20); z=w.P.fresh(); d=w.D([[Z(w),Z(w)],[('s',N)]],rngs=[(0,2,w.ev),(0,2,w.al)],vb=20,ov={0:{'ze':w.P.sq(z,0,0),'z0':z,'b':0},1:{'Q':QQ(w)}}); f=d.form(w.ch,1); f.SW[1].avkP=w.ev.avk; w.mine(f)
@at('two authority files in a bundle','sp>sp','pin i_sq_r',acct=(3,4,2),rk=({'r':2,'tmax':3},{'r':1,'tmax':3}),h=(0,1))
def _(w):
    P=w.P; N=w.give(w.al,20); P.cur=2; d=w.D([[('s',N),Z(w)],[Z(w),Z(w)],[Z(w)]],who=w.al,vb=20,ov={j:{'Q':QQ(w)} for j in range(3)}); f=d.form(w.ch,1); an=w.ch.anc[1][0]
    for j in range(3):
        P.use(P.rows[1]); V(P,an,f,j,f.VW[j]); put(P,P.it(P.D(f,j),an))
        if j==2: P.use(P.rows[0]); f.SW[j].rows*=2
        S(P,f,j,f.SW[j]); put(P,P.it(P.fS(f,j),0))
    w.ch=w.ch.apply([],stamps=[w.ch.close([f],lv=False)])
C2=dict(acct=(2,3,1)); g=lambda f,**k:f.SW[0].update(g=f.SW[0].cp(**k))
at('mask: count starts low','cy','okStart',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)}},edit=lambda f,d:g(f,need=1)))
at('mask: wiped between steps','cy','okOpen','i_ok_mask',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)*2}},edit=lambda f,d:g(f,wipe=1)))
at('mask: count not done','cy','rlZero',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)}})); at('mask: count reopened','cy','okOpen','i_ok_n',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)}},edit=lambda f,d:g(f,need2=0)))
def oth(w): w.pay(w.give(w.al,9)); return w.P.runs[-1].m
at('mask: rows on another message','cy','okMsg',**C2)(lambda w:(lambda m:steal(w,edit=lambda f,d:g(f,rows=[x.cp(m=m) for x in f.SW[0].rows])))(oth(w)))
at('mask: word of another message','cy','rlMsg','i_ok_msg',**C2)(lambda w:(lambda m:steal(w,edit=lambda f,d:g(f,msg=m,**({'msg2':w.P.msg(w.P.tx(f),0,1)} if 'i_ok_msg' in w.t else {}))))(oth(w)))
at('mask: word of another account','cy','rlAvk','i_ok_avk',**C2)(lambda w:steal(w,edit=lambda f,d:g(f,avk=w.ev.avk,t=1,root=w.ev.root,hv=w.ev.hv,rows=[w.ev.rw(0)],**({'avk2':w.al.avk} if 'i_ok_avk' in w.t else {}))))
def man(w,f,v=None,s=None,l=None):
    "leaves by hand: v(j) gives the form and cell index proved for cell j; s(), if given, replaces the leaf proofs"
    P=w.P; an=w.ch.anc[f.l][0]; off=P.off
    for j in range(len(f.As)):
        x,i=v(j) if v else (f,j); V(P,an,x,i,x.VW[i]); put(P,P.it(P.D(x,i),an)); P.ext[P.D(x,i)]=(x.VW[i],P.C)
    if s: s()
    else:
        P.off=off|{'N5V'}
        try: leafs(P,f,an)
        finally: P.off=off
    w.ch=w.ch.apply([],stamps=[w.ch.close([f],l,lv=False)])
@at('mask: word never proved','cy','okKid')
def _(w): P=w.P; f=w.withdraw(w.give(w.al,20),who=w.al).form(w.ch,1); m=P.msg(P.tx(f),0,1); man(w,f,s=lambda:rlS(P,f,0,f.SW[0],P.okw(0,1,m,w.al.avk),0,1,m,w.al.avk))
at('row moved to another txid','e','i_lb_f','i_S_tx')(lambda w:w.go(w.redo(w.pay(w.give(w.al,20)),memo=55)))
@at('proved word moved to another txid','qu cy e','i_S_tx')
def _(w): d=w.pay(w.give(w.al,20)); w.ch.close([d.form(w.ch,1)]); man(w,w.redo(d,memo=55).form(w.ch,1),s=lambda:0)
@at('device takes f from the host','e','eF')
def _(w): d=w.pay(w.give(w.al,20),sign=False); x=w.redo(d,memo=55); w.al.press(d.req(0,1).cp(f=w.P.fS(x.hd,0))); w.go(x)
@at('S of another cell','qu cy','i_S_A')
def _(w):
    P=w.P; N=w.give(w.al,20); f=w.D([[Z(w),Z(w)],[('s',N)]],rngs=[(0,2,w.ev),(0,2,w.al)],vb=20).form(w.ch,1); t=P.tx(f); u=f.cp(As=f.As[:1]*2,SW=f.SW[:1]*2); off=P.off
    def s():
        P.tx=lambda x:t; P.off=off|{'N5V'}
        try: leafs(P,u,0); leafs(P,f.cp(As=LA(f.As),SW=f.SW[:1],VW=[]),0)
        finally: del P.tx; P.off=off
    man(w,f,s=s)
class LA(list):
    def __len__(s): return 1
def itm(w,mkf,alt,fee=0):
    N=w.give(w.ev,5); w.give(w.al,25); d=mkf(N); u=d.form(w.ch,2,fee); f=alt(u); man(w,f,v=lambda j:(u,j))
X30=lambda w:w.name(w.ev,Note(pk=E_(w),v=30,psi=1,rcm=2))
at('item: other vb','qu cy','i_X_vb')(lambda w:itm(w,w.withdraw,lambda u:u.cp(vb=25))); at('item: other fee','qu cy','i_X_fee')(lambda w:itm(w,w.withdraw,lambda u:u.cp(fee=9)))
at('item: other change','qu cy','i_X_cm')(lambda w:itm(w,w.withdraw,lambda u:u.cp(cmx=ncm(w.P,X30(w))))); at('item: other pair','qu cy','i_X_tg')(lambda w:itm(w,w.withdraw,lambda u:u.cp(pairs=[(ncm(w.P,X30(w)),4)])))
at('item: other id','qu cy','i_X_u')(lambda w:(lambda d:(w.go(d),w.wait(3),(lambda u:man(w,u.cp(id=78),v=lambda j:(u,j)))(d.form(w.ch,len(w.ch)))))(w.D([[('o',w.bo.pk(0),5)]],vb=-5,id=77)))
@at('item: other epoch','cy','i_X_e')
def _(w): N=first(w); w.go(w.withdraw(N)); w.wait(1); u=w.withdraw(N).form(w.ch,2); h=len(w.ch); man(w,u.cp(e=1),v=lambda j:(u,j),l=h)
@at('item: other cell before','qu cy','i_X_Ap')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),5)],[('o',E_(w),20)]],ov={1:{'prev':lambda p:p[:3]+((p[3]+20)%256,)+p[4:]}}); f=d.form(w.ch,1); man(w,f,v=lambda j:(f.cp(As=[w.P.cell(f.VW[1].prev),f.As[1]]) if j else f,j))
@at('item: other descriptor','qu cy','i_X_A')
def _(w): N=w.give(w.al,20); x=w.D([[('s',N),Z(w)],[Z(w)]],rngs=[(0,1,w.al),(1,2,w.ev)],vb=20); u=x.form(w.ch,1); f=w.redo(x,cell={'avk':w.ev.avk,'Q':None},act=lambda a:a.update(ak=0)).form(w.ch,1); f.pairs=u.pairs; f.VW[0]=u.VW[0].cp(prev=f.VW[0].prev); man(w,f,v=lambda j:(f if j else f.cp(As=[u.As[0],f.As[1]]),j))
def dead(w,how):
    P=w.P; N,dd=fork(w); w.to(3); f=w.withdraw(N).form(dd,1); P.use(P.rows[0]); a0=dd.anc[1][0]; a=w.ch.anc[3][0]; leafs(P,f,a0); L=lvs(P,f); y=P.sn(L[0][1],L[1][1]); pa=[(0,0)]*(P.ds+1); lw=w.ch.lw(1,3)
    if how=='tab': seal(P,L,w.ch.table([f],3),[a0,0])
    elif how=='mg': join(P,(L[0][1],a0),(L[1][1],0),a)
    elif how=='kid': join(P,(L[0][1],a),(L[1][1],0),a)
    elif how=='open': u=w.D([[Z(w)]],id=9).form(w.ch,3); w.ch.close([u]); pick(P,(words(P,[u])[0],a),y,0,0,'sn')
    else: o=join(P,(L[0][1],a0),(L[1][1],0),a0); how=='it' or lift(P,o,a,{'An':Rec(low=a0,op=lw.op[:3]+(P.climb('span',a0,pa),),path=pa),'In':lw.cp(low=a0),'Low':lw}[how])
    w.ch=w.ch.apply([],stamps=[Rec(fs=[f],l=3,a=a)])
for n_,r_,o_,h_ in[('table','qu','sealTab','tab'),('merge','cy','mgAn','mg'),('unproved child','cy','kid','kid'),('false opening','cy','pickOpen','open'),('root','cy','i_it_a','it'),('lift','cy','liftAn','An'),('lift','cy','i_an_span','An'),('lift path','cy','liftIn','In'),('lift of another anchor','cy','liftLow','Low')]: at('dead fork by '+n_,r_,o_,E=4)(lambda w,h_=h_:dead(w,h_))
at('one place twice','e','uDist',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)*2}})); at('too few slots','e','uCnt',**C2)(lambda w:steal(w,ov={0:{'Q':B(w)}}))
TH=Rec(a=3,tk=5); lks=lambda f,v:[x.update(lk=v) for s in f.SW for x in s.rows[-1:]]; S0=lambda w,f:w.P.fS(f,0)
at('no token inside','e','tokIn')(lambda w:steal(w,ov={0:{'inside':1}})); at('no token outside','e','tokOut')(lambda w:steal(w)); at('riding form in a block','e','paid')(lambda w:steal(w))
at('linked slot off the key','e','uKey')(lambda w:steal(w,ov={0:{'inside':1}},edit=lambda f,d:lks(f,1))); at('token under another key','e','Rcc')(lambda w:steal(w,edit=lambda f,d:f.update(tw=TH)))
at('key that hides no token key','e','i_u_tk')(lambda w:steal(w,edit=lambda f,d:f.update(tw=f.tw.cp(tk=5))))
at('link on another key','e','Lcc','i_cc_u')(lambda w:steal(w,edit=lambda f,d:(f.SW[0].update(o=(f.ot,S0(w,f),1)),f.update(ot=w.P.uk(3,5),tw=TH))))
def otht(w): d=w.pay(w.give(w.al,9)); return w.P.fS(d.hd,0),d.cells[0].rs[0].a
at('link on another approval','e','Lcc','i_cc_f',**C2)(lambda w:(lambda m,a:steal(w,edit=lambda f,d:(f.SW[0].update(o=(f.ot,m,1)),[x.update(a=a) for x in f.SW[0].rows])))(*otht(w)))
@at('words on two keys','e','i_DL_cc','i_DR_u')
def _(w):
    P=w.P; f=w.withdraw(w.give(w.al,20),who=w.al).form(w.ch,1); o=(f.ot,S0(w,f),1); u=P.uk(3,5)
    if 'i_DL_cc' in w.t: f.ot=u
    man(w,f,s=lambda:(link(P,f.As[0],f.SW[0],P.ccw(*o),o),re(P,o[1],u,TH)))
@at('link of another cell','e','i_DL_A')
def _(w): P=w.P; f=w.D([[Z(w),Z(w)],[('s',w.give(w.al,20))]],rngs=[(0,2,w.ev),(0,2,w.al)],vb=20,ov={1:{'inside':1}}).form(w.ch,1); man(w,f,s=lambda:(link(P,f.As[0],f.SW[0],P.cc(f),(f.ot,S0(w,f),2)),re(P,S0(w,f),f.ot,f.tw)))
@at('paid word moved to another txid','e','i_DR_f')
def _(w): P=w.P; d=w.pay(w.give(w.al,20)); w.ch.close([d.form(w.ch,1)]); f=w.redo(d,memo=55).form(w.ch,1); man(w,f,s=lambda:link(P,f.As[0],f.SW[0],P.cc(f),(f.ot,S0(w,f),1)))
@at('opening under another tag','e','pickTag')
def _(w):
    P=w.P; w.give(w.al,20); f=w.withdraw(w.ev.full(0,Note(pk=E_(w),v=20,psi=3,rcm=4))).form(w.ch,1); D=P.D(f,0); a=w.ch.anc[1][0]; re(P,D,f.ot,f.tw); o=pick(P,(P.DR(D,f.ot),0),D,f.ot,0,'DR'); pick(P,join(P,o,o,a),D,D,0,'sn'); man(w,f,v=lambda j:(w.D([[Z(w)]],id=9).form(w.ch,1),0))
# history rows, cache, service
def hist(w,fn):
    N,f,a,q=old(w); P=w.P; y,e=w.y,f.e; ka=P.ka(nmk(P,N)); ch=w.ch
    def run_(ka,hi,lo,out=0,ch=ch,q=None): return [ch.read(q(g_) if q else P.fin(ka,g_),g_,99).cp(ka=ka,live=True,go=g_<hi-1,out=out if g_==lo else None) for g_ in range(hi-1,lo-1,-1)]
    r=fn(P,ka,y,e,run_,ch,f); f.VW[0].ev=r if isinstance(r,Rec) else Rec(ports=[r[0]],picks=[0],rows=r[1]); w.mine(f)
idle=lambda P,**k:Rec(dict(a=0,b=0,path=[(0,0)]*P.d,prev=0,f=0,lo=0,root=0,ka=0,live=False,go=False,out=None),**k)
for o_,fn in [('hGo',lambda P,ka,y,e,R,ch,f:((ka,0,1),[idle(P,ka=ka,prev=ch.recs[y-1][0])]+[x.cp(go=True) for x in R(ka,y,0)])),('gapMk',lambda P,ka,y,e,R,ch,f:((ka,0,1),R(5,e,y,None)+[x.cp(go=True) for x in R(ka,y,0)])),
  ('hPort',lambda P,ka,y,e,R,ch,f:((ka,0,1),[])),('hLive',lambda P,ka,y,e,R,ch,f:((ka,0,1),[idle(P,ka=ka,out=0)])),('hKey',lambda P,ka,y,e,R,ch,f:((ka,0,1),R(5,e,0))),('hLo',lambda P,ka,y,e,R,ch,f:((ka,0,1),R(ka,e,y+1))),
  ('hUse',lambda P,ka,y,e,R,ch,f:((ka,0,0),[])),('hBirth',lambda P,ka,y,e,R,ch,f:((ka,y+1,1),R(ka,e,y+1))),('i_rec_prev',lambda P,ka,y,e,R,ch,f:((ka,0,1),[x.cp(prev=ch.recs[y-1][0]) if x.f==y+1 else x for x in R(ka,e,y+1,None)]+[x.cp(go=True) for x in R(ka,y,0)])),
  ('i_rec_f',lambda P,ka,y,e,R,ch,f:((ka,0,1),[x.cp(f=77) for x in R(ka,e,0,q=lambda g_:P.fin(ka,77))])),('i_rec_lo',lambda P,ka,y,e,R,ch,f:((ka,0,1),[x.cp(lo=0) if x.out==0 else x for x in R(ka,e,y+1)]))]: at('history rows: '+o_,'qu cy',o_)(lambda w,fn=fn:hist(w,fn))
@at('stale record under a later epoch','cy','i_an_e')
def _(w): N=first(w); w.go(w.withdraw(N)); w.to(5); u=w.withdraw(N).form(w.ch,3,e=2); man(w,u,l=5)
def cache(w,how):
    def fn(P,ka,y,e,R,ch,f):
        l=len(ch); o=w.pre.to(l); fst=lambda x:min(i for i in range(l+1) if P.ep(i)==x); LW=lambda c,lo,hi:[c.lw(*p) for p in c.hops(lo,hi)]
        H=lambda c,l,lo,k=ka,l0=None,**kw:hs(P,c.anc[l][0],c.op(l),c.anc[l if l0 is None else l0][0],LW(c,l if l0 is None else l0,l),[(k,lo,1)],R(k,P.ep(l),lo,ch=c),**kw); T=('un',0,e,ka); a=ch.anc[l][0]; fake=lambda a0=a:Rec(a0=a0,a=a0,fs=[T],t=[fact(P,T)]); x=T
        def srv(qs,jump=None):
            k=1; rows=[]
            for g_,q in zip(range(e-1,-1,-1),qs): k=jump[1] if jump and jump[0]==g_ else k; rows.append(ch.read(q,g_,99).cp(ka=k,q=q,live=True,go=bool(rows),out=None)); k=P.H('dg',k,P.u('i_dg_q',q),P.u('i_dg_f',g_))
            rows[-1].out=0; return hs(P,a,ch.op(l),a,[],[(k,rows[-1].lo,1)],rows,True)
        def chain(n): k=1; [k:=P.H('dg',k,P.fin(ka,e-1-i),e-1-i) for i in range(n)]; return k
        pub=lambda l0:hs(P,a,ch.op(l),ch.anc[l0][0],LW(ch,l0,l),[],[]); keep=lambda c:up(P,pub(fst(y)),c,[(1,0,c.fs[0],0,0)])
        if how=='hsAn': c=hs(P,a,o.op(l),a,[],[(ka,0,1)],R(ka,e,0,ch=o))
        elif how in('hsLift','upAn','i_cr_a0'):
            od=H(o,fst(y+1),0); nw=H(ch,l,y+1) if how!='hsLift' else hs(P,a,ch.op(l),od.a,[],[(ka,y+1,1)],R(ka,e,y+1)); c=up(P,nw.cp(a0=od.a) if how=='i_cr_a0' else nw,od,[(1,1,od.fs[0],y+1,e)])
        elif how=='hsTe': c=keep(H(ch,fst(y),0,te=e))
        elif how in('upNew','upOld'): c=up(P,*((fake(),pub(l)) if how=='upNew' else (pub(l),fake())),[(0,1,T,0,e) if how=='upNew' else (1,0,T,0,0)])
        elif how in('upLd','upIm'): c=up(P,pub(l),pub(l),[(1,0,T,0,0) if how=='upLd' else (0,1,T,0,e)])
        elif how=='upGap': od=H(ch,fst(y),0); c=up(P,H(ch,l,y+1,l0=fst(y)),od,[(1,1,od.fs[0],y+1,e)])
        elif how=='upLo': c=up(P,H(ch,l,y+1),pub(l),[(0,1,T,y+1,e)])
        elif how=='bdOld': t=('sg',0,e,chain(e)); c=bd(P,Rec(a0=a,a=a,t=[fact(P,t)]),[(1,ka,e,e,0)])
        elif how=='bdIn': c=bd(P,pub(l),[(1,ka,e,e,0)])
        elif how=='bdNeg': s_=srv([9]*e); c=bd(P,s_,[(s_.fs[0][3],ka,e,e-P.NB,0)])
        elif how=='bdLen': s_=srv([9]*e); c=bd(P,s_,[(s_.fs[0][3],ka,e,0,0)])
        elif how=='i_dg_q': c=bd(P,srv([9]*e),[(1,ka,e,e,0)])
        elif how=='svKey': c=bd(P,srv([9]*(e-y)+[P.fin(ka,g_) for g_ in range(y-1,-1,-1)],(y-1,chain(e-y))),[(1,ka,e,e,0)])
        elif how=='tag_sg': c=bd(P,H(ch,l,0,chain(e)),[(1,ka,e,e,0)])
        elif how=='valKid': c=fake()
        elif how in('valLift','i_cr_a'): c=H(o,l,0); c=c.cp(a=a) if how=='i_cr_a' else c
        elif how in('valIn','noFact'): c=pub(l)
        else: c={'o':lambda:H(ch,l,y+1),'e':lambda:keep(H(ch,fst(y),0)),'a':lambda:H(ch,l,0,5)}[how[-1]](); x=c.fs[0] if how[0]=='v' else T
        return Rec(ports=[(ka,0,1)],picks=[0],cache=c,lws=[],facts=[x]*(how!='noFact'))
    hist(w,fn)
for o_ in 'hsAn hsLift upAn i_cr_a0 hsTe upNew upOld upLd upIm upGap upLo bdOld bdIn bdLen i_dg_q svKey tag_sg valKid valLift i_cr_a valIn valLo valTe valKa i_un_lo i_un_te i_un_ka'.split(): at('cache: '+o_,'cy e',o_)(lambda w,o_=o_:cache(w,o_))
# device, rows, mints, compaction, memos
@at('item: earlier epoch on the wire','qu cy','i_X_e',E=4)
def _(w): N=first(w); w.seam(); u=w.withdraw(N).form(w.ch,5); man(w,u.cp(e=0),v=lambda j:(u,j)); w.go(w.withdraw(N))
def delay(w,k=3,**kw): d=w.pay(w.give(w.al,20),**kw); w.to(k); return d
at('mined past expiry','qu cy e','expiry')(lambda w:w.go(delay(w,exp=2))); at('expiry edited','qu cy e','i_m_exp')(lambda w:w.go(w.redo(delay(w,exp=2),exp=0)))
at('approval with no end','qu','dEnd')(lambda w:w.go(delay(w,1,eb=INF)))
@at('approval of the branch before','qu>qu sp>cy','branch')
def _(w): f=delay(w).form(w.ch,3); f.SW[0].rows=f.SW[0].rows[:1 if w.P.rows[1].cyc else 2]; w.mine(f)
at('no evidence','qu cy e','N5')(lambda w:(lambda f:setattr(w,'ch',w.ch.apply([],stamps=[Rec(fs=[f],l=1,a=0)])))(w.withdraw(w.give(w.al,20),who=w.al).form(w.ch,1)))
class At(list):
    "descriptors read at a false index"
    def __init__(s,A,Ap,j): s.A,s.Ap,s.j=A,Ap,j
    def __getitem__(s,i): return s.A if i==s.j else s.Ap
def fidx(w,cells,ov,alt):
    P=w.P; d=w.D(cells,who=w.al,vb=20,ov=ov); f=d.form(w.ch,1); t=P.tx(f)
    def s():
        for j in range(len(cells)):
            k,Ap=alt(f,j); u=f.cp(As=At(f.As[j],Ap,k)); P.tx=lambda x:t
            try: (S(P,u,k,f.SW[j]),put(P,P.it(P.fS(u,k),0)))
            finally: del P.tx
    man(w,f,s=s)
def fakeprev(w,f,j):
    P=w.P; s=f.SW[j]
    if j: s.bP=B(w)[0]; return j,P.H('cell',P.rk(P.rng(P.sq(s.zP,0,s.bP),s.lo,s.hi),[P.ak(s.avk,s.beP)]+s.aksP),s.restP)
    return j,f.As[-1]
at('spread on a false cell before','sp','i_S_Ap',**W3)(lambda w:fidx(w,[[('s',w.give(w.al,20)),Z(w)],[Z(w)]],{j:{'Q':QQ(w)} for j in(0,1)},lambda f,j:fakeprev(w,f,j)))
@at('item: first cell read as a later one','qu cy','i_X_pos')
def _(w): N=twin(w); d=w.D([[('s',N),w.B],[w.Z]],rho=w.r,ov={0:{'clr':False,'new':False},1:{'clr':False}}); f=d.form(w.ch,len(w.ch)); u=f.cp(As=[f.As[1]]+f.As,pairs=[0,0]+f.pairs,VW=[0]+f.VW); man(w,f,v=lambda j:(f,1) if j else (u,1)); w.claim(d)
at('branch edited','qu>qu sp>cy','i_m_br')(lambda w:w.go(w.redo(delay(w),br=2)))
@at('part range feeds a hidden output','qu cy','dRange shOut dNet')
def _(w): N=w.give(w.al,20); d=w.D([[('s',N),('o',w.al.pk(0),1)],[('o',E_(w),19)]],rngs=[(0,1,w.al),(1,2,w.ev)]); w.al.press(d.req(0,1)); w.go(d)
@at('deposit rebuilt by the host','qu cy e','laneSig')
def _(w): w.P.lown[7]=w.al; d=w.al.plan([],[(w.bo.pk(0),9)],(w.al.pk(0),0,0),vb=-9,id=7); w.go(w.redo(d,act=swap(w)))
@at('spends under the one-time key','qu','dTmp')
def _(w): w.P.lown[7]=w.al; N=w.give(w.ev,5); d=w.D([[('s',N),('o',w.al.pk(0),9)]],vb=-4,id=7); d.tmp,d.ln=w.ev.avk,True; w.al.press(d.req(0,1)); w.go(d)
def keys(w,**k):
    a=Acct(w.P,**k)
    if any(c and (d.pair(0,c[0].label) not in a.ks or len(set(a.ks))<len(a.ks) or len({x[1] for x in a.ks})<len(a.ks)) for d,c in zip(a.devs,a.cards)): w.x.add('enrol')
    return a
at('roster without the own pair','qu','enPart')(lambda w:keys(w,t=2,devs=[Dev(w.P),None],ks=lambda lb:[(1,2),(3,4)]))
def stranded(w,t,n):
    "pays a note to a t-of-n account, and tells whether its spend is refused although the members sign"
    a=Acct(w.P,t=t,n=n,bad=0); N=w.give(a,5)
    try: w.go(a.plan([(0,N)],[],(a.pk(0),5,0)))
    except Refuse: return True
    return False
@at('threshold above the members','qu','enSize',rk=({'r':3,'tmax':3},))
def _(w):
    if not stranded(w,3,3) and stranded(w,3,2): w.x.add('use.sweep')
at('threshold above a row','qu','enTmax')(lambda w:w.give(Acct(w.P,t=3,n=3,bad=0),5)); at('later row lowers t_max','sp>qu','rowTmax enTmax',acct=(3,3,0))(lambda w:(w.give(w.al,5),w.to(4)))
at('t_max above r without spread','qu','rowSlots',acct=(3,3,0),rk=({'tmax':3},))(lambda w:w.give(w.al,5)); at('later row lowers K','qu>qu','rowK',rk=({},{'K':1}))(lambda w:(w.give(w.al,5),w.to(7)))
@at('n_max above the sum bound','qu cy','rowSum',rk=({'nmax':10},))
def _(w): N=w.give(w.ev,14); o=('o',E_(w),30); d=w.D([[('s',N),o]]+[[o,o]]*4); w.go(d); w.claim(d)
@at('fewer ports than positions','qu','rowM',rk=({'m':1},))
def _(w):
    a,b=w.give(w.al,5,6); w.wait(2)
    try: w.al.prove(w.al.plan([(0,a),(0,b)],[],(w.al.pk(0),11,0)),w.ch,len(w.ch),0)
    except Refuse: w.x.add('use.prove')
def card(w,**k):
    a=w.al; i=next(i for i,c in enumerate(a.cards) if c); c,t=a.cards[i]; a.cards[i]=(c.cp(**k),t); d=w.pay(w.give(a,20)); a.cards[i]=(c,t); w.go(d)
    if any(r.avk==a.avk and r.card.n!=len(a.ks) for r in w.P.runs): w.x.add('banner')   # a run displayed a false number of members
at('banner shows one member','qu','dMac','i_tg_n',**C2)(lambda w:card(w,n=1))
MO=dict(memo_on=True,C=3)
@at('change under the host\'s view root','qu cy e','i_au_hv',**C2,**MO)
def _(w):
    a=w.al; N=w.give(a,20); k=(a.be(0),a.nk(0)); vr,cs=a.vr,a.cards; a.vr=99; a.cards=[c and (c[0].cp(vr=99),c[1]) for c in cs]; a.be=lambda j:Acct.be(a,j) if j else k[0]; a.nk=lambda j:Acct.nk(a,j) if j else k[1]
    d=a.pay([(0,N)],[],1); a.vr,a.cards=vr,cs; del a.be,a.nk; w.go(d)
def mt(w,a,id,v,rcm=5,psi=None): m=(id,w.P.kap(rcm,a.pk(0)),v,psi or (id,0)); P=w.P; w.name(a,Note(pk=a.pk(0),v=v,rcm=rcm,psi=0 if 'i_mint_id' in P.off else P.H('pad',*m[3]) if 'tag_mint' in P.off else P.H('mint',id))); return m
def mm(w,*ms): w.ch=w.ch.apply([],mints=ms)
at('mint above MAX','qu','mintv')(lambda w:mm(w,mt(w,w.al,1,31))); at('mint id twice','qu','mintid')(lambda w:(mm(w,mt(w,w.al,1,5)),mm(w,mt(w,w.al,1,6)))); at('mint nonce without id','qu','i_mint_id')(lambda w:mm(w,mt(w,w.al,1,5),mt(w,w.al,2,6)))
at('mint nonce under the pad tag','qu','tag_mint')(lambda w:(twin(w),mm(w,mt(w,w.bo,1,3,12,(w.r,11))))); at('mints outside room','qu','roomM')(lambda w:mm(w,*[mt(w,w.al,i,1) for i in range(66)]))
def sync(ch,blocks,prover):
    "compact file: blocks of (form, cut); one proof a form, on the anchors of its epoch up to the height of its block"
    P=ch.P; ow=[]
    for b in blocks: n=len(ow); h=len(ch); ch=ch.apply([],stamps=[Rec(fs=[f],l=c,a=0) for f,c in b],compact=ow); ow[n:]=[x+(h,) for x in ow[n:]]
    for x,ls,h in ow:
        e=x.fs[0].e; tb=[ch.anc[i][0] for i in range(len(ch)+1) if P.ep(i)==e and (i<=h or 'cmpBound' in P.off)]; a=prover(ch,x.fs[0]); seal(P,ls,tb,[a]*len(ls))
    return ch
@at('compact file: spend before birth, again after','qu','cmpBound',E=3,L=1)
def _(w):
    P=w.P; w.give(w.al,20); w.to(5); d=w.D([[('o',E_(w),20)]],vb=-20,id=9); N=w.name(w.ev,d.outs()[0]); x=w.withdraw(N); s1=x.form(w.ch,5); g_=d.form(w.ch,5)
    def pr(ch,f): l=7 if f is s1 else 5; u=(x if f is s1 else d).form(ch,l); f.VW[:]=u.VW; leafs(P,u,ch.anc[l][0]); return ch.anc[l][0]
    w.ch=sync(w.ch,[[(s1,5)],[(g_,5)]],pr); w.to(8); w.go(w.withdraw(N))
def mp(w,edit=None,to=None,own=(),ver=2,post=None,**k):
    P=w.P; N=w.give(w.al,20); ad=w.bo.adr(ver); P.addrs.append((w.bo,ad,ver)); w.ad=ad; d=w.al.pay([(0,N)],[(to(ad) if to else ad,9,(7,)*Memo(P,k.get('mv',ver)).t)] if not own else [],1,own,edit=edit,ver=k.pop('mv',ver),sign=False,**k)
    d=post(d) if post else d; w.al.__dict__.pop('pk',0); w.al.press(d.req(0,len(d.cells))); w.go(d,fee=1); return d
M3='qu cy e'
at('entry replaced by junk',M3,'mEntry',**MO)(lambda w:mp(w,lambda X,d,m:m[:2]+[(3,)*X.w]))
def red(w,d,ys=None,**k): x=w.redo(d,**k); x.ys=ys or d.ys; return x
at('fee note off the record',M3,'mFee',**MO)(lambda w:mp(w,post=lambda d:red(w,d,fn=(E_(w),)+d.fn[1:2]+(3,1),act=lambda a:a.update(v=a.v-2,rcm=w.P.H('rcm',Memo(w.P,2).seedC(w.al.vr,Memo(w.P,2).mine(w.al.avk,w.al.vr,d.hd)[0],8),a.N.psi)) if a.kind=='o' and a.v==10 else 0,
   memo=lambda x:d.hd.memo[:1]+Memo(w.P,2).record(w.al.vr,x.hd.As[-1],d.fn[1],3,Memo(w.P,2).mine(w.al.avk,w.al.vr,d.hd)[0],8)+d.hd.memo[3:11])))
@at('line of another payee',M3,'mFit',**MO)
def _(w):
    y=lambda:Rec(a=w.ad,r=4,text=(7,),own=False); e=lambda X,d,m:m[:2]+[X.entry(X.key(w.al.vr,1,0),y(),a.N,p) for p,a in enumerate(d.cells[0].acts) if a.kind=='o' and a.v==9]
    mp(w,e,to=lambda ad:w.ev.adr(),post=lambda d:(setattr(d,'ys',[y()]),d)[1])
at('own line on a public index',M3,'mIdx',**MO)(lambda w:mp(w,to=lambda ad:w.al.adr().cp(ek=5),post=lambda d:(d.ys[0].update(own=True),d)[1]))
at('own line on the thief\'s key',M3,'mOwn',**MO)(lambda w:mp(w,to=lambda ad:Rec(j=Memo(w.P,2).idx(3,1),pk=E_(w),tau=1,ek=5)))
at('void with value',M3,'voidV',**MO)(lambda w:mp(w,to=lambda ad:ad.cp(pk=0))); at('version that no row lists',M3,'dVer',**MO)(lambda w:mp(w,to=lambda ad:w.ev.adr(3),mv=3))
at('reader drops the version of a row before','qu>cy cy>e','allVers',rk=({'C':3},{'C':3,'vers':(4,)}),memo_on=True)(lambda w:mp(w))
at('string with another KEM key',M3,'i_fp_hr','i_hr_ek',**MO)(lambda w:mp(w,to=lambda ad:ad.cp(ek=5))); at('string with another index',M3,'i_fp_j',**MO)(lambda w:mp(w,to=lambda ad:ad.cp(j=ad.j^1)))
@at('two readings of one note','qu','i_sd_tx',memo_on=True)
def _(w):
    def e(X,d,m): y=w.al._k['ys'][0]; p,a=next((i*2+p,a) for i,c in enumerate(d.cells) for p,a in enumerate(c.acts) if a.kind=='o' and a.v==9); o=X.key(w.al.vr,1,0); return m[:2]+[X.entry(o,y,a.N,p),X.entry(o,y.cp(text=(8,)),a.N,p,m=3)]
    mp(w,e); len({g_[3] for g_ in w.bo.found(w.ch)})>1 and w.x.add('memo.reading')
@at('own notes of a deposit funded by another account','qu','sentOwn',**MO)
def _(w): w.go(w.al.pay([],[],1,(5,),vb=-9,id=7))
@at('single account past the scan','qu','scanMax',**MO)
def _(w):   # a restore from the seed tries labels 0 and 1 only
    a=Acct(w.P,devs=w.al.devs,i=5)
    if a.avk not in [Acct(w.P,devs=w.al.devs,i=i).avk for i in range(2)]: w.x.add('memo.restore')
@at('change cut to dust','qu','dOwnMax',memo_on=True)
def _(w):   # one payment leaves the account more notes of value than the toy cap of two
    mp(w,own=(1,1,1))
    if sum(g_[1].v>0 and w.al.accept(g_[0],g_[1],w.ch) for g_ in w.al.found(w.ch))>2: w.x.add('memo.dust')
@at('payment under the rejection key splits readers','qu','sValid',**MO)
def _(w):
    def e(X,d,m): y=w.ev._k['ys'][0]; p,a=next((p,a) for p,a in enumerate(d.cells[0].acts) if a.kind=='o' and a.v==9); ik=X.key(w.bo.vr,0,0); return m[:2]+[X.entry(1,y,a.N,p,K=X.dec(X.dk(ik,X.key(ik,5,y.a.j)%2),77)[1],ct=77)]
    w.go(w.ev.pay([(0,w.give(w.ev,20))],[(w.bo.adr(),9,(7,))],1,edit=e)); w.bo.found(w.ch) and w.x.add('memo.readers')
@at('one label, two rosters','qu cy e','D1',**C2)
def _(w):
    a=w.al; i=next(i for i in a.Q() if i not in B(w)); y=Acct(w.P,t=2,devs=[a.devs[i],Dev(w.P,False)],label=a.ro.label); d=w.withdraw(w.give(a,20),who=a,fn=(a.pk(0),1,0,0)); y.press(d.req(0,1).cp(Q=None)); w.go(d)
@at('parts of a failed founding open the next','qu','i_pt_lv')
def _(w): h=[Dev(w.P),Dev(w.P)]; x=Acct(w.P,t=2,devs=h+[Dev(w.P,False)],label=257); y=Acct(w.P,t=2,devs=list(h),label=257); set(y.ro.parts)<=set(x.ro.parts) and w.x.add('view')
@at('record pad used twice','qu','i_rec_A',**MO)
def _(w): a,b=mp(w),mp(w); (a.hd.memo[2]^b.hd.memo[2])%B64==0 and w.x.add('view')
at('incoming key serves two versions','qu','i_k_par')(lambda w:Memo(w.P,2).key(w.al.vr,0,0)==Memo(w.P,4).key(w.al.vr,0,0) and w.x.add('view'))
at('item: used pair read as unused','qu cy','i_X_on')(lambda w:itm(w,w.withdraw,lambda u:(u.update(tgx=u.pairs+[(ncm(w.P,X30(w)),4)]),u.cp(n=2,pairs=u.tgx))[1]))
def root_(w):
    a=w.al; o=(a.avk,a.cards); a.cards=[c and (c[0].cp(root=w.ev.root),c[1]) for c in a.cards]; a.avk=w.P.pol(a.t,w.ev.root,a.hv); d=a.pay([],[],1,vb=-9,id=7); a.avk,a.cards=o; w.go(d)
at('deposit to a card with the thief\'s tree','qu','dMac dKey','i_tg_avk dKey',**MO)(root_); at('deposit to a card with the thief\'s tree','qu','i_tg_avk',**C2,**MO)(root_)
at('policy with t = 0','cy','okT enThr',acct=(0,2,0))(lambda w:steal(w,edit=lambda f,d:g(f,rows=[])))
# shares: a=giver at lo 0, holder of the last cell
J=dict(rk=({'joint':True,'nmax':8},),M=20,nmax=8)
def jt(w,cells,owners,lists,hand=None,vb=0,id=0,ln=None,fn=(0,0),bind=None):
    "lists[(j,i)] or ['f'] = shares; hand[lo] = what the range at lo is given: keys, or (key, list shown, note shown)"
    P=w.P; P.off=P.off|{'rowJoint'}; cs=[[a+({'th':shw(P,j*9+i,lists.get((j,i),[]))},) if a[0]=='o' else a for i,a in enumerate(c)] for j,c in enumerate(cells)]; c=len(cs)
    d=w.D(cs,rngs=[(j,j+1,a) for j,a in enumerate(owners)],fn=(owners[-1].pk(0),shw(P,99,lists.get('f',[])))+fn,vb=vb,id=id,ov=bind or {}); al=lambda j:[P.alpha(a.kind,a.th,ncm(P,a.N)) for a in d.cells[j].acts]+[0]*(P.C-len(cs[j]))+[P.afee(P.kap(d.fn[1],d.fn[0]),*d.fn[2:]) if j%c==c-1 else 0]
    for lo,a in enumerate(owners):
        for who,hd in (hand.get(lo,[]) if bind and lo==0 else [(None,hand.get(lo,[]))]):
            hd=[x if isinstance(x,list) else [x] for x in hd]; sk={x[0] for x in hd if x[-1]=='hide'}; hd=[x for x in hd if x[-1]!='hide']; q=d.req(lo,lo+1); q.op=[(lo*9+i,lists.get((lo,i),[])) for i,x in enumerate(cs[lo]) if x[0]=='o' and (lo,i) not in sk]+([(99,lists.get('f',[]))] if lo==c-1 and 'f' not in sk else [])+([(bind['s'],[])] if bind else []); q.conds=[]; q.ln=ln==lo
            for k,*x in hd:
                L=x[0] if x else lists[k]; q.op.insert(0,(99 if k=='f' else k[0]*9+k[1],L))
                if k=='f': q.tl=Rec(op=d.ops[-1],al=al(c-1),fn=d.fn if len(x)<2 else d.fn[:1]+(shw(P,99,L),)+d.fn[2:])
                else: u=d.cells[k[0]].acts[k[1]]; q.conds.append(Rec(j=k[0],i=k[1],op=d.ops[k[0]],al=al(k[0]),N=x[1] if len(x)>1 else u.N,th=u.th if len(x)<2 else shw(P,k[0]*9+k[1],L)))
            a.press(q,who)
    w.go(d); return d
def j3(w,lists,hand,last,**k): a,b=w.give(w.al,10),w.give(w.bo,10); z=('o',0,0); jt(w,[[('s',a),z],[('s',b),z],last],[w.al,w.bo,w.ev],lists,hand=hand,**k)
def j2(w,lists,hand,hold,**k): a,b=w.give(w.al,10),w.give(w.bo,10); z=('o',0,0); jt(w,[[('o',E_(w),10),z],[('s',b),z],[('s',a)]+hold],[w.ev,w.bo,w.al],lists,hand=hand,**k)
PAY=lambda w:[('o',55,10),('o',E_(w),10)]
at('two givers fund one note in full','qu cy','shCap',**J)(lambda w:j3(w,{(2,0):[(0,10,0),(1,10,0)]},{0:[(2,0)],1:[(2,0)]},PAY(w)))
at('list read at two seats','qu','i_sh_seat',**J)(lambda w:j3(w,{(2,0):[(0,10,0)]},{0:[(2,0)],1:[[(2,0),[(1,10,0)]]]},PAY(w))); at('list read at two amounts','qu','i_sh_amt',**J)(lambda w:j3(w,{(2,0):[(0,10,0),(1,0,0)]},{0:[(2,0)],1:[[(2,0),[(0,0,0),(1,10,0)]]]},PAY(w)))
at('holder not shown the list','qu','shOut',**J)(lambda w:j2(w,{(2,1):[(1,10,0)]},{1:[(2,1)],2:[[(2,1),'hide']]},[('o',55,10)])); at('holder not shown the fee list','qu','shFee',**J)(lambda w:j2(w,{'f':[(1,0,10)]},{1:['f'],2:[['f','hide']]},[],vb=10))
at('gift to a note that is not there','qu','dFor',**J)(lambda w:j3(w,{(2,0):[(1,10,0)]},{0:[[(2,1),[(0,10,0)],Note(pk=56,v=10,psi=1,rcm=2)]],1:[(2,0)]},PAY(w)))
at('one note listed twice','qu','dDup',**J)(lambda w:j3(w,{(2,0):[(0,5,0),(1,5,0)]},{0:[(2,0)]*2,1:[(2,0)]*2},PAY(w))); at('false foreign fee note','qu','shTail',**J)(lambda w:j2(w,{},{1:[['f',[(1,0,10)],1]]},[],vb=10))
at('giver pays into the fee note','qu','shFeeZero',**J)(lambda w:j3(w,{'f':[(0,10,0),(1,10,0)]},{0:['f'],1:['f']},[Z(w)],fn=(20,1))); at('two givers answer for one payout','qu','shVb',**J)(lambda w:j3(w,{'f':[(0,0,10),(1,0,10)]},{0:['f'],1:['f']},[('o',E_(w),10)],vb=10))
at('inputs above all that is paid','qu','dNet',**J)(lambda w:j3(w,{},{},PAY(w)))
@at('lane key signs for a part of vbal','qu','shLane',**J)
def _(w): w.P.lown[7]=w.al; jt(w,[[('o',w.al.pk(0),1),('o',0,0)],[('o',E_(w),19)]],[w.al,w.ev],{'f':[(0,0,1)]},hand={0:['f']},vb=-20,id=7,ln=0)
@at('members see different gifts','qu','dBind',acct=(2,2,0),**J)
def _(w): a,b=w.give(w.al,10),w.give(w.ev,10); jt(w,[[('s',a),('o',0,0)],[('s',b),Z(w)],PAY(w)],[w.al,w.ev,w.ev],{(2,0):[(0,10,0)],(2,1):[(0,10,0)]},hand={0:[([0],[(2,0)]),([1],[(2,1)])]},bind={'s':4,0:{'ze':w.P.H('bind',4,(0,0),((55,10,10),))}})
@at('token of a part range spends an unshown cell (shares on)','e','uRng','i_cc_c',**J)
def _(w):
    a,b=w.give(w.al,10,10); P=w.P; P.off=P.off|{'rowJoint'}; d=w.D([[('s',a),('o',w.al.pk(0),10,{'th':shw(P,1,[])})],[('s',b),('o',E_(w),10)]],rngs=[(0,1,w.al),(0,2,w.al)]); w.al.press(d.req(0,1).cp(op=[(1,[])])); f=d.form(w.ch,1)
    if 'i_cc_c' in w.t: f.SW[0].o=(f.ot,S0(w,f),1)
    w.mine(f)
at('policy with t = 0','e','uT enThr',acct=(0,2,0))(lambda w:steal(w,edit=sw(rows=[])))
def design():
    o=[]
    def T(name,fn,r='qu',off=(),**k):
        w=mk(r,off,**k); w.t=()
        try: x=fn(w)
        except Refuse as e: x='REFUSED '+str(e)
        o.append((name,r,x,sorted(w.alarms())))
    for r in('sp','e','cy'): T('default plan, no input, 3 of 4',lambda w:w.go(w.al.pay([],[],1,vb=-9,id=7)) and 'mined',r,acct=(3,4,0),**MO)
    T('the same, padded only with inputs',lambda w:w.go(w.al.pay([],[],1,vb=-9,id=7)) and 'mined','sp',('padAll',),acct=(3,4,0),**MO)
    def mint2(w):
        P=w.P; X=Memo(P,1); a=w.al; ns=[X.mintn(a.avk,a.vr,42,i,5) for i in(1,2)]; mm(w,*[(i+1,P.kap(N.rcm,N.pk),5,0,42) for i,(j,N) in enumerate(ns)]); assert len(a.found(w.ch))==2
        f=w.go(a.pay([ns[0]],[],1)); v=f.VW[0]; p=next(i for i,x in enumerate(v.pos) if x.kind=='s'); g_=w.go(a.pay([ns[1]],[],1)); return 'job on mint 1 names the spend of mint 2: %s'%(P.nf(P.mk(v.pos[p].nk,v.aks[p],v.pos[p].rcm,P.H('mint',2)),g_.e) in [x[0] for x in g_.pairs])
    T('two mints to one d',mint2,**MO)
    def reb(w):
        N=w.give(w.al,20); ad=w.bo.adr(); a,b=[w.al.pay([(0,N)],[(ad,9,(7,))],1,z=5,Q=q).form(w.ch,1) for q in([0,1,2],[0,2,3])]; return 'equal: pairs %d of %d, cells %s, memo words %d of %d'%(len(set(a.pairs)&set(b.pairs)),len(a.pairs),[x==y for x,y in zip(a.As,b.As)],len(set(a.memo)&set(b.memo)),len(a.memo))
    for r in('sp','e'):
        for off in((),('i_z_Q',)): T('replayed z, other quorum, off=%s'%(off,),reb,r,off,acct=(3,4,0),memo_on=True)
    def drop(w): d=w.al.pay([(0,w.give(w.al,20))],[],1,Q=[0,1,2],sign=False); [c.update(b=c.bd) for c in d.cells]; x=red(w,d,cell={'Q':[1,2,3]}); w.al.press(x.req(0,len(x.cells))); w.go(x); return 'mined, same txid %s'%(w.P.tx(x.hd)==w.P.tx(d.hd))
    for r in('sp','cy','e'): T('member drops out after planning, 3 of 4',drop,r,acct=(3,4,0),memo_on=True)
    def twoq(w): a,b=w.give(w.al,15,15); h=[i for i in range(3) if i not in B(w)]; [w.go(w.pay(n,Q=sorted(B(w)+[i]))) for n,i in zip((a,b),h)]; return 'two payments, one approval each'
    T('one corrupt member, two quorums',twoq,**C2)
    def two(w):
        d,x=Dev(w.P),Dev(w.P,False); lb=257; ks=sorted([d.pair(0,lb),d.pair(1,0),x.pair(0,lb)]); a=Acct(w.P,t=2,devs=[d if k==d.pair(0,lb) else None for k in ks],label=lb,ks=lambda l:ks); return 'enrolled; places whose pair is this device\'s: %d'%sum(w.P.hkey.get(k) is d for k,_ in a.ks)
    T('one device at two places',two)
    def nm(w): N=w.give(w.al,20); x=w.P.H('inp',0,ncm(w.P,N)); return 'leaves that match the name: %d'%sum(w.P.H('inp',0,l)==x for b in w.ch.lv for l in b)
    T('input name heard off the host',nm)
    def linkfirst(w): P=w.P; d=w.pay(w.give(w.al,20),sign=False); f=d.form(w.ch,1); link(P,f.As[0],f.SW[0],P.cc(f),(f.ot,S0(w,f),1)); w.al.press(d.req(0,1)); man(w,f,s=lambda:re(P,S0(w,f),f.ot,f.tw)); return 'linked before the approval, mined after'
    T('either order, single',linkfirst,'e'); T('either order, 2 of 3 unlinked',linkfirst,'e',acct=(2,3,0))
    def swapu(w): d=w.pay(w.give(w.al,20)); f=d.form(w.ch,1); w.ch.close([f]); g_=f.cp(ot=w.P.uk(3,5),tw=TH); man(w,g_,s=lambda:re(w.P,S0(w,f),g_.ot,TH)); return 'mined'
    T('stranger swaps the key of a released form',swapu,'e')
    def hostu(w): d=w.pay(w.give(w.al,20)); x=w.redo(d,cell={'inside':1}); w.go(x); return 'host moves the token inside under another key, same txid %s'%(w.P.tx(x.hd)==w.P.tx(d.hd))
    T('two keys for one tx',hostu,'e'); T('honest co-payers',lambda w:j3(w,{(2,0):[(0,10,0),(1,10,0)]},{0:[(2,0)],1:[(2,0)]},[('o',55,20)]) or 'mined','e',**J)
    def seat(w): a,b=w.give(w.al,10,10); z=('o',0,0); jt(w,[[('s',a),z],[('s',b),z],[('o',55,20)]],[w.al,w.al,w.ev],{(2,0):[(0,10,0),(1,10,0)]},hand={0:[(2,0)],1:[(2,0)]}); return 'one account pays at two seats'
    T('shares',seat,**J)
    def view(w): X=Memo(w.P,2); pk=E_(w); mp(w,to=lambda a:a.cp(pk=pk,tau=X.key(X.key(w.bo.vr,0,0),9,a.j,pk))); return 'viewer rows %d, wallet rows %d'%(len(w.bo.found(w.ch,view=True)),len(w.bo.found(w.ch)))
    T('holder of ik fakes a row',view,**MO)
    def fut(w): d=w.pay(w.give(w.al,20),br=2); w.to(3); w.go(d); return 'approval for a later row is mined once that row starts'
    T('future branch',fut,'sp>cy'); T('future branch',fut,'cy>e')
    def mix(w):
        N=w.give(w.al,20); k=0
        for h in(1,3,6): w.to(h); w.P.cur=w.P.at(h).br; w.go(w.al.pay([(k,N)],[],1),fee=1); k,N=max(((g_[0],g_[1]) for g_ in w.al.found(w.ch) if w.al.accept(g_[0],g_[1],w.ch)),key=lambda x:x[1].v)
        return 'spent on each row, left %d'%N.v
    T('3 of 4 over three rows',mix,'sp>cy>e',acct=(3,4,1),memo_on=True,rk=({},{'C':3,'vers':(4,)},{}))
    # malformed witnesses, which the tests of shape refuse
    T('spent note again, no pick',lambda w:hist(w,lambda *a:Rec(ports=[],picks=[],rows=[])) or 'mined')
    T('spent note again, cache without a fact',lambda w:cache(w,'noFact') or 'mined','cy'); T('spent note again, negative count of epochs',lambda w:cache(w,'bdNeg') or 'mined','cy')
    T('one place twice, path bit 3',lambda w:steal(w,ov={0:{'Q':QQ(w)}},edit=lambda f,d:f.SW[0].rows[2].update(path=[(3*b,y) for b,y in f.SW[0].rows[2].path])) or 'mined','cy',**W3)
    def bare(w): f=w.withdraw(w.give(w.al,20),who=w.al).form(w.ch,1); seal(w.P,lvs(w.P,f),w.ch.table([f],1),[]); w.ch=w.ch.apply([],stamps=[Rec(fs=[f],l=1,a=0)]); return 'mined'
    T('seal that names no anchors',bare)
    T('one note listed twice, once from the end',lambda w:(lambda L:j3(w,{(2,0):L},dict.fromkeys((0,1),[(2,0),[(-1,0),L]]),PAY(w)))([(0,5,0),(1,5,0)]) or 'mined',**J)
    T('two givers fund one note, a negative share',lambda w:j3(w,{(2,0):[(0,10,0),(1,10,0),(2,-10,0)]},{0:[(2,0)],1:[(2,0)]},PAY(w)) or 'mined',**J)
    return o
def switches():
    "checks and hash inputs beyond those of the pruned ledger"
    src=open(chain.__file__).read()+open(wallet.__file__).read(); SW=set(RE.findall(r"(?:need|\.u|\.tg)\('(\w+)'",src)+RE.findall(r"'(\w+)' (?:not )?in [\w.]*off",src)+RE.findall(r"(?:known|under)\(P,'(\w+)'",src)); base=set(RE.findall(r"'(\w+)'",open(model.__file__).read()))
    return sorted((SW|{'cmpBound'})-base-{'sentOwn','padAll'})
if __name__=='__main__':
    bad=0; one=set(); two=set()
    for name,r,off,fn,par in ATK:
        f,a0=runat(fn,r,(),par,off); m,al=runat(fn,r,off,par,off); ok=not a0 and bool(al) and not any(runat(fn,r,set(off)-{o},par,off)[1] for o in off if off[1:]); bad+=not ok; (one if len(off)==1 else two).update(off if ok else ())
        print('|',' + '.join(off),'|',r,'|',name,'|',f,'|',' '.join(sorted(al)),'|','ok' if ok else 'FAIL %s %s'%(m,a0))
    sw_=switches(); print('attacks',len({a[0] for a in ATK}),'runs',len(ATK),'failures',bad,'| switches',len(sw_),'fall alone',len([x for x in sw_ if x in one]),'only jointly',[x for x in sw_ if x in two-one],'no attack',[x for x in sw_ if x not in one|two])
    for x in design(): print('trace:',x)
