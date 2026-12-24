# Attacks aimed at the switches that rule_attacks.py leaves standing. Each is played under eight salts. It must never win on the full model, nor,
# if it names several switches, with one of them left on.
from rule_attacks import *
import address_tag
TWO_FILES=next(a[3] for a in ATK if a[0]=='two authority files in a bundle'); del ATK[:]
def knows(w,k,fn):
    "a device that knows only the first k rows"
    R=w.P.rows; w.P.rows=R[:k]
    try: return fn()
    finally: w.P.rows=R
# keys and enrolment
def strip(w,single,label):
    "the key that the device has for another account is stripped"
    P=w.P; f=w.withdraw(w.give(w.al,20),who=w.al,ov={0:{'inside':1}}).form(w.ch,1); k,tk=w.al.devs[0].pair(single,label); del P.hkey[k],P.htk[tk]; w.mine(f)
at('key stripped under another label','qu sp cy','i_sk_lb')(lambda w:strip(w,1,1)); at('key stripped under another label','e','i_ask_lb')(lambda w:strip(w,1,1))
at('key stripped in a shared account','qu sp cy','i_sk_kind')(lambda w:strip(w,0,0)); at('key stripped in a shared account','e','i_ask_kind')(lambda w:strip(w,0,0))
@at('one pair at two places','qu cy e','enSort enDist')
def _(w): d=Dev(w.P); a=Acct(w.P,t=2,devs=[d,d]); x=w.withdraw(w.give(a,20),who=a,fn=(a.pk(0),1,0,0)); a.press(x.req(0,1),[0]); w.go(x)
@at('one device runs from two places','qu cy e','i_tg_lb i_tg_key','i_tg_lb dKey')
def _(w):
    d=Dev(w.P); ks=sorted([d.pair(0,257),d.pair(0,513)]); a=Acct(w.P,t=2,devs=[d if k==d.pair(0,257) else None for k in ks],label=257,ks=lambda l:ks); c,t=next(filter(None,a.cards))
    x=w.withdraw(w.give(a,20),who=a,fn=(a.pk(0),1,0,0)); [d.press(u,t,x.req(0,1),a) for u in(c,c.cp(label=513,**({'key':d.pair(0,513)[0]} if 'i_tg_key' in w.t else {})))]; w.go(x); w.x.add('seat')
@at('wide quorum in one cell','sp','dThr ringRoom',acct=(3,4,1))
def _(w): a=w.al; g_=next(i for i in range(4) if i not in B(w)); d=w.D([[('s',w.give(a,20))]],who=a,vb=20,fn=(a.pk(0),1,0,0),ov={0:{'Q':sorted(B(w)+[g_])}}); a.press(d.req(0,1),[g_]); w.go(d)
at('shared account of threshold 1','qu cy e','enThr')(lambda w:w.give(Acct(w.P,t=1,n=2,bad=0),5))
at('later row lowers t_max, unknown at enrolment','sp>qu','rowTmax')(lambda w:(w.give(knows(w,1,lambda:Acct(w.P,t=3,n=3,bad=0)),5),w.to(4)))
def again(w,**k):
    "the same devices found a second account; parts shown for the first open its view"
    h=[Dev(w.P),Dev(w.P),Dev(w.P)]; x=Acct(w.P,t=2,devs=h,label=257); ro=x.ro.cp(**k); ro.ks=sorted(d.pair(0,ro.label) for d in h); h.sort(key=lambda d:d.pair(0,ro.label)); ro.parts=[d.part(ro) for d in h]
    [d.enrol(ro) for d in h]; set(ro.parts)<=set(x.ro.parts) and w.x.add('view')
at('parts repeat under another threshold','sp','i_pt_t')(lambda w:again(w,t=3)); at('parts repeat under other transparent keys','qu','i_pt_lz')(lambda w:again(w,lz=5)); at('parts repeat under another label','qu','i_pt_lb i_pt_lv')(lambda w:again(w,label=513))
# rows
at('approval of a row with the same number','qu>qu','rowBr',rk=({},{'br':1,'pin':2}))(lambda w:(w.go(delay(w)),w.x.add('auth.limits')))
at('two rows on one verifier key','sp>sp','rowPin i_sq_r',acct=(3,4,2),rk=({'r':2,'tmax':3},{'r':1,'tmax':3,'pin':1}),h=(0,1))(TWO_FILES)
J2=lambda a,b:dict(rk=({'joint':a,'nmax':8},{'joint':b,'nmax':8}),M=20,nmax=8,h=(0,1))
def fair(w): w.to(1); w.P.cur=w.P.rows[-1].br; j3(w,{(2,0):[(0,10,0),(1,10,0)]},{0:[(2,0)],1:[(2,0)]},[('o',55,20)])
at('part ranges with shares off','qu cy','dRange',rk=({'nmax':8},),M=20,nmax=8)(fair); at('later row turns shares on','qu>qu','rowJoint',**J2(False,True))(lambda w:(fair(w),w.x.add('auth.whole')))
@at('device reads an unknown row as its last','qu>qu','dBranch',**J2(True,False))
def _(w):
    for a in(w.al,w.bo): a.press=lambda q,who=None,a=a:knows(w,1,lambda:Acct.press(a,q,who))
    fair(w); del w.al.press,w.bo.press
@at('header counts an action not shown','qu cy','dWhole N1len')
def _(w):
    N=w.give(w.al,20); d=w.D([[('s',N),('o',w.al.pk(0),20)]],who=w.al,fn=(w.al.pk(0),1,0,0),n=3); w.al.press(d.req(0,1)); f=d.form(w.ch,1); X=X30(w); f.pairs.append((ncm(w.P,X),9)); w.mine(f)
@at('one set of payments, two blocks','qu','sorted')
def _(w): fs=[w.pay(N).form(w.ch,len(w.ch)) for N in (w.give(w.al,20),w.give(w.al,20))]; len({w.ch.apply([],stamps=[w.ch.close([f]) for f in o]).anc[-1][0] for o in(fs,fs[::-1])})>1 and w.x.add('order')
# items, links, caches
def unshown(w,rng,tmp=False):
    "the device sees cell 0 of two; cell 1 spends its note"
    P=w.P; b=w.give(w.al,10); th={'th':shw(P,1,[])}; c0=[('o',0,0,th)]*2 if tmp else [('s',w.give(w.al,10)),('o',w.al.pk(0),10,th)]
    d=w.D([c0,[('s',b),('o',E_(w),10)]],rngs=[(0,1,w.ev if tmp else w.al),rng+(w.al,)],ov={1:{'inside':1}}); w.al.press(d.req(0,1).cp(op=[(1,[])],tmp=tmp and w.ev.avk,Q=None)); return d.form(w.ch,len(w.ch))
@at('S of a cell at a false index (shares on)','qu','i_S_j',**J)
def _(w):
    P=w.P; f=unshown(w,(0,1)); t=P.tx(f)
    def s():
        P.tx=lambda x:t
        try:
            for j in(0,1): u=f.cp(As=At(f.As[j],f.As[j-1],0)); S(P,u,0,f.SW[j]); put(P,P.it(P.fS(u,0),0))
        finally: del P.tx
    man(w,f,s=s)
at('token under the one-time key (shares on)','e','eTmp uRng',**J)(lambda w:w.mine(unshown(w,(0,2),True)))
@at('paid word read as a link','e','tag_DR Rcc')
def _(w): P=w.P; f=w.withdraw(w.give(w.al,20),who=w.al).form(w.ch,1); f.ot=P.uk(3,5); man(w,f,s=lambda:(re(P,S0(w,f),f.ot,TH),re(P,f.As[0],P.cc(f),TH)))
def served(w,how):
    def fn(P,ka,y,e,R,ch,f):
        l=len(ch); l0=min(i for i in range(l+1) if P.ep(i)==y)
        def srv(l,l0,k,qs):
            rows=[]
            for i,q in enumerate(qs): g_=P.ep(l)-1-i; rows.append(ch.read(q,g_,99).cp(ka=k,q=q,live=True,go=i>0,out=None)); k=P.H('dg',k,q,P.u('i_dg_f',g_))
            rows[-1].out=0; return hs(P,ch.anc[l][0],ch.op(l),ch.anc[l0][0],[ch.lw(*p) for p in ch.hops(l0,l)],[(k,rows[-1].lo,1)],rows,True)
        if how=='val': c=srv(l,l,1,[9]*e)
        else:   # one trail, read at its own epochs below y and at shifted epochs from y on
            q=[P.fin(ka,g_) for g_ in range(e-1,-1,-1)]; k=[1]; [k.append(P.H('dg',k[-1],x,P.u('i_dg_f',e-1-i))) for i,x in enumerate(q)]
            od=srv(l0,l0,k[e-y],q[e-y:]); c=bd(P,up(P,srv(l,l0,k[y],q[y:]),od,[(1,1,od.fs[0],y,e)]),[(1,ka,e,e,0)])
        return Rec(ports=[(ka,0,1)],picks=[0],cache=c,lws=[],facts=[c.fs[0]])
    hist(w,fn)
at('served fact taken as bound','cy e','valUn valKa')(lambda w:served(w,'val')); at('served facts joined at shifted epochs','cy e','upSv i_dg_f')(lambda w:served(w,'up'))
# memos and views
@at('one blind, two payments','e','i_al_A')
def _(w):
    def p(N): d=w.D([[('s',N)]],who=w.al,vb=9,fn=(w.al.pk(0),N.psi,0,0),ov={0:{'ze':7}}); w.al.press(d.req(0,1)); return w.go(d).ot
    a,b=w.give(w.al,9,9); p(a)==p(b) and w.x.add('view')
@at('replayed word shows the fillers','sp','i_z_Q',acct=(3,4,0),memo_on=True)
def _(w): N=w.give(w.al,20); a,b=[w.al.pay([(0,N)],[(w.bo.adr(),9,(7,))],1,z=5,Q=q).hd for q in([0,1,2],[0,2,3])]; 1<len(set(a.memo)&set(b.memo))<len(a.memo) and w.x.add('view')
at('string paid under another version',M3,'i_fp_par mIdx',**MO)(lambda w:mp(w,ver=4,mv=2))
@at('entry for an address known by index and key','qu','i_sd_fp seed.hr')
def _(w): any(address_tag.play('jpk',w.P.off,16*w.P.salt+i) for i in range(16)) and w.x.add('memo.readers')
@at('two values read for one note','qu','i_sd_v i_cm_v',memo_on=True)
def _(w):
    def e(X,d,m): y=w.al._k['ys'][0]; p,a=next((i*2+p,a) for i,c in enumerate(d.cells) for p,a in enumerate(c.acts) if a.kind=='o' and a.v==9); o=X.key(w.al.vr,1,0); return m[:2]+[X.entry(o,y,a.N,p),X.entry(o,y,a.N.cp(v=8),p,m=3)]
    mp(w,e); w.sw=[]; len({g_[1].v for g_ in w.bo.found(w.ch)})>1 and w.x.add('memo.reading')
@at('mint of another owner listed','qu','sMint',**MO)
def _(w): a=w.al; j,N=Memo(w.P,1).mintn(a.avk,a.vr,42,1,5); mm(w,(1,w.P.kap(N.rcm,N.pk),5,0,42)); w.bo.found(w.ch) and w.x.add('memo.readers')
@at('payee\'s note listed as the payer\'s','qu','sOut',**MO)
def _(w): mp(w); any(g_[1].pk==w.ad.pk for g_ in w.al.found(w.ch)) and w.x.add('memo.readers')
@at('text in an output shown as void','qu','voidPk',**MO)
def _(w): d=w.al.pay([(0,w.give(w.al,20))],[(w.bo.adr(2),0,(7,))],1,sign=False); w.al.press(d.req(0,len(d.cells)).cp(ys=[])); w.go(d,fee=1); w.bo.found(w.ch) and w.x.add('memo.readers')
@at('own note in a co-payer\'s cell','qu','shNotOwn',memo_on=True,**J)
def _(w):
    P=w.P; X=Memo(P,2); N=w.give(w.al,10); j=X.idx(3,1); y=Rec(a=Rec(j=j,pk=w.al.pk(j),tau=1,ek=5),r=4,text=(7,),own=True); psi=P.pad(P.rho(13,ncm(P,N)),11); L=[(0,10,0)]
    o=('o',y.a.pk,10,{'s':11,'th':shw(P,2,L),'rcm':P.H('rcm',X.seed(4,X.fp(y.a),10,(7,),X.hra(y.a)),psi)})
    d=w.D([[('s',N),('o',0,0,{'th':shw(P,1,[])})],[o,Z(w)]],rngs=[(0,1,w.al),(1,2,w.ev)],tau=13,memo=lambda d:(X.par,1,2)+X.entry(77,y,d.cells[1].acts[0].N,2,m=3)+(9,)*X.w); u=d.cells[1].acts[0]
    al=[P.alpha(a.kind,a.th,ncm(P,a.N)) for a in d.cells[1].acts]+[P.afee(P.kap(d.fn[1],d.fn[0]),*d.fn[2:])]
    w.al.press(d.req(0,1).cp(op=[(1,[]),(2,L)],conds=[Rec(j=1,i=0,op=d.ops[1],al=al,N=u.N,th=u.th,y=y,m=3)])); w.go(d)
if __name__=='__main__':
    bad=0
    for name,r,off,fn,par in ATK:
        run=lambda o:[runat(fn,r,o,dict(par,salt=s),off) for s in range(8)]; full,mut=run(()),run(off); part=[x for o in off for x in run(set(off)-{o})] if off[1:] else []
        ok=not any(a for _,a in full+part) and all(a for _,a in mut); bad+=not ok
        print('|',' + '.join(off),'|',r,'|',name,'|',full[0][0],'|',' '.join(sorted(mut[0][1])),'|','ok' if ok else 'FAIL %s %s %s'%(full,part,mut))
    print('attacks',len({a[0] for a in ATK}),'runs',len(ATK),'failures',bad)
