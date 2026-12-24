# Scripted attacks: each raises no alarm on the full model and wins with the named rules off.
import sys, itertools
from monitor import *
class W:
    def __init__(s,off,E=2,L=0,**k):
        s.P=P=Par(off=off,E=E,L=L,nu=15,**k); s.al,s.bo,s.ev=Acct(P),Acct(P),Acct(P,False); s.ch=Chain(P); s.notes=[]; s.pend=[]; s.forms=[]; s.sw=[]; s.i=100
    def nid(s): s.i+=1; return s.i
    def D(s,cells,fn=None,who=None,ov={},g=None,gj=None,tau=None,rho=None,rngs=None,**k):
        P=s.P; who=who or s.ev; c=len(cells); tau=tau or P.fresh(); id=k.get('id',0); cs=[]
        if g is None:
            if id: g,gj=P.pub(id),0
            else: gj,g=next(((j,ncm(P,a[1])) for j,l in enumerate(cells) for a in l if a[0]=='s'),(0,0))
        for j,l in enumerate(cells):
            lo,hi,ac=rngs[j] if rngs else (0,c,who)
            A=[Rec(kind='s',N=a[1],th=P.fresh(),be=a[1].be,ak=a[1].ak) if a[0]=='s' else Rec(kind='o',pk=a[1],v=a[2],th=P.fresh(),s=P.fresh(),rcm=P.fresh(),be=P.fresh()) for a in l]
            for x,a in zip(A,l):
                if isinstance(a[-1],dict) and not isinstance(a[-1],Note): x.update(a[-1])
            ce=Rec(acts=A,avk=ac.avk,pad=[P.fresh() for _ in range(P.C-len(A))],ze=P.fresh(),rho=rho or P.rho(tau,g),tau=tau,g=g,new=j==0,clr=j==gj,eb=99,lo=lo,hi=hi)
            ce.update(ov.get(j,{})); cs.append(ce)
        return Draft(P,cs,fn or (s.ev.pk(0),P.fresh(),0,0),mask=7,**k)
    def mine(s,*fs): s.ch=s.ch.apply(list(fs)); return s
    def go(s,d,fee=0,l=None,**k): f=d.form(s.ch,len(s.ch) if l is None else l,fee,**k); s.mine(f); return f
    def give(s,a,*vs,k=0):
        d=s.D([[('o',a.pk(k),v)] + ([('o',a.pk(k),u)] if u is not None else []) for v,u in itertools.zip_longest(vs[::2],vs[1::2])],vb=-sum(vs),id=s.nid()); s.go(d)
        r=[s.name(a,N,k) for N in d.outs()]; return r if len(r)>1 else r[0]
    def name(s,a,N,k=0):
        N=a.full(k,N); s.notes.append(N)
        if a is not s.ev: s.sw.append((a,k,N))
        return N
    def claim(s,d,fee=0):
        for N in d.outs()+[d.chg(fee)]:
            for a in (s.al,s.bo,s.ev):
                if N.pk==a.pk(0): s.name(a,N)
    def to(s,h): s.ch=s.ch.to(h); return s
    def wait(s,k=3): return s.to(len(s.ch)+k*s.P.E)
    def seam(s): return s.to((len(s.ch)//s.P.E+1)*s.P.E+s.P.L+1) if s.P.L+1<s.P.E else s.to((len(s.ch)//s.P.E+2)*s.P.E)
    def withdraw(s,N,**k): return s.D([[('s',N)]],vb=N.v,**k)
    def pay(s,N,cap=2,eb=99,**k): return s.al.plan([(0,N)],[(s.bo.pk(0),N.v-cap-3)],(s.al.pk(0),cap+3,cap),eb=eb,**k)
    def redo(s,pl,fn=None,act=None,cell=None,**k):
        "hostile host or prover: same coins, some field changed, no new press"
        cs=[c.cp(acts=[a.cp() for a in c.acts]) for c in pl.cells]
        for c in cs:
            if cell: c.update(cell)
            for a in c.acts:
                if act: act(a)
        h=pl.hd; kw=dict(vb=h.vb,id=h.id,ext=h.ext,memo=h.memo); kw.update(k)
        return Draft(s.P,cs,fn or pl.fn,mask=pl.ops[-1][3],**kw)
    def alarms(s):
        al=monitor(s.P,s.ch,s.notes,s.pend,s.forms)
        if not all(sweep(s.P,s.ch,*x) for x in s.sw): al.add('use.sweep')
        return al
A=[]
def atk(name,*offs,**par):
    def dec(fn):
        for o in offs: A.append((name,tuple(o.split()),fn,par))
        return fn
    return dec
E_=lambda w:w.ev.pk(0)
@atk('more out than in','V2','i_L_s')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),25)]]); w.go(d); w.claim(d)
@atk('link opens to a higher sum','V2','i_L_s')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),5)],[('o',E_(w),20)]],ov={1:{'prev':lambda p:p[:3]+((p[3]+20)%256,)+p[4:]}}); w.go(d); w.claim(d)
@atk('negative output (mod)','V5v')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),25)],[('o',77,236)]]); w.go(d); w.claim(d)
@atk('negative output (integer)','nat')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),25)],[('o',77,-20)]]); w.go(d); w.claim(d)
@atk('w wraps','V5w')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),25)]],fn=(77,1,236,0)); w.go(d); w.claim(d)
@atk('cap over w','V5cap')
def _(w): N=w.give(w.ev,5); d=w.D([[('s',N)]],fn=(E_(w),1,5,30)); w.go(d,fee=30); w.claim(d,30)
@atk('invented note','V7')
def _(w): w.give(w.al,20); w.go(w.withdraw(w.ev.full(0,Note(pk=E_(w),v=20,psi=3,rcm=4))))
@atk('wrap by many outputs','N1hi')
def _(w): N=w.give(w.ev,14); o=('o',E_(w),30); d=w.D([[('s',N),o]]+[[o,o]]*4); w.go(d); w.claim(d)
@atk('vb over range','N1vb')
def _(w): N=w.give(w.ev,5); w.go(w.D([[('s',N)]],vb=261))
@atk('change larger than w - fee','V5cm')
def _(w):
    N=w.give(w.ev,5); d=w.D([[('s',N)]],fn=(E_(w),1,5,0)); f=d.form(w.ch,1); X=d.chg(0).cp(v=30); f.cmx=ncm(w.P,X); w.mine(f); w.name(w.ev,X)
@atk('larger cm on the wire','V6o0')
def _(w):
    N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),5)]]); f=d.form(w.ch,1); X=d.outs()[0].cp(v=30); f.pairs[1]=(ncm(w.P,X),f.pairs[1][1]); w.mine(f); w.name(w.ev,X)
@atk('unproved action','N1len')
def _(w):
    N=w.give(w.ev,5); d=w.D([[('s',N),('o',E_(w),5)]]); f=d.form(w.ch,1); X=Note(pk=E_(w),v=30,psi=1,rcm=2); f.pairs.append((ncm(w.P,X),9)); w.mine(f); w.name(w.ev,X)
@atk('no cell, free change','N1lo')
def _(w): f=w.D([]).form(w.ch,0); X=Note(pk=E_(w),v=30,psi=1,rcm=2); f.cmx=ncm(w.P,X); w.mine(f); w.name(w.ev,X)
def fork(w):
    g=w.ch; N=w.give(w.ev,20); dead=w.ch; w.ch=g; w.give(w.al,20); return N,dead
@atk('anchor of a dead fork','N2known')
def _(w): N,dead=fork(w); f=w.withdraw(N).form(dead,1); f.an=dead.anc[1][0]; f.l=1; w.mine(f)
@atk('note root not the anchor\'s','V1','i_an_rt')
def _(w): N,dead=fork(w); w.mine(w.withdraw(N).form(dead,1))
@atk('V uncovered','N5V')
def _(w): w.give(w.al,20); f=w.withdraw(w.ev.full(0,Note(pk=E_(w),v=20,psi=3,rcm=4))).form(w.ch,1); f.VW=[None]; w.mine(f)
@atk('value not committed','i_cm_v')
def _(w): w.give(w.al,25); N=w.give(w.ev,1); w.go(w.withdraw(Note(N,v=25)))
def first(w):
    w.give(w.al,20); N=w.give(w.ev,20); return N
@atk('respend, same epoch','N4p0','N4file',E=4)
def _(w): N=first(w); w.seam(); w.go(w.withdraw(N)); w.go(w.withdraw(N))
@atk('respend, two forms in a block','N4p0')
def _(w): N=first(w); w.seam(); h=len(w.ch); w.mine(w.withdraw(N).form(w.ch,h),w.withdraw(N).form(w.ch,h))
@atk('respend on the older epoch','N4p1',E=4)
def _(w): N=first(w); l=len(w.ch); w.seam(); w.go(w.withdraw(N)); w.go(w.withdraw(N),l=l)
@atk('respend on the next epoch','N4p0',E=4)
def _(w): N=first(w); l=len(w.ch); w.seam(); w.go(w.withdraw(N),l=l); w.go(w.withdraw(N))
@atk('respend with an expired form','N2age')
def _(w): N=first(w); l=len(w.ch); w.go(w.withdraw(N)); w.wait(4); w.go(w.withdraw(N),l=l)
@atk('both seats of one form','N3 N4p0')
def _(w): N=w.give(w.ev,10); w.give(w.al,10); w.seam(); w.go(w.D([[('s',N),('s',N)]],vb=20))
def old(w):
    N=first(w); w.pre=w.ch; w.y=len(w.ch)//w.P.E; w.go(w.withdraw(N)); w.wait(3); f=w.withdraw(N).form(w.ch,len(w.ch)); return N,f,f.VW[0].pos[0],w.P.nf(nmk(w.P,N),w.y)
@atk('old note, no history','V8cover','N4file')
def _(w): w.mine(old(w)[1])
@atk('reads of another note','V8mk')
def _(w):
    N,f,a,q=old(w); a.mkr=5; a.reads={g:w.ch.read(w.P.nf(5,g),g,f.e) for g in range(f.e)}; w.mine(f)
@atk('reads of another chain','V8in','V1','i_an_hist')
def _(w):
    N,f,a,q=old(w); o=w.pre.to(len(w.ch)); a.reads={g:o.read(w.P.nf(nmk(w.P,N),g),g,f.e) for g in range(f.e)}
    if 'V8in' not in w.t: f.VW[0].hist=o.anc[-1][2]
    w.mine(f)
@atk('gap that ends at the word','V8hi')
def _(w): N,f,a,q=old(w); a.reads[w.y]=w.ch.gapread(w.y,f.e,sorted(w.ch.F[w.y]).index(q)); w.mine(f)
@atk('gap that starts at the word','V8lo')
def _(w): N,f,a,q=old(w); a.reads[w.y]=w.ch.gapread(w.y,f.e,sorted(w.ch.F[w.y]).index(q)+1); w.mine(f)
@atk('read in another file','V8at')
def _(w): N,f,a,q=old(w); a.reads[w.y]=w.ch.read(q,w.y+1,f.e); w.mine(f)
@atk('false birth epoch','V7b')
def _(w): N,f,a,q=old(w); a.b=w.y+1; w.mine(f)
@atk('free first word','V6s0',E=4)
def _(w): N=first(w); w.seam(); w.go(w.withdraw(N)); f=w.withdraw(N).form(w.ch,len(w.ch)); f.pairs[0]=(5,f.pairs[0][1]); w.mine(f)
@atk('free second word','V6s1',E=4)
def _(w): N=first(w); l=len(w.ch); w.seam(); f=w.withdraw(N).form(w.ch,l); f.pairs[0]=(f.pairs[0][0],5); w.mine(f); w.go(w.withdraw(N))
@atk('pair swapped','V6s0 V6s1',E=4)
def _(w): N=first(w); w.seam(); w.go(w.withdraw(N)); f=w.withdraw(N).form(w.ch,len(w.ch)); f.pairs[0]=f.pairs[0][::-1]; w.mine(f)
for fld,o in (('nk','i_pk_nk'),('rcm','i_own_rcm'),('psi','i_cm_psi')):
    atk('second nullifier by free '+fld,o)(lambda w,fld=fld:(lambda N:(w.go(w.withdraw(N)),w.go(w.withdraw((lambda X:Note(X,pk=w.P.pk(X.ak,X.nk)))(Note(N,**{fld:9}))))))(first(w)))
def twin(w):
    "Eve pays Bob 10 on ground N1; three epochs later tries the same pad and rcm with another value"
    N1,N2=w.give(w.ev,10,12); w.o={'s':11,'rcm':12}; d=w.D([[('s',N1),('o',w.bo.pk(0),10,w.o)]],tau=13); w.go(d); w.claim(d); w.wait(3)
    w.r=d.cells[0].rho; w.g=ncm(w.P,N1); w.B=('o',w.bo.pk(0),12,w.o); w.Z=('o',E_(w),0); return N2
def fin(w,d,**k): w.go(d,**k); w.claim(d)
@atk('twin: rho not of the ground','V4d_rho')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],rho=w.r))
@atk('twin: ground not spent here','V4d_g')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],g=w.g,gj=0,tau=13))
@atk('twin: left owed','V4b')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],rho=w.r,ov={0:{'clr':False}},o0=1))
@atk('twin: owed rho dropped','V4b')
def _(w): N=twin(w); fin(w,w.D([[w.B,w.Z],[('s',N)]],ov={0:{'rho':w.r},1:{'new':True}}))
@atk('twin: first cell not new','V4a')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],rho=w.r,ov={0:{'clr':False,'new':False}}))
@atk('twin: carried rho changed','V4c')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.Z],[w.B]],ov={1:{'rho':w.r}}))
@atk('twin: owed bit reopened','i_L_o','V2')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],rho=w.r,ov={0:{'clr':False}},o0=0))
@atk('twin: rho reopened','i_L_rho','V2')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.Z],[w.B]],ov={1:{'rho':w.r,'prev':lambda p:p[:2]+(w.r,)+p[3:]}}))
@atk('twin: same coins, other ground','i_pad_rho','i_rho_g','i_mk_psi','i_psi')
def _(w): N=twin(w); fin(w,w.D([[('s',N),w.B]],tau=13))
@atk('twin: one pad twice in a form','N3',E=4)
def _(w): N=w.give(w.ev,10); w.seam(); o={'s':11,'rcm':12}; fin(w,w.D([[('s',N),('o',w.bo.pk(0),4,o)],[('o',w.bo.pk(0),6,o)]]))
@atk('twin change','i_cmx_A')
def _(w):
    N1,N2=w.give(w.ev,10,12); fin(w,w.D([[('s',N1)]],fn=(w.bo.pk(0),5,10,0))); fin(w,w.D([[('s',N2)]],fn=(w.bo.pk(0),5,12,0)))
@atk('input-free form replayed','V4d_id')
def _(w): d=w.D([[('o',w.bo.pk(0),0)]],g=w.P.pub(0),gj=0); w.go(d); w.wait(3); w.go(d)
@atk('deposit replayed after the window','N6')
def _(w): d=w.al.plan([],[(w.bo.pk(0),9)],(w.al.pk(0),0,0),vb=-9,id=7); fin(w,d); w.wait(3); w.go(d)
@atk('payment replayed after the window','V8cover')
def _(w): w.give(w.bo,20); d=w.pay(w.give(w.al,20)); w.go(d); w.wait(3); w.go(d)
def pend(w):
    N=w.give(w.al,20); M=w.give(w.ev,15); w.seam(); d=w.pay(N); Y=w.al.prove(d,w.ch,len(w.ch),1); w.pend.append(Y); i=[a.kind for a in d.cells[0].acts].index('o'); return N,M,d,Y,i
@atk('burn: nullifier shown as an output word','V6o0')
def _(w): N,M,d,Y,i=pend(w); f=w.D([[('s',M),('o',E_(w),15)]]).form(w.ch,len(w.ch)); f.pairs[1]=(Y.pairs[1-i][0],f.pairs[1][1]); w.mine(f)
@atk('burn: nullifier shown by another spend','V6s0')
def _(w): N,M,d,Y,i=pend(w); f=w.withdraw(M).form(w.ch,len(w.ch)); f.pairs[0]=(Y.pairs[1-i][0],f.pairs[0][1]); w.mine(f)
@atk('block: pad copied','V6o1')
def _(w): N,M,d,Y,i=pend(w); f=w.D([[('s',M),('o',E_(w),15)]]).form(w.ch,len(w.ch)); f.pairs[1]=(f.pairs[1][0],Y.pairs[i][1]); w.mine(f)
@atk('block: payee or prover makes the output first','i_psi','V4d_rho','i_pad_rho')
def _(w): N,M,d,Y,i=pend(w); a=d.cells[0].acts[i]; w.go(w.D([[('s',M),('o',a.pk,a.v,{'s':a.s,'rcm':a.rcm})]],rho=None if 'V4d_rho' not in w.t else d.cells[0].rho))
@atk('burn: twin note under the thief\'s key','i_mk_ak i_mk_psi')
def _(w):
    N=w.give(w.al,20); pk=w.P.pk(w.ev.ak(0),N.nk); d=w.D([[('o',pk,1,{'rcm':N.rcm})]],vb=-1,id=5); w.go(d); w.go(w.withdraw(Note(w.ev.full(0,d.outs()[0]),nk=N.nk)))
@atk('nullifier shown on a fork under the thief\'s key','i_mk_ak')
def _(w):
    g=w.ch; o={'s':1,'rcm':2}; d=w.D([[('o',w.al.pk(0),5,o)]],vb=-5,id=5,tau=3); fin(w,d); main=w.ch; w.ch=g
    d=w.D([[('o',w.P.pk(w.ev.ak(0),w.al.nk(0)),5,o)]],vb=-5,id=5,tau=3); w.go(d); w.forms.append(w.go(w.withdraw(Note(w.ev.full(0,d.outs()[0]),nk=w.al.nk(0))))); w.ch=main
@atk('no signature','S3','N5S')
def _(w): w.go(w.withdraw(w.give(w.al,20),who=w.al))
@atk('thief\'s key in S','S1','i_ak_avk')
def _(w): w.go(w.withdraw(w.give(w.al,20),who=w.al,ov={0:{'savk':w.ev.avk}}))
@atk('keys not under rk','i_rk_ak','S1')
def _(w): w.go(w.withdraw(w.give(w.al,20)))
@atk('victim beside thief','S1','i_rk_ak')
def _(w): N=w.give(w.al,20); M=w.give(w.ev,1); w.go(w.D([[('s',M),('s',N)]],vb=21))
@atk('note opened on the thief\'s key','i_pk_ak','i_own_pk','i_cm_k')
def _(w): N=w.give(w.al,20); w.go(w.withdraw(Note(N,ak=w.ev.ak(0),be=w.ev.be(0),pk=w.P.pk(w.ev.ak(0),N.nk))))
def two(w,order,slo,shi):
    N1,N2=w.give(w.al,10,12); own=[('s',N1),('o',w.al.pk(0),10)]; bad=[('s',N2),('o',E_(w),12)]; j=order; r=[None,None]; r[j]=(j,j+1,w.al); r[1-j]=(j,j+1,w.al)
    d=w.D([own,bad] if j==0 else [bad,own],rngs=r,fn=(w.al.pk(0),4,0,0),ov={1-j:{'slo':slo,'shi':shi}}); w.al.press(d.req(j,j+1)); w.go(d)
atk('cell above the range','S2hi')(lambda w:two(w,0,0,1)); atk('cell below the range','S2lo')(lambda w:two(w,1,1,2)); atk('range not signed','i_msg_rng')(lambda w:two(w,0,0,2))
@atk('overlapping ranges count one output twice','i_rng','i_rk_ga',nmax=8,M=20)
def _(w):
    N1,N2=w.give(w.al,10,10); z=('o',w.al.pk(0),0)
    d=w.D([[('s',N1),z],[('o',w.al.pk(0),10),z],[('s',N2),z],[('o',E_(w),10)]],rngs=[(0,2,w.al),(0,2,w.al),(1,3,w.al),(3,4,w.ev)]); w.al.press(d.req(0,2)); w.al.press(d.req(1,3)); w.go(d)
@atk('display is not the wire','D1')
def _(w):
    N=w.give(w.al,20); a=w.D([[('s',N),('o',w.bo.pk(0),20)]],who=w.al); b=w.D([[('s',N),('o',E_(w),20)]],who=w.al); w.al.press(a.req(0,1).cp(hd=b.hd)); w.go(b)
def swap(w):
    def f(a):
        if a.kind=='o': a.pk=E_(w)
    return f
@atk('payee swapped after approval','i_a_cm','i_L_B','i_m_A','i_cm_k')
def _(w): d=w.pay(w.give(w.al,20)); w.go(w.redo(d,act=swap(w)))
@atk('other outputs under the descriptor','V3')
def _(w):
    d=w.pay(w.give(w.al,20)); x=w.redo(d,act=swap(w)); f=x.form(w.ch,1); g=d.form(w.ch,1); f.As,f.SW,f.cmx=g.As,g.SW,g.cmx; f.VW[0].prev=g.VW[0].prev; w.mine(f)
@atk('change redirected','i_f_k')
def _(w): d=w.pay(w.give(w.al,20)); w.go(w.redo(d,fn=(E_(w),)+d.fn[1:]))
@atk('cap raised','i_f_cap')
def _(w): d=w.pay(w.give(w.al,20)); w.go(w.redo(d,fn=d.fn[:3]+(5,)),fee=5)
@atk('fee over the cap','V5fee')
def _(w): w.go(w.pay(w.give(w.al,20)),fee=5)
@atk('change moved to vb','i_f_w i_m_vb')
def _(w): d=w.pay(w.give(w.al,20)); w.go(w.redo(d,fn=d.fn[:2]+(2,2),vb=3))
@atk('shown change larger','i_f_w')
def _(w):
    N=w.give(w.al,20); d=w.D([[('s',N)]],who=w.al,fn=(w.al.pk(0),4,15,0),vb=5); q=d.req(0,1); q.cells[0].fn=(w.al.pk(0),4,20,0); w.al.press(q); w.go(d)
for fld in ('memo','ext','id'): atk(fld+' edited','i_m_'+fld)(lambda w,fld=fld:w.go(w.redo(w.pay(w.give(w.al,20)),**{fld:55})))
for fld in ('vb','n'):
    @atk('false '+fld+' on the display','i_m_'+fld)
    def _(w,fld=fld):
        N=w.give(w.al,20); d=w.D([[('s',N),('o',w.bo.pk(0),20)]],who=w.al); w.al.press(d.req(0,1).cp(hd=d.hd.cp(**{fld:d.hd[fld]+1}))); w.go(d)
@atk('memo of a deposit edited','S3','S1')
def _(w): d=w.al.plan([],[(w.bo.pk(0),9)],(w.al.pk(0),0,0),vb=-9,id=7); w.go(w.redo(d,memo=5,cell={'savk':w.ev.avk} if 'S1' in w.t else None))
@atk('approval revived past its last epoch','V5e')
def _(w): d=w.pay(w.give(w.al,20),eb=0); w.wait(3); w.go(d)
@atk('last epoch reopened','i_L_e')
def _(w): d=w.pay(w.give(w.al,20),eb=0); w.wait(3); w.go(w.redo(d,cell={'eb':99}))
@atk('old form mined past the deadline','N2age')
def _(w): d=w.pay(w.give(w.al,20),eb=0); w.wait(3); w.go(d,l=1)
@atk('own spend shown as an output','i_a_kind')
def _(w):
    N=w.give(w.al,20); d=w.withdraw(N,who=w.al); q=d.req(0,1); q.cells[0].acts=[('o',)+q.cells[0].acts[0][1:]]; w.al.press(q); w.go(d)
@atk('last range feeds a hidden output','D2fee')
def _(w):
    N=w.give(w.al,20); d=w.D([[('o',E_(w),20),('o',E_(w),0)],[('s',N)]],rngs=[(0,1,w.ev),(1,2,w.al)],fn=(w.al.pk(0),4,0,0)); w.al.press(d.req(1,2)); w.go(d)
@atk('first range feeds a hidden output','D2none')
def _(w):
    N=w.give(w.al,20); d=w.D([[('s',N),('o',w.al.pk(0),1)],[('o',E_(w),19)]],rngs=[(0,1,w.al),(1,2,w.ev)]); w.al.press(d.req(0,1)); w.go(d)
@atk('public input feeds a hidden output','D2id')
def _(w):
    d=w.D([[('o',w.al.pk(0),1),('o',w.al.pk(0),0)],[('o',E_(w),19)]],rngs=[(0,1,w.al),(1,2,w.ev)],vb=-20,id=5); w.al.press(d.req(0,1)); w.go(d)
@atk('credit of a foreign note','wPk')
def _(w): w.sw.append((w.al,0,w.give(w.ev,5)))
@atk('credit of no leaf','wLeaf')
def _(w): w.give(w.ev,5); w.sw.append((w.al,0,Note(pk=w.al.pk(0),v=5,psi=1,rcm=2)))
@atk('credit of a spent note','wSpent')
def _(w): w.go(w.pay(w.give(w.al,20)))
@atk('block wider than the tree','room')
def _(w):
    ds=[w.D([[('o',w.bo.pk(0),1)]],vb=-1,id=w.nid()) for _ in range(33)]; w.mine(*[d.form(w.ch,0) for d in ds]); w.claim(ds[-1])
@atk('chain longer than the tree','height',K=40)
def _(w): w.to(33); w.give(w.bo,5)
@atk('any spend (its two words coincide)','i_nf_f')
def _(w): w.give(w.al,5)
@atk('change above M by a negative fee','nat')
def _(w): N=w.give(w.ev,30); d=w.D([[('s',N)]],fn=(w.bo.pk(0),1,30,0)); w.go(d,fee=-5); w.claim(d,-5)
def run(fn,off,par,t=None):
    w=W(off,**par); w.t=t or off
    try: fn(w)
    except Refuse as e: return 'refused '+str(e),set()
    return 'mined',w.alarms()
RULES='nat V1 V2 V3 V4a V4b V4c V4d_rho V4d_g V4d_id V5v V5e V5fee V5cap V5w V5cm V6s0 V6s1 V6o0 V6o1 V7 V7b V8cover V8mk V8lo V8hi V8at V8in V8K S1 S2lo S2hi S3 height room N1lo N1hi N1len N1vb N2known N2age N2idx N3 N4p0 N4p1 N4file N5V N5S N6 D1 D2fee D2id D2none wPk wLeaf wSpent'.split()
import re, model
INP=sorted(set(re.findall(r"'(i_\w+)'",open(model.__file__).read())))
def bydesign():
    out=[]
    w=W(()); d=w.pay(w.give(w.al,20),eb=3); w.to(7); w.go(d); out.append(('approval revived up to its last epoch',w.alarms()))
    w=W(()); a,b=w.give(w.al,15,15); w.go(w.pay(a)); w.go(w.pay(b)); out.append(('retry or clone on another note pays twice',w.alarms()))
    w=W(()); d=w.pay(w.give(w.al,20)); w.go(w.redo(d),fee=2); out.append(('witness holder sets the fee to the cap',w.alarms()))
    w=W(()); d=w.pay(w.give(w.al,20)); g=w.ch; w.forms.append(w.go(d,fee=1)); c=w.al.plan([(0,d.chg(1))],[],(w.al.pk(0),4,0)); w.ch=g; w.go(d,fee=2)
    try: w.al.prove(c,w.ch,len(w.ch),0); r='child mined'
    except Refuse: r='child void'
    out.append(('one approval on two forks; reorg to another fee: '+r,w.alarms()))
    w=W((),K=2); N=w.give(w.al,20); w.wait(4)
    try: w.al.prove(w.pay(N),w.ch,len(w.ch),0); r='spent'
    except Refuse as e: r='refused '+str(e)
    out.append(('note older than K epochs: '+r,w.alarms()))
    w=W(()); d=w.al.plan([],[(w.bo.pk(0),9)],(w.al.pk(0),0,0),vb=-9,id=7); w.go(w.redo(d,memo=5,cell={'avk':w.ev.avk},fn=(E_(w),1,0,0))); out.append(('prover of V rebuilds a deposit under its own key (N6 checks no owner of id)',w.alarms()))
    return out
if __name__=='__main__':
    bad=0; single=set(); multi=set(); names=set()
    for name,off,fn,par in A:
        row=[]
        for L in (0,1):
            p=dict(par); p['L']=L; p['E']=max(par.get('E',2),3) if L else par.get('E',2)
            f,al0=run(fn,(),p,off); m,al=run(fn,off,p); ok=not al0 and bool(al); bad+=not ok; row.append((f,sorted(al),ok,m))
        sub=[s for k in range(1,len(off)) for s in itertools.combinations(off,k) if run(fn,s,par,off)[1]]
        (single if len(off)==1 else multi).update(off); names.add(name)
        print('|',' + '.join(off),'|',name,'|',row[0][0],'|',', '.join(sorted({GAME[x] for x in row[0][1]})),'|',' '.join(row[0][1]),'|','ok' if row[0][2] and row[1][2] else 'FAIL %s'%row,('subset wins %s'%sub if sub else ''))
    print('attacks',len(names),'attack-mutant pairs',len(A),'x 2 dials; failures',bad)
    print('checks',len(RULES),'inputs',len(INP),'broken alone',len(single),'only jointly',sorted(multi-single),'no attack',[r for r in RULES+INP if r not in single|multi])
    for n,a in bydesign(): print('by design:',n,sorted(a))
