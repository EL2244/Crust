# The recursive ledger on top of the pruned-ledger model: rows, items, history, caches, quorums, merging.
# Ideal hash, signature, token, KEM and proof box.
import os, sys
sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','hash-signature-ledger'))
from model import *
import model as M0
CFG=dict(au='qu',r=2,t=1,n=1,bad=0,dev='whole')
INF=255
def Row(**k):
    r=Rec(h0=0,br=1,C=2,au='qu',r=2,tmax=2,K=6,nmax=6,cap=99,nst=99,vers=(2,),joint=False); r.update(k)
    r.setdefault('eo',r.au=='e'); r.setdefault('pin',r.br); r.setdefault('cyc',r.au in('cycle','e')); r.setdefault('m',r.C); return r
class Par(M0.Par):
    def __init__(s,rows=None,memo_on=False,dev=None,dk=2,**k):
        M0.Par.__init__(s,**k); c=CFG; r=4 if c['au'] in('cycle','e') else c['r']
        s.rows=rows or [Row(C=s.C,K=s.K,nmax=s.nmax,au=c['au'],r=r,tmax=4 if c['au']!='qu' else r)]
        s.memo_on=memo_on; s.dev=dev or c['dev']; s.dk=dk; s.ds=max(1,(2*s.E-1).bit_length()); s.NB=256; s.g=2
        s.hkey={}; s.htk={}; s.rowlog=set(); s.box=set(); s.ext={}; s.accts={}; s.kem={}; s.cur=s.rows[0].br; s.lown={}; s.lsig=set(); s.use(s.rows[0])
    def use(s,R): s.R=R; s.C,s.K,s.nmax=R.C,R.K,R.nmax; return R
    def row(s,br): return next((r for r in s.rows if r.br==br),None)
    def at(s,h): return [r for r in s.rows if r.h0<=h][-1]
    def tg(s,name,a,b): return b if name in s.off else a
    def ka(s,mk): return s.H('ka',mk)
    def fin(s,ka,f): return s.H('nf',ka,s.u('i_nf_f',f))
    def nf(s,mk,f): return s.fin(s.ka(mk),f)
    def an(s,e,rt,hist,sp=0): return s.H('an',s.u('i_an_e',e),s.u('i_an_rt',rt),s.u('i_an_hist',hist),s.u('i_an_span',sp))
    def rec(s,prev,f,lo,root): return s.H('rec',s.u('i_rec_prev',prev),s.u('i_rec_f',f),s.u('i_rec_lo',lo),root)
    def tx(s,f):
        return s.H('tx',s.u('i_m_n',f.n),s.u('i_m_vb',f.vb),s.u('i_m_br',f.br),s.u('i_m_exp',f.exp),s.u('i_m_id',f.id),s.u('i_m_ext',f.ext),s.u('i_m_memo',f.memo),s.u('i_m_A',tuple(f.As)))
    def pol(s,t,root,hv): return s.H('pol',s.u('i_au_t',t),1,s.dk,s.u('i_au_root',root),s.u('i_au_hv',hv))
    def kl(s,key,tk): return s.H('kl',s.u('i_kl_key',key),s.u('i_kl_tk',tk))
    def sq(s,z,j,b): return s.H('sq',z,s.u('i_sq_j',j),s.u('i_sq_b',b),s.u('i_sq_r',s.R.r))
    def mint(s,m): return s.cm(m[1],s.H(s.tg('tag_mint','mint','pad'),*((m[0],) if 'tag_mint' not in s.off else m[3])) if 'i_mint_id' not in s.off else 0,m[2])
    def ver(s,key,msg): return key not in s.hkey or (key,msg) in s.sigs
    # items and words
    def D(s,f,j):
        c=len(f.As); fi,la=j==0,j==c-1; pr=f.pairs[j*s.C:(j+1)*s.C]
        return s.H('DV',s.u('i_X_pos',(fi,la)),s.u('i_X_u',(f.id!=0,s.pub(f.id))),s.u('i_X_on',len(pr)),s.u('i_X_vb',f.vb if fi else 0),s.u('i_X_fee',f.fee if la else 0),s.u('i_X_Ap',f.As[j-1]),s.u('i_X_A',f.As[j]),s.u('i_X_cm',f.cmx if la else 0),s.u('i_X_e',f.e),s.u('i_X_tg',tuple(f.get('tgx',pr))))
    def fS(s,f,j): return s.H('DS',s.u('i_S_A',f.As[j]),s.u('i_S_tx',s.tx(f)),s.u('i_S_j',j),s.u('i_S_Ap',f.As[j-1]))
    def uk(s,a,tk): return s.H('u',a,s.u('i_u_tk',tk))
    def ccw(s,ot,f,c): return s.H('cc',s.u('i_cc_u',ot),s.u('i_cc_f',f),s.u('i_cc_c',c),s.u('i_cc_id',s.R.pin))
    def cc(s,f): return s.ccw(f.get('ot',0),s.fS(f,0),len(f.As))
    def DL(s,A,cc): return s.H('DL',s.u('i_DL_A',A),s.u('i_DL_cc',cc))
    def DR(s,f,ot): return s.H(s.tg('tag_DR','DR','DL'),s.u('i_DR_f',f),s.u('i_DR_u',ot))
    def sn(s,a,b): return s.H('sn',a,b)
    def ls(s,a,b): return s.H(s.tg('tag_ls','ls','sn'),a,b)
    def it(s,y,a): return s.H('it',y,s.u('i_it_a',a))
    def okw(s,n,m,msg,avk): return s.H('ok',s.u('i_ok_n',n),s.u('i_ok_mask',m),s.u('i_ok_msg',msg),s.u('i_ok_avk',avk))
def eff(f): return (f.n,f.vb,f.br,f.exp,f.id,f.ext,f.memo,tuple(f.As))
def place(p): return sum(b<<k for k,(b,_) in enumerate(p))
# ---- history: ports, picks, rows
def inner(P,hist,ports,rows,srv=False):
    lv,pv,k=False,0,0
    for r in rows:
        if len(r.path)!=P.d: raise Refuse('Vshape')
        P.need('hGo',not r.go or lv)
        if srv: P.need('svKey',not r.go or r.ka==k); q=r.q
        else: P.need('gapMk',not r.go or r.ka==k); q=P.fin(r.ka,r.f)
        if r.live:
            P.need('V8at',P.rec(r.prev,r.f,r.lo,r.root)==(pv if r.go else hist)); P.need('V8lo',r.a<q); P.need('V8hi',q<r.b or r.b==0); P.need('V8in',P.climb('hn',P.H('gap',r.a,r.b),r.path)==r.root)
        lv,pv,k=r.live,r.prev,(P.H('dg',r.ka,P.u('i_dg_q',q),P.u('i_dg_f',r.f)) if srv else r.ka); r['kout']=k
    for i,(ka,lo,use) in enumerate(ports):
        o=[r for r in rows if r.out==i]; P.need('hPort',not use or o)
        for r in o: P.need('hLive',r.live); P.need('hKey',r.kout==ka); P.need('hLo',r.lo==lo)
def fact(P,x): return P.H(P.tg('tag_sg','sg','un') if x[0]=='sg' else 'un',P.u('i_un_lo',x[1]),P.u('i_un_te',x[2]),P.u('i_un_ka',x[3])) if x else 0
def croot(P,c): return P.H('cr',P.u('i_cr_a0',c.a0),P.u('i_cr_a',c.a),tuple(c.t))
def lift1(P,a,lw):
    if len(lw.path)!=P.ds+1: raise Refuse('Lshape')
    P.need('liftAn',a==P.an(*lw.op)); P.need('liftIn',P.climb('span',lw.low,lw.path)==lw.op[3]); return lw.low
def unlift(P,a,lws):
    for l in lws: a=lift1(P,a,l)
    return a
def known(P,name,x): P.need(name,(P.u('pin',P.R.pin),x) in P.box)
def put(P,x): P.box.add((P.u('pin',P.R.pin),x)); return x
def hs(P,a,op,a0,lws,ports,rows,srv=False,te=None):
    P.need('hsAn',a==P.an(*op)); P.need('hsLift',unlift(P,a,lws)==a0); inner(P,op[2],ports,rows,srv); te=op[0] if te is None or 'hsTe' not in P.off else te
    fs=[(('sg' if srv else 'un'),lo,te,ka) if use else None for ka,lo,use in ports]; c=Rec(a0=a0,a=a,fs=fs,t=[fact(P,x) for x in fs]); put(P,croot(P,c)); return c
def up(P,new,old,slots,start=False):
    "slot: (ld, im, r, lo, te) for each leaf of old"
    known(P,'upNew',croot(P,new)); known(P,'upOld',croot(P,old)); P.need('upAn',old.a in(new.a0,new.a)); fs=[]
    for i,(ld,im,r,lo,te) in enumerate(slots):
        u=0 if start or i>=len(old.t) else old.t[i]
        if ld: P.need('upLd',fact(P,r)==u)
        if im: P.need('upIm',fact(P,(r[0],lo,te,r[3])) in new.t)
        if ld and im: P.need('upGap',lo<=r[2]); P.need('upSv',r[0]=='un')
        if im and not ld: P.need('upLo',lo==r[1])
        fs.append((r[0],r[1],te if im else r[2],r[3]) if ld or im else None)
    c=Rec(a0=new.a if start else old.a0,a=new.a,fs=fs,t=[fact(P,x) for x in fs]); put(P,croot(P,c)); return c
def bd(P,old,lanes):
    known(P,'bdOld',croot(P,old)); fs=[]
    for k,ka,te,n,lo in lanes:
        if n<0: raise Refuse('Bshape')
        for i in range(n): w=(te-1-i)%P.NB; k=P.H('dg',k,P.u('i_dg_q',P.fin(ka,w)),P.u('i_dg_f',w))
        if 'bdLen' not in P.off: lo=(te-n)%P.NB
        P.need('bdIn',fact(P,('sg',lo,te,k)) in old.t); fs.append(('un',lo,te,ka))
    c=Rec(a0=old.a0,a=old.a,fs=fs,t=[fact(P,x) for x in fs]); put(P,croot(P,c)); return c
def evid(P,w,ns,e):
    ports,picks,rows=[],[],[]
    for a,n in zip(w.pos,ns):
        pk=None
        if a.kind=='s':
            b=a.get('b',P.index(a.path)//P.E) if 'V7b' in P.off else P.index(a.path)//P.E; rs=[a.reads.get(g) for g in range(w.get('top',e)-1,b-1,-1)]
            if rs and all(rs):
                ka=P.ka(a.get('mkr',n[4])); pk=len(ports); ports.append((ka,b,True)); rows+=[r.cp(ka=ka,live=True,go=i>0,out=pk if i==len(rs)-1 else None) for i,r in enumerate(rs)]
        picks.append(pk)
    return Rec(ports=ports,picks=picks,rows=rows)
def V(P,an,f,j,w):
    c=len(f.As); first,last=j==0,j==c-1; prs=f.pairs[j*P.C:(j+1)*P.C]
    if w is None or len(w.pos)!=len(prs) or len(w.aks)!=P.C or w.prev[4] not in(0,1) or not 0<=w.prev[3]<P.MOD: raise Refuse('Vshape')
    P.need('V1',an==P.an(f.e,w.rt,w.hist,w.span)); P.need('V2',P.cell(w.prev)==f.As[j-1])
    op,ns=opening(P,w,first,last,f.vb); P.need('V3',P.cell(op)==f.As[j])
    P.need('V4a',w.new or not first); P.need('V4b',not(w.new and w.prev[4])); P.need('V4c',w.new or w.rho==w.prev[2])
    if w.clr:
        P.need('V4d_rho',w.rho==P.rho(w.tau,w.g))
        P.need('V4d_g',any(a.kind=='s' and n[3]==w.g for a,n in zip(w.pos,ns)) or ((f.id!=0 or 'V4d_id' in P.off) and w.g==P.pub(f.id)))
    nat(P,*[a.v for a in w.pos]); P.need('V5v',all(a.v<=P.M for a in w.pos)); P.need('V5e',f.e<=w.eb)
    if last:
        k,ww,cap=w.fn; nat(P,f.fee,cap,ww); P.need('V5fee',f.fee<=cap); P.need('V5cap',cap<=ww); P.need('V5w',ww<=P.M); P.need('V5cm',f.cmx==P.cm(k,P.chgpsi(f.As[j]),(ww-f.fee)%P.MOD))
    ev=w.get('ev') or evid(P,w,ns,f.e)
    if len(ev.ports)>P.R.m or len(ev.picks)!=len(w.pos) or any(pk is not None and not 0<=pk<len(ev.ports) for pk in ev.picks): raise Refuse('Vshape')
    for a,n,(t0,t1),pk in zip(w.pos,ns,prs,ev.picks):
        if a.kind=='o': P.need('V6o0',t0==n[3]); P.need('V6o1',t1==P.pad(w.rho,a.s)); continue
        P.need('V6s0',t0==P.nf(n[4],f.e)); P.need('V6s1',t1==P.nf(n[4],f.e+1))
        if not P.plen(a.path): raise Refuse('Vshape')
        P.need('V7',P.climb('nd',n[3],a.path)==w.rt); b=P.index(a.path)//P.E
        if 'V7b' in P.off: b=a.get('b',b)
        P.need('V8cover',b>=f.e or pk is not None)
        if pk is not None: ka,lo,use=ev.ports[pk]; P.need('hUse',use); P.need('V8mk',ka==P.ka(n[4])); P.need('hBirth',lo<=b)
    if 'cache' in ev:
        if not P.R.cyc: raise Refuse('noval')
        if len(ev.facts)!=len(ev.ports): raise Refuse('Vshape')
        ca=ev.cache; known(P,'valKid',croot(P,ca)); P.need('valLift',len(ev.lws)<=1 and unlift(P,an,ev.lws)==ca.a)
        for (ka,lo,use),x in zip(ev.ports,ev.facts):
            if use: P.need('valIn',fact(P,x) in ca.t); P.need('valUn',x[0]=='un'); P.need('valLo',x[1]<=lo); P.need('valTe',x[2]==f.e); P.need('valKa',x[3]==ka)
    else: P.need('V8K',len(ev.rows)<=P.K); inner(P,w.hist,ev.ports,ev.rows)
# ---- authority
def under(P,name,r,root):
    if len(r.path)!=P.dk or any(b not in(0,1) for b,_ in r.path): raise Refuse('Sshape')
    P.need(name,P.climb('kn',P.kl(r.key,r.tk),r.path)==root)
def Score(P,f,j,w):
    if w is None or len(w.bes)!=P.C: raise Refuse('Sshape')
    P.need('S1',f.As[j]==P.H('cell',P.rk(w.ga,[P.ak(w.avk,b) for b in w.bes]),w.rest)); P.need('S2lo',w.lo<=j); P.need('S2hi',j<w.hi); return P.msg(P.tx(f),w.lo,w.hi)
def ring(P,j,w,wide):
    "slots of cell j: under the policy, sorted, and tied to the bounds if the quorum is wide"
    r=P.R.r; t=w.t; N=P.NB
    if len(w.rows)!=r: raise Refuse('Sshape')
    P.need('polKey',w.avk==P.pol(t,w.root,w.hv)); k=(j*r)%N if wide else 0
    if wide:
        P.need('ringRoom',t<=(r*w.hi)%N); P.need('prevBound',not(0<j and k<t) or w.bP<place(w.rows[0].path))
    for i,x in enumerate(w.rows):
        under(P,'inTree',x,w.root)
        if i and (k+i)%N<t: P.need('rowSort',place(w.rows[i-1].path)<place(x.path))
    if (k+r)%N<t: P.need('rowBound',wide and place(w.rows[-1].path)<=w.b)
def S(P,f,j,w):
    m=Score(P,f,j,w); wide=P.R.au=='spread' and w.t>P.R.r
    if wide:
        P.need('ownBlind',w.ga==P.rng(P.sq(w.z,j,w.b),w.lo,w.hi))
        P.need('prevBlind',f.As[j-1]==P.H('cell',P.rk(P.rng(P.sq(w.zP,((j if j else w.hi)-1)%P.NB,w.bP),w.lo,w.hi),[P.ak(w.get('avkP',w.avk) if 'prevAvk' in P.off else w.avk,w.beP)]+w.aksP),w.restP))
    ring(P,j,w,wide)
    for x in w.rows: P.need('S3',P.ver(x.key,m))
def okstep(P,kid,need,mask,msg,w,rows):
    "start (kid None) or next step: rows = (row, message signed)"
    if kid is None: P.need('okT',w.t>=1); need,mask=(w.t if 'okStart' not in P.off else need),0
    else: known(P,'okKid',P.it(kid,0)); P.need('okOpen',kid==P.okw(need,mask,msg,w.avk))
    if kid is None or rows: P.need('polKey',w.avk==P.pol(w.t,w.root,w.hv))
    for x,m in rows:
        under(P,'inTree',x,w.root); P.need('S3',P.ver(x.key,m)); P.need('okMsg',m==msg); P.need('okNeed',need>=1); p=place(x.path); P.need('okMask',not mask>>p&1); need=(need-1)%P.NB; mask|=1<<p
    y=P.okw(need,mask,msg,w.avk); put(P,P.it(y,0)); return y,need,mask
def rlS(P,f,j,w,ok,need,mask,msg,avk):
    known(P,'okKid',P.it(ok,0)); P.need('okOpen',ok==P.okw(need,mask,msg,avk)); m=Score(P,f,j,w); P.need('rlZero',need==0); P.need('rlAvk',avk==w.avk); P.need('rlMsg',msg==m); put(P,P.it(P.fS(f,j),0))
def tok(P,x,m): return 'S3' in P.off or x.tk not in P.htk or (P.uk(x.get('a',0),x.tk),P.u('i_lb_f',m)) in P.rowlog
def link(P,A,w,cc,o):
    if w is None or len(w.bes)!=P.C or len(w.rows)>P.R.r: raise Refuse('Sshape')
    ot,m,c=o; P.need('Lcc',cc==P.ccw(*o)); P.need('uRng',(w.lo,w.hi)==(0,c)); P.need('S1',A==P.H('cell',P.rk(P.rng(w.ze,w.lo,w.hi),[P.ak(w.avk,b) for b in w.bes]),w.rest)); P.need('polKey',w.avk==P.pol(w.t,w.root,w.hv))
    P.need('uCnt',len(w.rows)>=w.t); P.need('uT',len(w.rows)>=1); P.need('uDist',len({place(x.path) for x in w.rows})==len(w.rows)); P.need('uOne',sum(bool(x.get('lk')) for x in w.rows)<=1)
    for x in w.rows:
        under(P,'inTree',x,w.root)
        if x.get('lk'): P.need('uKey',P.uk(x.get('a',0),x.tk)==ot)
        else: P.need('tokIn',tok(P,x,m))
    put(P,P.it(P.DL(A,cc),0))
def re(P,m,ot,x): P.need('Rcc',ot==P.uk(x.a,x.tk)); P.need('tokOut',tok(P,x,m)); put(P,P.it(P.DR(m,ot),0))
# ---- steps of strangers, on objects (word, anchor)
def join(P,o1,o2,a,tag='sn'):
    for o in(o1,o2):
        if o[0]==0 and tag=='ls' and o is o1: continue
        known(P,'kid',P.it(*o)); P.need('mgAn',o[1] in(0,a))
    y=(P.sn if tag=='sn' else P.ls)(o1[0],o2[0]); put(P,P.it(y,a)); return (y,a)
def lift(P,o,a,lw): known(P,'kid',P.it(*o)); P.need('liftLow',lift1(P,a,lw)==o[1]); put(P,P.it(o[0],a)); return (o[0],a)
def pick(P,o,x,y,side,tag):
    known(P,'kid',P.it(*o)); P.need('pickTag',tag in('sn','ls')); P.need('pickOpen',o[0]==(P.ls(x,y) if tag=='ls' else P.H(tag,x,y))); v=(x,y)[side]; put(P,P.it(v,o[1])); return (v,o[1])
def lvs(P,f):
    o=[]
    for j in range(len(f.As)):
        if 'N5V' not in P.off: o.append(('v',P.D(f,j)))
        if 'N5S' not in P.off: o.append(('s',P.DL(f.As[j],P.cc(f)) if P.R.eo else P.fS(f,j)))
    return o
def full(P,l,J):
    while len(l)>1: l=[J(l[i],l[i+1]) if i+1<len(l) else l[i] for i in range(0,len(l),2)]
    return l[0] if l else None
def words(P,fs):
    o=[]
    for f in fs:
        o.append(full(P,[x[1] for x in lvs(P,f)],P.sn) or 1)
        if P.R.eo and 'paid' not in P.off and 'N5S' not in P.off and f.As: o.append(P.DR(P.fS(f,0),f.get('ot',0)))
    return o
def root(P,fs,a):
    ws=words(P,fs); y=0
    if len(ws)==1 and not P.R.eo: return P.it(ws[0],a)
    for x in ws: y=P.ls(y,x)
    return P.it(y,a)
def leafs(P,f,an):
    "proves and records the items of a form"
    for j in range(len(f.As)):
        if 'N5V' not in P.off: V(P,an,f,j,f.VW[j] if j<len(f.VW) else None); put(P,P.it(P.D(f,j),an)); P.ext[P.D(f,j)]=(f.VW[j],P.C)
        if 'N5S' in P.off: continue
        w=f.SW[j] if j<len(f.SW) else None
        if P.R.eo:
            link(P,f.As[j],w,P.cc(f),w and w.get('o') or (f.get('ot',0),P.fS(f,0),len(f.As)))
            if 'paid' not in P.off and not j: re(P,P.fS(f,0),f.get('ot',0),f.get('tw') or Rec(a=0,tk=0))
        elif P.R.au=='cycle':
            if w is None: raise Refuse('Sshape')
            g=w.get('g',w); m=g.get('msg') or P.msg(P.tx(f),w.lo,w.hi); y=okstep(P,None,g.get('need',g.t),0,m,g,[(x,x.get('m',m)) for x in g.rows[:1]])
            for x in g.rows[1:]: y=okstep(P,y[0],y[1],0 if g.get('wipe') else y[2],m,g,[(x,x.get('m',m))])
            rlS(P,f,j,w,y[0],g.get('need2',y[1]),y[2],g.get('msg2',m),g.get('avk2',g.avk))
        else: S(P,f,j,w); put(P,P.it(P.fS(f,j),0))
def seal(P,ls,table,src):
    if len(src)!=len(ls): raise Refuse('Nshape')
    for (k,x),a in zip(ls,src): P.need('sealTab',k=='s' or a in table); known(P,'kid',P.it(x,a if k=='v' else 0))
    put(P,('seal',tuple(ls),tuple(table)))
class Chain(M0.Chain):
    def __init__(s,P): M0.Chain.__init__(s,P); s.anc=[(P.an(0,0,0,0),0,0,0)]; s.recs=[]; s.mints=[]
    def exp(s,e): return (e+2)*s.P.E-1
    def op(s,l): return (s.P.ep(l),)+s.anc[l][1:]
    def sides(s,l):
        P=s.P; x=P.ep(l); return [[s.anc[i][0] for i in range(l) if P.ep(i)==y] for y in(x-1,x)]
    def lw(s,lo,l):
        P=s.P; S_=s.sides(l); k=int(P.ep(lo)==P.ep(l)); a=s.anc[lo][0]
        return Rec(low=a,op=s.op(l),path=P.pth('span',P.ds,S_[k],S_[k].index(a))+[(k,P.T('span',P.ds,S_[1-k]))])
    def hops(s,lo,l):
        o=[]
        while l>lo:
            n=lo if s.P.ep(lo)>=s.P.ep(l)-1 else min(i for i in range(l) if s.P.ep(i)==s.P.ep(l)-1); o.append((n,l)); l=n
        return o
    def table(s,fs,l):
        P=s.P; h=len(s); x=max(min(f.e for f in fs),P.ep(l)-1); return [s.anc[i][0] for i in range(l+1) if P.ep(i)>=x and h<=s.exp(P.ep(i))]
    def close(s,fs,l=None,R=None,lv=True):
        P=s.P; P.use(R or P.at(len(s))); fs=sorted(fs,key=P.tx); l=max(f.l for f in fs) if l is None else l
        if any(not 0<=f.l<=len(s) for f in fs): raise Refuse('N2known')
        ans=[f.an if 'an' in f and 'N2known' in P.off else s.anc[f.l][0] for f in fs]; a=ans[0] if 'an' in fs[0] and 'N2known' in P.off else s.anc[l][0]
        for f,an in zip(fs,ans):
            N1(P,f)
            if lv: leafs(P,f,an)
        if not P.R.cyc:
            seal(P,[x for f in fs for x in lvs(P,f)],[a] if a!=s.anc[l][0] or 'N2known' in P.off or 'N2age' in P.off or 'N2idx' in P.off else s.table(fs,l),[an for f,an in zip(fs,ans) for x in lvs(P,f)])
        else:
            ob=[]
            for f,an in zip(fs,ans):
                o=full(P,[(x,an if k=='v' else 0) for k,x in lvs(P,f)],lambda p,q:join(P,p,q,an)) or (1,0)
                if o==(1,0): put(P,P.it(1,0))
                if o[1]==0: o=pick(P,join(P,o,o,an),o[0],o[0],0,'sn')
                for n,m in reversed(s.hops(f.l,l)): o=lift(P,o,s.anc[m][0],s.lw(n,m))
                ob.append(o); ob+=[(x,0) for x in words(P,[f])[1:]]
            if len(ob)>1 or P.R.eo:
                y=(0,a)
                for o in ob: y=join(P,y,o,a,'ls')
        return Rec(fs=fs,l=l,a=a)
    def apply(s,b,mints=(),stamps=None,compact=None):
        P=s.P; h=len(s); y=h//P.E; R=P.use(P.at(h)); F={k:set(v) for k,v in s.F.items()}; ids=set(s.ids); pool=s.pool
        st=stamps if stamps is not None else [s.close([f]) for f in sorted(b,key=P.tx)]; P.use(R); b=[f for x in st for f in x.fs]; lv=leaves(b)+[P.mint(m) for m in mints]
        if not all(x.fs for x in st): raise Refuse('Nshape')
        P.need('mintv',all(0<=m[2]<=P.M for m in mints)); P.need('height',h+1<2**P.dd); P.need('room',len(lv if 'roomM' not in P.off else leaves(b))<=P.nu)
        if compact is None: tx=[[P.tx(f) for f in x.fs] for x in st]; P.need('sorted',all(t==sorted(set(t)) for t in tx+[[t[0] for t in tx]])); P.need('stampCap',len(st)<=R.nst and all(sum(len(f.As) for f in x.fs)<=R.cap for x in st))
        for x in st:
            loose='N2known' in P.off
            if not loose and not(0<=x.l<=h and (h<=s.exp(P.ep(x.l)) or 'N2age' in P.off)): raise Refuse('N2known')
            a=x.a if loose else s.anc[x.l][0]
            for f in x.fs:
                N1(P,f); P.need('branch',f.br==R.br); P.need('expiry',f.exp==0 or h<=f.exp); P.need('N2age',y-1<=f.e); P.need('N2idx',f.e<=P.ep(x.l))
                if compact is not None: P.need('cutEp',P.ep(x.l)==f.e)
                ws=[u for p in f.pairs for u in p]+[f.cmx]; P.need('N3',len(set(ws))==len(ws))
                for t0,t1 in f.pairs:
                    held=lambda k:F.get(k,()) if k>=y-1 else ()
                    P.need('N4p0',t0 not in held(f.e)); P.need('N4p1',t1 not in held(f.e+1))
                    if 'N4file' not in P.off and y in(f.e,f.e+1): F.setdefault(y,set()).add(t0 if y==f.e else t1)
                P.need('N6',f.id==0 or f.id not in ids); P.need('laneSig',f.id not in P.lown or (f.id,P.tx(f)) in P.lsig); ids.add(f.id); pool-=f.vb+f.fee
            if compact is not None: compact.append((x,[u for f in x.fs for u in lvs(P,f)]))
            elif R.cyc: known(P,'N5',root(P,x.fs,a))
            else: known(P,'N5',('seal',tuple(u for f in x.fs for u in lvs(P,f)),tuple([a] if loose or 'N2age' in P.off or 'N2idx' in P.off else s.table(x.fs,x.l))))
        for m in mints: P.need('mintid',('m',m[0]) not in ids); ids.add(('m',m[0])); pool+=m[2]
        ex=lambda f:f.cp(C=R.C,VW=[P.ext.get(P.D(f,j),(f.VW[j] if j<len(f.VW) else None,0))[0] for j in range(len(f.As))])
        c=Chain.__new__(Chain); c.P=P; c.blocks=s.blocks+[[ex(f) for f in b]]; c.lv=s.lv+[lv]; c.roots=s.roots+[P.T('nd',P.d,lv)]; c.mints=s.mints+[list(mints)]
        c.F=F; c.ids=ids; c.pool=pool; e=P.ep(h+1); c.recs=list(s.recs); c.anc=s.anc
        while len(c.recs)<e: g=len(c.recs); pv=c.recs[-1][0] if g else 0; rt=P.T('hn',P.d,P.file(F.get(g,()))); c.recs.append((P.rec(pv,g,g,rt),pv,rt))
        rt,hist=P.T('nd',P.dd,c.roots),(c.recs[e-1][0] if e else 0); sp=P.H('span',*[P.T('span',P.ds,u) for u in c.sides(h+1)]); c.anc=s.anc+[(P.an(e,rt,hist,sp),rt,hist,sp)]
        return c
    def gapread(s,f,e,k):
        P=s.P; g=P.gaps(s.F.get(f,())); return Rec(a=g[k][0],b=g[k][1],path=P.pth('hn',P.d,P.file(s.F.get(f,())),k),prev=s.recs[f][1],f=f,lo=f,root=s.recs[f][2])
    def read(s,q,f,e): return M0.Chain.read(s,q,f,e) if f<len(s.recs) else None
