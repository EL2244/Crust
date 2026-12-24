# light wallet: the sender and reader rules of payment_wallet joined with history asks, lagging tables, a second server and a clock cap
from payment_wallet import *
from payment_wallet import Wallet as PaymentWallet
DEF.update(anctab=1,bar=1,cap=8,capon=1,clearask=1,close=0,cutlow=2,day=4,echo=2,elas=1,guard=1,heldchk=1,hist=0,lagT=2,late=1,mark=1,nopick=1,ownonly=1,ownplace=1,
  pflag=1,seenmark=1,sheld=1,stretch=1,tight=1,twoW=1,vanc=1,vread=1,waitopen=1,wmark=3,zagree=1)
DEF.update(eval(os.environ.get('SET','{}')))
setR()
ASK={}; ASKT={}; THIRD=[0]
cls8=lambda n:8<<lg(n,8)
class Wallet(PaymentWallet):
    def __init__(s,*a,**k):
        PaymentWallet.__init__(s,*a,**k); s.head=s.tip; s.z=None; s.us=set(); s.asked=set(); s.marks={}; s.omark=set(); s.rows={}; s.asks=[]; s.echoq={}; s.echoed=set(); s.str={}; s.chk=set(); s.postn=set(); s.req=set()
        s.w=(0,8); s.ns=0; s.dayl=0; s.need=set(); s.why=None; s.c=dict(main=0,echo=0,late=0,tpass=0,lean=0,replay=0,stretch=0,hit=0,word=0,refused=0,short=0,flap=0,unspend=0); s.force=0; s.okset=set(); s.tp=set(); s.nb={}
    def agr(s): return s.ag
    def agr_(s):
        t=TRUE[0]
        if t is None: return s.head.l
        l=min(s.head.l,t.l)
        while t.path[l].id!=s.head.path[l].id: l-=1
        return l
    def anc(s): return s.head.path[max(min(s.head.l-R.b,s.ag,s.tip.l if R.anctab else 1<<30),0)]
    wm=(None,0); ag=0; refused=0
    def rec(s,f): return s.head.path[(f+1)*P.E].id if (f+1)*P.E<=min(s.ag,s.head.l) else 0
    def ok(s,c): return c in s.rows and s.rows[c][0]==s.rec(c[1])
    def held(s):
        fi={n for p in s.plans if not p.get('old') for n in p['plan'].ins}
        return [(n,(b.l-1)//P.E) for c,(n,b,K) in s.notes.items() if ((n.v>10 and (c in s.chk or not R.heldchk)) or n in fi or (R.sheld and c in s.str)) and not (c in s.gone and s.gone[c][0].l<=s.ag-P.fin)]
    def free(s,n,b0,top): return [f for f in range(b0,top) if (n.mk,f) not in s.asked and (n.mk,f) not in s.marks]
    def send(s,srv,f,ns,w,kind,log):
        a=dict(f=f,ns=ns,w=w,kind=kind,rec=None); s.asks.append(a); s.c[kind]+=1
        for n in ns: s.asked.add((n.mk,f)); ASK.setdefault(n.nf(f),s.name); ASKT.setdefault(n.nf(f),THIRD[0])
        s.reply(srv,a,log)
    def reply(s,srv,a,log):
        log.append((a['kind'],a['f'],a['w']))
        if getattr(srv,'refuse',0) or xl(s.ag)<=a['f']: s.c['refused']+=1; return
        a['rec']=s.rec(a['f'])
        for n in a['ns']: s.put(n,a['f'])
    def put(s,n,f,pas=0):
        h=n.nf(f) in s.head.T.get(f,()); s.rows[(n.mk,f)]=(s.rec(f),h)
        if h and n.cm not in s.gone and n.cm in s.notes: s.c['hit']+=1; s.want|=not pas; s.aud=s.tip.path[min(s.aud.l,f*P.E)]; s.base=min(s.base,f*P.E)
    def owed(s,f): return [n for (mk,g),n in s.marks.items() if g==f and not s.ok((mk,g)) and not (n.cm in s.gone and s.gone[n.cm][0].l<=s.ag-P.fin) and (n.cm not in s.notes or (s.notes[n.cm][1].l-1)//P.E<=f)]
    def ppass(s,srv,f,kind,log):
        o=s.owed(f); log.append((kind,f,4<<lg(len(o),4) if R.elas else 4 if len(o)<=4 else 8)); s.c[kind]+=1
        if not getattr(srv,'refuse',0) and xl(s.ag)>f:
            s.tp.discard(f)
            for n in (o if R.elas else o[:8]): s.put(n,f,1)
        elif kind=='tpass': s.tp.add(f)
    def opn(s,kinds): return [a for a in s.asks if a['kind'] in kinds and a['rec']!=s.rec(a['f'])]
    def sync(s,srv,view,free=False,extra=False):
        s.ownses=extra and R.ownonly; r=s.sync_(srv,view,free); s.ownses=0; return r
    def sync_(s,srv,view,free):
        if s.tok: s.restore(srv,view); return True
        if R.capon and CLOCK[0] and view.l>CLOCK[0]+R.cap: return False
        if not R.belief and (view.l<s.head.l or (view.l==s.head.l and view.id!=s.head.id)): return False
        lag=getattr(srv,'lag',R.lagT); s.head=view; s.ag=s.agr_(); tv=view.path[max(view.l-lag,min(view.l,2))]
        low=tv.l<s.tip.l and view.has(s.tip); n0={n.cm for n,b,K in s.live()}; g0=set(s.gone)
        if low:
            s.c['short']+=1
            if not R.cutlow or free: tv=s.tip
            elif R.cutlow==2 or s.tip.l-tv.l>P.fin: srv.log.append((s.name,'short',(),view.l,0)); return True   # unanswered
        k=R.belief; R.belief=1; PaymentWallet.sync(s,srv,tv,free); R.belief=k
        if low: s.c['flap']+=sum(c not in s.notes for c in n0); s.c['unspend']+=sum(c not in s.gone and c in s.notes for c in g0)
        if not free: s.hist(srv)
        return True
    def audit(s,srv,view,why='clock'):
        if view.id==s.head.id:
            w=s.wipe; PaymentWallet.audit(s,srv,s.tip,why)
            if s.wipe is not w: t=sorted([s.head.l,TRUE[0].l,THIRD[0]])[1] if TRUE[0] else s.head.l; s.wipe=(t,xl(t+P.fin))+s.wipe[2:]   # median of three lengths
    lost=0
    def restore(s,srv,view): s.lost=1; s.head=view; s.ag=s.agr_(); c=PaymentWallet.restore(s,srv,view); s.hist(srv); return c
    def hist(s,srv):
        s.refused=getattr(srv,'refuse',0); log=[]; hi=s.tip.l; s.ns+=not s.ownses; lo_=s.pv[0]
        for n,b,K in s.live():   # checked, or a stretch off the table
            if n.v<=10: continue
            ys=range(max(b.l-1,s.base)//P.E,(hi-1)//P.E+1); hs=[(y,s.h.get(('w',n.nf(y)[:7]),max(b.l,y*P.E,s.base))) for y in ys if (n.cm not in s.chk or y>=s.closed)]
            off_=[y for y,h in hs if h<min(hi,(y+1)*P.E) and h<min(lo_,hi-R.TR)]
            if off_ and R.stretch:
                s.str[n.cm]=max(off_); s.c['stretch']+=1
                for y in off_: s.h[('w',n.nf(y)[:7])]=min(lo_,(y+1)*P.E)
                for f in s.free(n,(b.l-1)//P.E,max(off_)+2): s.marks[(n.mk,f)]=n; s.need.add(f)
            elif all(h>=min(hi,(y+1)*P.E) for y,h in hs): s.chk.add(n.cm)
        s.cursor()
        if R.seenmark:
            for c,(b,t) in s.gone.items():
                if c in s.notes and t in s.own:
                    n=s.notes[c][0]
                    for f in (s.own[t][0].e,s.own[t][0].e+1):
                        if (n.mk,f) not in s.asked: s.marks.setdefault((n.mk,f),n)
        al=s.anc().l; u=xl(al); s.us.add(u); H_=s.held()
        if R.wmark and s.wipe and s.lost:
            if s.wm[0] is None: s.wm=(s.wipe,u)
            for n,b in H_:
                if s.notes[n.cm][1].l<=s.wm[0][0]+P.fin:
                    for f in s.free(n,max(b,s.wm[1]-1),s.wm[1]+1+R.wmark): s.marks[(n.mk,f)]=n; s.need.add(f)
        v=xl(al if R.zagree else s.head.l-R.b)
        if R.vread and hi<(al if R.vanc else s.head.l): v=min(v,(hi-1)//P.E-1)
        if s.z is None: s.z=min([b for n,b in H_]+[max(v,0)])//4*4; seed=True
        else: seed=False
        for a in s.opn(('main','echo','late')): s.c['replay']+=1; s.reply(srv,a,log)
        for f in list(s.tp): s.ppass(srv,f,'tpass',log)
        for f in range(s.z,v):
            w=cls8(sum(b<f//4*4+4 for n,b in H_)); w=max(w,s.w[1]) if s.w[0]==f//4 else w; s.w=(f//4,w)
            s.send(srv,f,[n for n,b in H_ if f in s.free(n,b,f+1)],w,'main',log)
            if seed: s.echoed.add(f)
            else: s.echoq[f]=s.ns+R.echo+bool(s.ownses)
            if R.tight and {f,f-1,f-2}&s.us: s.ppass(srv,f,'tpass',log)
        s.z=max(s.z,v); m=min(s.z,v)
        if getattr(srv,'refuse',0): s.ns-=not s.ownses
        for f,t in list(s.echoq.items()):
            if t<=s.ns and f<m and not s.ownses: del s.echoq[f]; s.echoed.add(f); c_=[n for n,b in H_ if f in s.free(n,b,f+1)]; s.send(srv,f,c_,cls8(len(c_)),'echo',log)
        if R.late and not s.ownses and s.head.l//R.day>s.dayl:
            s.dayl=s.head.l//R.day; L_=[(n,b) for n,b in H_ if any(f not in s.echoq for f in s.free(n,b,m))]
            if L_:
                for f in range(min(s.free(n,b,m)[0] for n,b in L_)//4*4,m): s.send(srv,f,[n for n,b in L_ if f in s.free(n,b,m)],cls8(len(L_)),'late',log)
        tops={}
        for (mk,g),n in s.marks.items(): tops[mk]=max(tops.get(mk,0),g)
        for f in range(0,m):
            o=s.owed(f)
            if o and (f in s.need or any(tops[n.mk]<s.z for n in o)): s.ppass(srv,f,'lean',log)
        s.need={f for f in s.need if f>=m or s.owed(f)}
        if not s.ownses: s.okset|={n.cm for n,b,K in s.live() if (b.l-1)//P.E not in s.echoq and s.clean0(n,(b.l-1)//P.E)}
        srv.log.append((s.name,'hist',tuple(log),s.head.l,0))
    def rowsok(s,n,b0,e,a=None):
        miss=[f for f in range(b0,e) if not s.ok((n.mk,f))]
        for f in miss:
            if s.force and xl(s.ag)>f and not s.refused: s.asked.add((n.mk,f)); ASK.setdefault(n.nf(f),s.name); WORD.add(n.mk); s.put(n,f)   # the word: a clear ask
            elif (n.mk,f) in s.marks: s.need.add(f)
        return all(s.ok((n.mk,f)) and not s.rows[(n.mk,f)][1] for f in range(b0,e))
    def absent(s,n,b,top,a=None): return s.rowsok(n,(b.l-1)//P.E,top) and not s.opn(('main','echo')) and not s.tp
    def settled(s,p): return s.agr()-s.own[p['plan'].txid][1].l>=P.fin
    def stale(s,hi): return min(hi-R.TR,s.pv[0])
    def flag(s,n,b): return R.pflag and (n.cm not in s.chk or (n.cm in s.str and not s.rowsok(n,(b.l-1)//P.E,s.str[n.cm]+2)))
    def flagged(s,cms,b,c):
        for c_ in cms:
            s.str[c_]=c//P.E-1
            for f_ in range((b.l-1)//P.E,c//P.E+2): s.marks[(s.notes[c_][0].mk,f_)]=s.notes[c_][0]; s.need.add(f_)
    def readspent(s,n,K): s.postn.add(n.cm); return R.hist
    def clean(s,n,b0): return s.clean0(n,b0) and (not R.bar or n.cm in s.okset or n.cm in s.req or not s.notes[n.cm][2])
    def clean0(s,n,b0): return n.cm in s.req or n.v<=10 or not (s.free(n,b0,s.z or 0) or any((n.mk,f) in s.marks and not s.ok((n.mk,f)) for f in range(b0,s.z or 0)) or any(n in a['ns'] for a in s.opn(('late',))) or (n.cm in s.postn and not s.rowsok(n,b0,min(xl(s.anc().l),s.base//P.E+1))))
    def usable(s,n,b):
        e=xl(s.anc().l); b0=(b.l-1)//P.E; z=s.z or 0
        if n.v<=10 and b0<e and n.cm not in s.req: return False      # old dust: on a word only
        if R.guard and not s.force and any((n.mk,f) not in s.omark for f in range(e,min(z,e+3))): s.why='guard'; return False
        if R.nopick and not s.force and not s.clean(n,b0): s.why='late'; return False
        if b0<e:
            if not s.force and (z<e or (R.waitopen and (s.tp or s.opn(('main','echo'))))): s.why='z'; return False
            if not s.rowsok(n,b0,e): s.why='rows'; return False
        return True
    def shown_bal(s): return [n for n in PaymentWallet.shown_bal(s) if n.cm in s.chk and s.clean(n,(s.notes[n.cm][1].l-1)//P.E) and n.cm not in s.postn]
    def pay(s,debt,ad,v,rng,**k):
        s.why=None; r=PaymentWallet.pay(s,debt,ad,v,rng,**k)
        if isinstance(r,str) and r!='paid' and s.why and r[5:] in ('funds','M','W','funds-loan','M-loan','W-loan'):
            t0=s.nb.setdefault(debt,s.head.l)
            if R.clearask and ad and s.head.l-t0>=R.day and r[5]!='W':
                s.force=1; r2=PaymentWallet.pay(s,debt,ad,v,rng,**k); s.force=0
                if isinstance(r2,dict): s.c['word']+=1; r2['word']=1; WORD.update(n.mk for n in r2['plan'].ins); s.nb.pop(debt); return r2
            return 'wait:sync-'+s.why
        return r
    def build(s,*a,**k):
        p=PaymentWallet.build(s,*a,**k)
        for n in p['plan'].ins:
            s.req.add(n.cm)
            for f in range(p['x'],p['x']+3):
                if R.mark: s.marks[(n.mk,f)]=n; s.omark.add((n.mk,f))
        return p
    def form(s,p,fee):
        a=s.anc(); e=p['x'] if (xl(a.l)==p['x']+1 and s.head.l<end(p['x'])) else xl(a.l)
        if not p['stop'] and not all(n.cm in s.notes and s.rowsok(n,(s.notes[n.cm][1].l-1)//P.E,e) for n in p['plan'].ins): return None
        if R.waitopen and not p.get('word') and (s.tp or s.opn(('main','echo'))) and any(n.cm in s.notes and (s.notes[n.cm][1].l-1)//P.E<e for n in p['plan'].ins): return None
        return PaymentWallet.form(s,p,fee)
WORD=set()
# flag -> fault modes in which the random runs flip it
CONTROLS=dict(guard='net',heldchk='unnoticed',mark='intact',sheld='netlie',stretch='intact',vread='net unnoticed',waitopen='net',wmark='loss')
