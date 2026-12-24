# the coupling invariant, asserted after every move (after one Seal in ten): both worlds write one abstract state
import privacy,privacy_unsound,privacy_marks,privacy_objects,privacy_parts
from privacy import *
def part(L):
    d={}; return tuple(d.setdefault(x,len(d)) for x in L)
FS=range(FMAX+1)
def zstr(z):      # strings in bytes that Z posted or handed in
    F=[f for t in z.tips[1:] for _,f,_ in t.blk.forms]+z.tk
    return [y for f in F for y in f.nf0+(f.nf1 or ())],[l.a[0] for t in z.tips[1:] if t.rs[-1]!=t.rs[-2] for l in t.rs[-1].a[2]]+[c for f in z.tk for c in f.cm],[f.a for f in F]
def stR(s,z):
    c=s.__dict__.setdefault('cc',{}); cr=[]
    for t in z.tips:
        if id(t) not in c: c[id(t)]=[(A,s.pos(t,x.pos),x) for A in s.acc for x in s.scan(A,t,list(PARS))]
        cr.append((sorted((p,s.nid.get(o_cm(x.o)),s.lab.get((A.id,)+x.inp[:3]),x.o.v,x.text,x.live,x.sure) for A,p,x in c[id(t)]),sorted((i,f,g) for i,n in enumerate(s.notes) for f in FS for g,v in t.files.items() if name(o_y(n[2],f)) in v)))
    H_=[h for h in s.h if isinstance(h,CO)]; ud=lambda h,t,top: (('N',t.ty[1]),S_(t),top and udep(h,t),tuple(x.ch and ud(h,x.ch,0) for x in t.slots)) if isinstance(t,Node) else ([k for k,_,_ in h.o.forms].index(t[1]),t[2],clist(cts(h)[t[1:]]))
    n,m,a=zstr(z); P=s.pll; ps=True
    for h in H_[-2:]:      # held objects pass on their stored x
        nt,it=items(h.o); cc=cts(h); r=[x for x in s.g.rules if x.name is h.o.forms[0][1].br][0]; OFF.add('V7.q1')
        try: [walk(r,x,cc,{},1,collections.Counter()) for x in nt]; ps&=all(itemok(i[0],u,v) for i,u,v in zip(it,*resolve(h.o,cc,nt,it))) and all(set.__contains__(w.ground,x.rc) for x in cc.values())
        except Bad: ps=False
        OFF.discard('V7.q1')
    return dict(I1=(ps,len(s.adl),len(P),len({p['ck'] for p in P}),len(s.notes),len(s.h)),I2=cr,I3=part([s.List(i,f,0) for i in range(len(s.notes)) for f in FS]+[s.Dname(i,J,tr,f) for i,p in enumerate(P) for J in range(p['q'].n) for tr in (0,1) for f in FS]+[y for h in H_ for _,f,_ in h.o.forms for y in f.nf0+(f.nf1 or ())]+n),
        I4=part([o_cm(x[2]) for x in s.notes]+m+[c for p in P for c in p['P'].f.cm[1:]]),I5=part(a+[p['P'].f.a for p in P]),I6=([tuple(ud(h,t,1) for t in h.o.tops) for h in H_],part([k for h in H_ for k,_,_ in h.o.forms]),part([h.xs[k][2:5] for h in H_ for k,_,_ in h.o.forms])),
        N=[[(nname(x),q1(x)) for x in nodesof(h.o)] for h in H_],D=[(i,[d for _,_,st in h.o.forms for k,d in st if k[0]=='s']) for i,h in enumerate(s.h) if isinstance(h,CO)])
def stI(s,z):
    cr=[]
    for t in z.tips: cr.append((sorted(x[:6]+x[7:] for A in s.acc for x in s.Scan(A,t,'b0')),sorted((i,e,e) for i,e in s.ts[id(t)][0].items())))
    H_=[h for h in s.h if h]; ud=lambda h,t,top: (t.lst,t.S,top and t.dep,tuple(x and ud(h,x,0) for x in t.sl)) if isinstance(t,SN) else (list(h.forms).index(t[1]),t[2],t[3])
    n,m,a=zstr(z); P=s.pll; Y=[s.op('plan',i) for i in range(len(P))]; N=[]
    def tau(k): return (k[1],k[2],k[4][0],tuple(tau(c) if c and c[0]!='c' else c for c in k[4][1]))
    for h in H_: v=[]; [fbelow(t,v) for t in h.tops]; N.append(None if h.tk else [(k,tau(k)) for k in v])
    return dict(I1=({s.inv[d.sa][1] for d in s.sim.pay}=={i for i,d in enumerate(s.adl) if d['kind']=='a' and d['mk']['sa'] and s.sy.get(('lb',i)) in s.told},len(s.adl),len(P),len(P),len(s.notes),len(s.h)),I2=cr,I3=part([s.List(i,f,0) for i in range(len(s.notes)) for f in FS]+[s.Dname(i,J,tr,f) for i,p in enumerate(P) for J in range(p['I'].n) for tr in (0,1) for f in FS]+[y for h in H_ for f,_,_ in h.forms.values() for y in f.nf0+(f.nf1 or ())]+n),
        I4=part([x['cm'] for x in s.notes]+m+[s.fo.get((Y[i],J),[(i,J)])[0] for i,p in enumerate(P) for J in range(1,p['I'].n)]),I5=part(a+[s.sim.P[y][0].a if y in s.sim.P else y for y in Y]),I6=([tuple(ud(h,t,1) for t in h.tops) for h in H_],part([k for h in H_ for k in h.forms]),part([v[1] for h in H_ for v in h.forms.values()])),
        N=N,D={h for h,(k,L,_) in enumerate(s.mv) if k=='rel' and L['rel'] not in s.stub.values()})
class Log(set):
    def __contains__(s,x): s.rd and s.seen.add(x[4]); return set.__contains__(s,x)
def mk(B):
    class Zi(B):
        def do(s,k,*a):
            if not isinstance(w.ground,Log): w.ground=Log(w.ground); w.ground.seen=set(); s.S=[]; s.tk=[]
            w.ground.rd=k in ('Take','Post'); y=B.do(s,k,*a); w.ground.rd=True
            if k=='Take' and y is not None: s.tk+=[f for _,f,_ in a[0].forms]
            if k=='Post' and y: s.tips.append(y)
            if k!='Seal' or s.R2.random()<.1: s.S.append((len(s.V),k,(stR if isinstance(s.W,Real) else stI)(s.W,s),set(w.ground.seen)))
            if k=='Post' and y: s.tips.pop()
            return y
    return Zi
ZS=[(mk(privacy_objects.ZObjects.__mro__[1]),Ideal),(mk(privacy_objects.ZObjects),Ideal),(mk(privacy_parts.ZParts),Ideal),(mk(privacy_unsound.ZUnsound),privacy_unsound.IUnsound),(mk(privacy_marks.ZMarks),Ideal)]; GD=[]
def play(seed):
    OFF.add('A.depkey'); OPT['sl']=1; PT.clear(); o=Res(); o.win=set(); o.why=''; C,I_=ZS[seed%5]; err=None
    if seed%5==4:
        if not GD: GD.extend(x for x in range(2**19) if privacy_marks.good(x))
        seed=GD[hc(seed)%len(GD)]
    C.R2=random.Random(1); b=C(seed,I_)
    try: b.run(60)
    except Halt as e: err=str(e)
    k=len(b.V); pb=[pattern(b.V[:j]) for j in (k//3,2*k//3,k)]; C.R2=random.Random(1); a=C(seed,Real)
    try: a.run(60)
    except Exception: pass
    if err not in (None,'game'): o.win.add(err)
    for x,y in zip(a.S,b.S):
        w.cnt['state']+=1; w.cnt['after '+x[1]]+=1
        for i in ('I1','I2','I3','I4','I5','I6'):
            if x[:2]!=y[:2] or x[2][i]!=y[2][i] or not x[2]['I1'][0]: o.win.add(i); o.why=x[:2]; return o
        n=[(u,v) for U,V in zip(x[2]['N'],y[2]['N']) if V for u,v in zip(U,V)]; w.cnt['nodes']+=len(n)
        if len({(u,v[0]) for u,v in n})>len({v[0] for u,v in n}) or len({(u[1],v[1]) for u,v in n})>len({u[1] for u,v in n}): o.win.add('nodes'); return o
        for h,D in x[2]['D']:
            if h in y[2]['D']:
                w.cnt['pending']+=1
                if set(D)&x[3]: o.win.add('pending'); return o
    if len(a.S)<len(b.S) or [pattern(a.V[:j]) for j in (k//3,2*k//3,k)]!=pb: o.win.add('view')
    return o
