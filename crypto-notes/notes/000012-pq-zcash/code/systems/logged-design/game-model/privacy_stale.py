# stale (no first digest of a simulated proof is derivable before its TELL) and locality (a fresh Sim on X alone writes the same bytes)
import privacy,privacy_objects,privacy_parts
from privacy import *
class IStale(Ideal):
    def Publish(s,a):
        y=Ideal.Publish(s,a); X_=set(); st=[a]
        while st:
            h=st.pop()
            if h not in X_: X_.add(h); st+=s.mv[h][2]
        sv=s.told; s.told=set(); f=Sim(s.xs,lambda *a:0)
        for h in sorted(X_):
            k,ar,_=s.mv[h]
            if k=='take': f.c[h]=s.sim.c[h]
            if k=='rel': s.T(ar)
            if k=='merge' and ar[5]: n=s.sim.c[h].o.tops[-1]; ar=ar[:5]+(lambda ms,rd,n=n:(n.D[0],n.last)[rd-1],ar[6])
            f.move(h,k,ar)
        s.told=sv; z=f.c[a]; w.cnt['local']+=1
        if (z.o if isinstance(z,CO) else z)!=y: raise Halt('not local')
        return y
class RStale(Real):
    def Release(s,pid,*a):
        y=Real.Release(s,pid,*a)
        if y is not None and a[-1]!='j':
            o=s.h[y].o if a[-1]=='c' else y; ds=[d for k,d in o.forms[0][2] if (k[0]=='s' and not s.Z.pl[pid][1]['open']) or (k[0]=='a' and (k[1] in s.pll[pid]['ap'] or not s.Z.pl[pid][1]['open']))]
            s.ds=getattr(s,'ds',[])+ds
        return y
def seen(v,S):
    st=[v]
    while st:
        y=st.pop()
        if isinstance(y,Tm): S.add(y)
        elif isinstance(y,CT): st+=parts(y)
def play(seed):
    OFF.add('A.depkey'); OPT['sl']=1; PT.clear(); o=Res(); o.win=set(); o.why=''; C=[privacy_objects.ZObjects.__mro__[1],privacy_objects.ZObjects,privacy_parts.ZParts][seed%3]; a=C(seed,RStale); a.W.Z=a; a.run(90); ds=set(getattr(a.W,'ds',[])); W_=a.W
    sec=list(W_.sd)+[F.vr for F in W_.F.values()]+[kz(W_.sd[k[0]],k[1]) for A in a.A for k in A.keys]+[x for i,p in enumerate(W_.pll) if not a.pl[i][1]['open'] for x in p['q'].th+(p['ck'],p['se'][0][2])]
    for k in sorted(a.R.sample(range(len(a.V)),3))+[len(a.V)]:
        S=set(); seen(a.V[:k],S); q=[d for d in ds if d not in S]; w.cnt['stale']+=len(q)
        if any(pattern(a.V[:k],q+sec)): o.win.add('stale')
    try: C(seed,IStale).run(90)
    except Halt as e: o.win.add(str(e))
    return o
