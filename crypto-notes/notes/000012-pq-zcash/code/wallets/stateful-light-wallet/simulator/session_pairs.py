# two-world comparison on joint_wallet: sessions before requests, reads below W, pure lenders, tips shown short
import collections
from pairs import *
_blk=S.blk
S.blk=lambda s,par,fs=():_blk(s,par,list(fs)+([W.advb(random.Random(par.id+bytes([len(fs)])),par,lambda p:[],lambda p:b'')] if par.l>0 else []))
HO=lambda s,ad,m,i=0,v=20,z=0:W.hostile(None,[0],s.tip,s.g,m=m,i=i,z=z,v=v,off=False,ad=ad)[0]
shape=lambda f:None if not f else (len(f.pairs),len(f.memo),f.memo[1])
def cred(B,c):
    if c not in B.notes: return False
    n,b,K=B.notes[c]; return B.clean(n,(b.l-1)//P.E) and (c in B.chk or c in B.str or (b.l-1)//P.E>=(B.z or 0))
def tick(s,n,B=None,cs=(),out=None,k=3):
    for _ in range(n):
        for _ in range(k): s.mine()
        s.sync()
        for c in cs:
            if cred(B,c): out.setdefault(c,s.tip.l)
def req(s,X,ad,**k): X.sync(s.srv,s.tip,extra=True); return s.pay(X,ad,**k)
def req_ack(ms,onclock,replace=0):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); a=A.issue(); x=B.issue(); s.mine([HO(s,x,0)]); tick(s,3)
        o={}; X=[B,C][w]
        if replace:
            s.mine(); req(s,X,a); fs=[HO(s,x,m) for m in ms]; cs=[f.pairs[0][0] for f in fs]; s.mine(fs); l=s.tip.l; s.mine(); s.mine(); s.sync(*[y for y in s.w if y is not X])
            for c_ in cs:
                if cred(B,c_): o.setdefault(c_,s.tip.l)
        else:
            fs=[HO(s,x,m) for m in ms]; cs=[f.pairs[0][0] for f in fs]; s.mine(fs); l=s.tip.l; s.mine(); s.mine(); req(s,X,a)
            for c_ in cs:
                if cred(B,c_) and not onclock: o.setdefault(c_,s.tip.l)
            tick(s,1,B,cs,o,1)
        tick(s,8,B,cs,o); return dict(ack=tuple(o.get(c_,0)-l for c_ in cs))
    return g
def re_anchor(ses):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(C,d,gap=P.fin+1); p,f=req(s,A,b); tick(s,1); s.mine(); s.mine(); req(s,[A,C][w],[c,d][w])
        if ses: s.sync(A)
        h=A.form(p,4); return dict(mempool=h and s.tip.l-h.anc.l)
    return g
def lostmarks(w,sd):
    s,A,B,C,b,c=base(sd); n=len([1 for x in B.live() if x[0].v>10]); x=B.issue(); y=[B,C][w].issue()
    for m in range(17-n): s.mine([HO(s,x,m)]); s.go(1)
    for m in range(8): s.mine([HO(s,y,m)]); s.go(1)
    s.go(2*P.E); B=s.wipe(1); s.go(P.E); k=len(s.srv.log); s.go(3*P.E); v=[z[1:] for z in s.srv.log[k:] if z[0]=='w1']
    return dict(late=v,passes=sum(1 for z in v if z[0]=='hist' for q in z[1] if q[0] in('lean','tpass')))
def hit_wiped(inf,wp=1):
    def g(w,sd):
        s,A,B,C,b,c=base(sd)
        if wp: B=s.wipe(1,go=0)
        if inf: B.wipe=(10**6,)+B.wipe[1:]; s.go(2*P.E)
        k=len(s.srv.log); s.mine([s.pay(A,[b,c][w])[1]]); s.go(4); return dict(serverB=[z[1:] for z in s.srv.log[k:] if z[0]=='w1' and z[1]=='sync'])
    return g
def pure_void(hold):
    def g(w,sd):
        W.R.home=0; W.R.merge=0; s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(C,d,gap=P.fin+1); ln=True if hold else bool(w); s.pay(A,b,debt=91,lent=ln); s.mine([s.pay(A,None,0,debt=91,lent=ln)[1]]); s.go(P.fin+2)
        if hold: s.pay([A,C][w],[c,d][w],lent=True)
        q=s.pay(A,b,1500,debt=91,lent=ln); return dict(payee=shape(q[1]) or q[0])
    return g
def short(k,rep):
    def g(w,sd):
        W.R.belief=1; s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); s.mine([HO(s,x,0)]); s.go(3); n=len(s.srv.log)
        for r in range(rep):
            s.mine([HO(s,x,1+k*r+m) for m in range(k)]); s.mine(); s.sync(B,C)
            for X in (B,C): X.sync(s.srv,s.tip.path[s.tip.l-3])
        for _ in range(4): s.mine(); s.mine(); s.sync(B,C)
        return dict(serverB=[z[1:] for z in s.srv.log[n:] if z[0]=='w1'])
    return g
def noshort(w,sd):
    s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); s.mine([HO(s,x,0)]); s.go(3); n=len(s.srv.log)
    for r in range(2): s.mine([HO(s,x,1+2*r+m) for m in range(2)]); s.mine(); s.sync(B,C); s.sync(B,C)
    for _ in range(4): s.mine(); s.mine(); s.sync(B,C)
    return dict(serverB=[z[1:] for z in s.srv.log[n:] if z[0]=='w1'])
def compare(L_):
    for n,g in L_.items():
        d=collections.Counter(); ex=None
        for sd in range(1,7):
            v=[]
            for w in (0,1): W.setR(); v.append(g(w,sd))
            for k in v[0]: d[k]+=v[0][k]!=v[1][k]
            ex=ex or {k:(v[0][k],v[1][k]) for k in v[0] if len(str(v[0][k]))<60}
        print(n,' '.join('%s:%s'%(k,'same' if not c else 'DIFF%d/6'%c) for k,c in d.items()),ex,flush=True)
if __name__=='__main__':
    compare(dict(request_one=req_ack([1],0),request_one_timed=req_ack([1],1),request_four_timed=req_ack([1,2,3,4],1),request_replaces_timed=req_ack([1],1,1),reproof_anchor=re_anchor(0),reproof_anchor_after_session=re_anchor(1),
      marks_after_wipe=lostmarks,hit_below_W=hit_wiped(0),hit_W_infinite=hit_wiped(1),hit_no_wipe=hit_wiped(0,0),pure_lender_hold=pure_void(1),pure_lender_inputs=pure_void(0),
      short_tip_one=short(1,1),short_tip_two=short(2,1),short_tip_one_twice=short(1,2),short_tip_two_twice=short(2,2),short_tip_none=noshort))
