# two-world comparison on joint_wallet near an epoch turn (epochs of 64 blocks): do credit times show a second address or an own send?
from session_pairs import *
P.E=64; P.lag=8; W.DEF.update(TR=16,day=18,lagT=0,b=1)
def stretch(k,hold,ph):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); a=A.issue(); x=B.issue(); y=[B,C][w].issue(); s.mine([HO(s,x,0),HO(s,y,0)]); tick(s,2)
        if hold: assert req(s,[B,C][w],a)[1]
        while s.tip.l<ph-6: tick(s,1,k=6)
        tick(s,1,k=ph-s.tip.l)
        mk=lambda z:[HO(s,z,m,v=(0 if m<3 else 20)) for m in range(1,k+3)]
        ex=[] if hold else mk(y); fs=mk(x); cs=[f.pairs[0][0] for f in fs[2:]]; s.mine(fs+ex if sd%2 else ex+fs); l=s.tip.l; o={}; o2={}; cy=[f.pairs[0][0] for f in ex[2:]]
        for t in range(8):
            tick(s,1,B,cs,o,5 if t==0 else 6)
            for c_ in cy:
                if cred([B,C][w],c_): o2.setdefault(c_,s.tip.l)
        return dict(ack=tuple(sorted(collections.Counter([o.get(c_,0)-l for c_ in cs]+[o2.get(c_,0)-l for c_ in cy]).items())),st=B.c['stretch']+C.c['stretch'])
    return g
def turn(ms,ph,at):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); a=A.issue(); x=B.issue(); s.mine([HO(s,x,0)]); tick(s,2)
        while s.tip.l<ph-6: tick(s,1,k=6)
        tick(s,1,k=ph-s.tip.l); fs=[HO(s,x,m) for m in ms]; cs=[f.pairs[0][0] for f in fs]; s.mine(fs); l=s.tip.l; o={}
        while s.tip.l<ph+42:
            s.mine()
            if s.tip.l==ph+at:
                X=[B,C][w]; assert req(s,X,a)[1]
            if (s.tip.l-ph)%6==0:
                s.sync()
                for c_ in cs:
                    if cred(B,c_): o.setdefault(c_,s.tip.l)
        return tuple(o.get(c_,0)-l for c_ in cs)
    return g
compare({'%s_at_%d'%(nm,ph):stretch(k,h,ph) for ph in (62,63) for nm,k,h in (('two_addresses',5,0),('held_send',8,1))})
for o in ({},dict(bar=0),dict(bar=0,ownonly=0)):
    d=n=0; ex=[]
    for ph in (57,60,63):
        for at in (3,9,11,13,15,20):
            v=[]
            for w in (0,1): W.setR(**o); v.append(turn([1,2,3,4],ph,at)(w,1+n%4))
            n+=1; d+=v[0]!=v[1]
            if v[0]!=v[1]: ex.append((ph,at,v))
    print('send past a turn',o,'credit times differ',d,'of',n,ex[:2],flush=True)
