# What the address tag tau and the word hr in the seed of a note are for. The sender encapsulates, so it knows the KEM key of its entry.
# Each play counts the runs in which a reader lists the sender's entry; the sender puts 0 for a tag that it does not know.
from rule_attacks import *
def play(kind,off,salt):
    w=mk('qu',off,memo_on=True,C=3,salt=salt); P=w.P; X=Memo(P,2); B=w.bo; a=B.adr(2,P.fresh()); b=B.adr(2,P.fresh())
    if kind=='shared': return a.ek==b.ek
    t={'honest':a,'other pk':a.cp(pk=P.fresh())}.get(kind) or b.cp(tau=0,ek=a.ek); fp=X.fp(b if kind=='fp' else t)
    r,psi=P.fresh(),P.fresh(); N=X.note(t.pk,psi,r,fp,3,(1,),X.hra(t)); e=X.entry(P.fresh(),Rec(a=t,r=r,text=(1,)),N,0)
    body=Rec(memo=(X.par,P.fresh(),P.fresh())+e,pairs=[(ncm(P,N),psi)],As=[],cmx=0,fee=0)
    return any(g[1]==N for g in X.scan(B.avk,B.vr,body,view=kind=='other pk'))
if __name__=='__main__':
    n=400; print('runs',n,'runs in which the two addresses share a key',sum(play('shared',(),i) for i in range(n)))
    for k,nm in (('honest','honest payment'),('other pk','other pk, view by ik alone'),('jpk','second address from j, pk'),('fp','second address from j, pk, fp')):
        print('%-32s'%nm,' '.join('%s %d'%(m or 'true code',sum(play(k,(m,)*bool(m),i) for i in range(n))) for m in('','hr.at','seed.hr')))
