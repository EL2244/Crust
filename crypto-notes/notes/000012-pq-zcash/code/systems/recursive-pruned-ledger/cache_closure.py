# Closure of all cache steps over two forks (one-slot caches); every fact at an anchor of a fork must be true there. Arguments: mutants.
# Updates whose children have unrelated anchors are skipped, and not counted, unless the mutant weakens upAn, the check that refuses them.
import itertools as I, sys
from rule_attacks import *
def closure(off):
    w=mk('cy',off); P=w.P; N=first(w); Bc=w.ch.to(7); w.go(w.withdraw(N)); Ac=w.ch.to(7); ka=P.ka(nmk(P,N)); CH=(Ac,Bc); an={c.anc[l][0]:(c,l) for c in CH for l in range(8)}; C={}; n=[0]
    dg=lambda k,q,f:P.H('dg',k,P.u('i_dg_q',q),P.u('i_dg_f',f)); L0=dg(1,P.fin(ka,2),2); L1=dg(L0,P.fin(ka,1),1); L2=dg(L1,P.fin(ka,0),0)
    def add(f,*a,**k):
        n[0]+=1
        try: c=f(P,*a,**k)
        except Refuse: return 0
        key=(c.a0,c.a,c.fs[0])
        if key in C: return 0
        C[key]=c; x=c.fs[0]
        for ch in CH:
            on={u[0] for u in ch.anc}
            if c.a in on and (c.a0 not in on|{0} or (x and x[0]=='un' and any(P.fin(x[3],g_) in ch.F.get(g_,()) for g_ in range(x[1],min(x[2],4))))): raise StopIteration
        return 1
    try:
        for (a,_),(c,l) in I.product(an.items(),an.values()):
            e=P.ep(l); ls=[(c.anc[i][0],[c.lw(*p) for p in c.hops(i,l)]) for i in range(l+1)]; S_=c.sides(l)
            if len(S_[1])%2: ls.append((0,[Rec(low=0,op=c.op(l),path=P.pth('span',P.ds,S_[1]+[0],len(S_[1]))+[(1,P.T('span',P.ds,S_[0]))])]))
            ls+=[(x,[]) for x in an if x!=c.anc[l][0]]
            for (a0,lw),lo,te in I.product(ls,range(e+1),(e,e+1)):
                if lo==e: add(hs,a,c.op(l),a0,lw,[(0,0,0)],[]); continue
                for k,pk,pl in I.product((ka,5,L1,L2),(0,1),(0,1)):
                    rs=[c.read(P.fin(k,g_),g_,9) for g_ in range(e-1,lo-1,-1)]
                    if all(rs): add(hs,a,c.op(l),a0,lw,[(ka if pk else k,0 if pl else lo,1)],[r.cp(ka=k,live=True,go=i>0,out=0 if i==len(rs)-1 else None) for i,r in enumerate(rs)],te=te)
                for qs,jump in I.product(I.product((0,1),repeat=e-lo),(0,1)):
                    k=1; rows=[]
                    for i,(g_,b) in enumerate(zip(range(e-1,lo-1,-1),qs)):
                        q=P.fin(ka,g_) if b else 9; r=c.read(q,g_,9); k=L1 if jump and i and g_==0 else k; rows.append(r and r.cp(ka=k,q=q,live=True,go=i>0,out=0 if g_==lo else None)); k=dg(k,q,g_)
                    if all(rows): add(hs,a,c.op(l),a0,lw,[(k,lo,1)],rows,True,te=te)
        T_=[('un',0,3,ka),('un',1,3,ka)]; done=set()
        while 1:
            new=0; cs=list(C.items())
            for k,c in cs:
                x=c.fs[0]
                for k0,te,m,lo in I.product({1,L1,x[3] if x else 1},(1,2,3),(0,1,2,3,255),(0,1)): new+=add(bd,c,[(k0,ka,te,m,lo)]) if (k,) not in done else 0
                done.add((k,))
            for (k,a),(j,b) in I.product(cs,cs):
                if (k,j) in done or (b.a not in(a.a0,a.a) and not {'upAn','i_cr_a0','i_cr_a'}&set(off)): continue
                done.add((k,j)); x,y=a.fs[0] or T_[0],b.fs[0] or T_[0]; a2,b2=(a.cp(a0=b.a),b) if 'i_cr_a0' in off else (a,b.cp(a=a.a)) if 'i_cr_a' in off else (a,b)
                for ld,im,st,r in((1,0,0,y),(0,1,0,x),(0,1,1,x),(1,1,0,y),(1,0,0,T_[0]),(0,1,0,T_[0]),(1,1,0,T_[0]),(0,1,0,T_[1])): new+=add(up,a2,b2,[(ld,im,r,x[1],x[2])],st)
            if not new: return 'closed: caches %d, steps tried %d'%(len(C),n[0])
    except StopIteration: return 'FALSE FACT after %d steps'%n[0]
T=['']+sys.argv[1:]
for o,r in zip(T,pmap(lambda o:closure((o,) if o else ()),T)): print(o or 'full',r)
